// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Target layout, byte-level stack/caller memory, typed value byte codecs, and
//! Profile v2 pointer/reference/slice checks aligned with
//! `Trusted.MirSemantics.{Layout,Memory,Bytes}`.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    vec,
    vec::Vec,
};

use serde::{Deserialize, Serialize};

mod adt_codec;
mod heap;
mod ref_holders;

pub use self::adt_codec::VEC_CAP_OFFSET_V2;
pub(crate) use self::{
    adt_codec::{VariantTag, decode_variant, variant_tag},
    heap::{
        Owned, OwnedBuffers, buffer_readable, dangling_ptr, drop_elems, drop_value,
        entry_args_disjoint, entry_ownership_ok, free_buffer, owned_buffer_valid, owned_valid,
        read_elems, values_disjoint,
    },
    ref_holders::{Held, leaves_caller_safe, values_fault},
};
use self::{heap::buffer_span, ref_holders::iterator_slices_valid};
use crate::{
    ir::{ConstLit, EnumTagRepr, IntWidth, Mutability, StructTy, Ty, VtableDesc},
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, FaultKind, OrderingVal, PtrVal, ScalarVal, UbClass, Val, check_val,
        enum_admitted, find_discr_variant, has_heap_handle_v2, has_interior_mutability_v2,
        has_ref_leaf_v2, is_byte_cow, is_dyn_concrete_ty_v2, is_iterator_receiver_v2,
        is_iterator_ty_v2, is_key_enum_receiver, is_owned_data_ty_v2, is_ref_enum_ty_v2,
        is_ref_holder_ty_v2, is_sized_no_ref_v2, is_slice_iterator_state,
        is_supported_nested_ref_v2, is_supported_pointee_v2, is_supported_v2_local_ty,
        is_unicode_scalar, is_uninhabited_v2, is_zst_enum_ty, leads_to_refs_v2, simd_elem,
        tag_bits_to_discr_bits, unfold_rec,
    },
};

/// Maximum single allocation or encoded buffer size (16 MiB) permitted by the
/// evaluator host.
///
/// `Trusted.MirSemantics.AllocContracts` (`AllocContracts.lean:64-78`) models
/// an unbounded heap where allocation never fails (`handle_alloc_error` OOM
/// divergence is not modeled). Concrete host execution caps single buffers here
/// and fails closed with [`FaultKind::Unsupported`] rather than aborting on
/// out-of-memory; this cap is per allocation rather than cumulative, while
/// [`MemoryState::deallocate_stack`] releases retired callee-created
/// allocations' backing bytes.
pub const MAX_HOST_ALLOC_BYTES: u64 = 16 * 1024 * 1024;

/// Maximum number of zero-sized elements materialized when decoding or
/// encoding a single `[ZST; N]` array value on the evaluator host.
///
/// `Trusted.MirSemantics.Bytes` (`Bytes.lean:1070-1081`) decodes arbitrary
/// zero-sized arrays from zero guest bytes; concrete host execution bounds
/// element materialization here and fails closed with
/// [`FaultKind::Unsupported`] rather than exhausting host memory.
pub const MAX_HOST_ZST_ARRAY_ELEMS: u64 = 65_536;

/// Maximum cumulative [`Val`] tree nodes decoded within one host decode pass
/// (`262,144` nodes, bounding a materialized value tree to roughly `16 MiB` of
/// host memory).
///
/// Threaded across nested aggregates inside `decode_val` so wrappers such as
/// `[Struct(u8, [(); 65536]); N]` fail closed with [`FaultKind::Unsupported`]
/// instead of amplifying guest bytes into host memory exhaustion.
pub const MAX_HOST_DECODE_NODES: u64 = 1u64 << 18;

pub(crate) const HOST_ZST_ARRAY_LIMIT_MSG: &str =
    "zero-sized array exceeds evaluator host element limit";

pub(crate) const HOST_DECODE_NODE_LIMIT_MSG: &str =
    "decoded value exceeds evaluator host node limit";

/// [`ref_valid_in_mem`] has no layout for the type behind a reference. `rustc`
/// always has one, so the type is one that the evaluator cannot lay out.
const NO_POINTEE_LAYOUT_MSG: &str = "reference pointee has no Profile v2 layout";

/// Fail closed on a value of `nodes` nodes that would exceed the decoder's
/// node budget.
pub(crate) fn check_host_val_nodes(nodes: u64) -> Result<(), FaultDetail> {
    let mut budget = MAX_HOST_DECODE_NODES;
    charge_decode_nodes(&mut budget, nodes)
}

pub(super) fn charge_decode_nodes(budget: &mut u64, count: u64) -> Result<(), FaultDetail> {
    if count > *budget {
        return Err(FaultDetail::unsupported(HOST_DECODE_NODE_LIMIT_MSG));
    }
    *budget -= count;
    Ok(())
}

/// Multi-byte integer byte order matching `Trusted.MirSemantics.TargetEndian`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetEndian {
    Little,
    Big,
}

impl TargetEndian {
    /// Parse a manifest configuration endian string (`"little"` or `"big"`).
    pub fn from_manifest_str(s: &str) -> Option<Self> {
        match s {
            "little" => Some(Self::Little),
            "big" => Some(Self::Big),
            _ => None,
        }
    }

    /// The name that [`Self::from_manifest_str`] parses.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Little => "little",
            Self::Big => "big",
        }
    }
}

/// Size (bytes) and log2 ABI alignment of a sized type (`LayoutData`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LayoutData {
    pub size: u64,
    pub align_log2: u32,
}

/// Integer layout matching `Trusted.MirSemantics.intLayout`.
pub fn int_layout(w: IntWidth) -> LayoutData {
    let align_log2 = TargetLayout::current().int_align_log2(w);
    LayoutData { size: w.byte_size() as u64, align_log2 }
}

/// Layout of `(T, bool)` overflow pairs matching `overflowPairLayout`: the flag
/// follows the integer, and padding fills the rest of one alignment unit.
pub fn overflow_pair_layout(w: IntWidth) -> LayoutData {
    let base = int_layout(w);
    LayoutData { size: base.size + (1 << base.align_log2), align_log2: base.align_log2 }
}

/// Compute type layout matching `Trusted.MirSemantics.layoutOfTy` (Profile v1)
/// and `Trusted.MirSemantics.layoutOfTyV2` (Profile v2).
pub fn layout_of_ty(ty: &Ty, enable_profile_v2: bool) -> Option<LayoutData> {
    if let Some(ity) = ty.as_overflow_pair() {
        return Some(overflow_pair_layout(ity.width));
    }
    let v1 = match ty {
        Ty::Bool | Ty::Ordering => Some(LayoutData { size: 1, align_log2: 0 }),
        Ty::Int(ity) => Some(int_layout(ity.width)),
        Ty::Char => Some(int_layout(IntWidth::I32)),
        Ty::Unit | Ty::Never => Some(LayoutData { size: 0, align_log2: 0 }),
        Ty::Enum(ety) => {
            if !enum_admitted(ety) {
                None
            } else {
                match ety.tag_repr {
                    EnumTagRepr::ZeroSized => Some(LayoutData { size: 0, align_log2: 0 }),
                    EnumTagRepr::Scalar(tag) => Some(int_layout(tag.width)),
                }
            }
        }
        _ => None,
    };
    if v1.is_some() || !enable_profile_v2 {
        return v1;
    }
    match ty {
        Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. } => {
            Some(TargetLayout::current().words(if pointee.is_unsized() { 2 } else { 1 }))
        }
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize() => {
            Some(TargetLayout::current().words(1))
        }
        _ => adt_codec::layout_of_ty_v2(ty),
    }
}

/// Check whether `offset` is divisible by `2^align_log2`.
pub const fn offset_is_aligned(offset: u64, align_log2: u32) -> bool {
    if align_log2 >= u64::BITS { offset == 0 } else { offset.is_multiple_of(1u64 << align_log2) }
}

/// Byte place inside a memory allocation (`MemPlace`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MemPlace {
    pub alloc_id: u64,
    pub offset: u64,
}

/// Single stack or caller allocation (`Allocation`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Allocation {
    pub alloc_id: u64,
    pub align_log2: u32,
    pub mutability: Mutability,
    pub bytes: Vec<AllocByte>,
    pub live: bool,
}

/// Snapshot of caller-visible allocations (`CallerMemory`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallerMemory {
    pub allocations: Vec<Allocation>,
}

impl CallerMemory {
    /// Whether `self` contains zero caller allocations.
    pub fn is_empty(&self) -> bool {
        self.allocations.is_empty()
    }
}

/// Structural validity of caller-provided memory for Profile v2, matching
/// `Trusted.MirSemantics.validCallerMemory`: non-zero, `< u64::MAX`,
/// pairwise-distinct `alloc_id`s, each allocation `< isize::MAX + 1` bytes and
/// alignment `<= 2^29` (`Align::MAX`).
pub fn valid_caller_memory(cm: &CallerMemory) -> bool {
    let mut seen = BTreeSet::new();
    for alloc in &cm.allocations {
        if alloc.alloc_id == 0
            || alloc.alloc_id == u64::MAX
            || !seen.insert(alloc.alloc_id)
            || (alloc.bytes.len() as u64) >= TargetLayout::current().isize_max_bytes()
            || alloc.align_log2 > 29
        {
            return false;
        }
    }
    true
}

/// Byte-level stack and caller memory (`MemoryState`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MemoryState {
    pub next_alloc_id: u64,
    pub allocations: Vec<Allocation>,
    /// Exclusive upper bound on allocation IDs supplied by caller memory at
    /// entry. Callee-created allocations (`alloc_id >= caller_alloc_limit`)
    /// release their host `bytes` buffer on [`Self::deallocate_stack`], while
    /// caller-owned allocations retain their bytes so
    /// [`Self::extract_caller_memory`] matches
    /// `Trusted.MirSemantics.extractCallerMemory` (`Memory.lean:176-178`,
    /// `449-451`) on terminal states.
    #[serde(skip)]
    caller_alloc_limit: u64,
    /// Original byte sizes of callee-created allocations whose `bytes` vector
    /// was released by [`Self::deallocate_stack`], keeping size queries
    /// (`PtrIsNull`, zero-byte accesses) aligned with Lean memory semantics.
    #[serde(skip)]
    released_sizes: BTreeMap<u64, u64>,
    #[serde(default)]
    pub exposed_allocs: Vec<(u64, Mutability)>,
    /// Inverse mutations of the MIR step in progress, or `None` between steps.
    /// The stepper mutates memory in place and calls [`Self::roll_back`] when
    /// a step faults, so a fault reports the memory from before the step
    /// without a copy of every allocation per step.
    #[serde(skip)]
    undo: Option<Vec<UndoEntry>>,
    /// Vtables of the running program. The metadata of a stored trait-object
    /// pointer is an index into them.
    #[serde(skip)]
    vtables: Option<Arc<Vec<VtableDesc>>>,
}

/// One reversible mutation recorded in [`MemoryState::undo`].
#[derive(Clone, Debug)]
enum UndoEntry {
    /// Former contents of `bytes[start..start + old.len()]`.
    Bytes { alloc_id: u64, start: usize, old: Vec<AllocByte> },
    /// An allocation was pushed under the id just below `next_alloc_id`.
    Allocated,
    /// A live allocation was retired. `released` holds its bytes when
    /// [`MemoryState::deallocate_stack`] dropped them.
    Deallocated { alloc_id: u64, released: Option<Vec<AllocByte>> },
    /// Former `exposed_allocs`.
    Exposed(Vec<(u64, Mutability)>),
}

/// Stride separating synthetic 64-bit allocation base addresses (`2^32`).
pub const ALLOC_BASE_ADDR_STRIDE: u64 = 1u64 << 32;

/// Synthetic 64-bit base address assigned to allocation `alloc_id`.
pub const fn alloc_base_addr(alloc_id: u64) -> u64 {
    alloc_id.wrapping_mul(ALLOC_BASE_ADDR_STRIDE)
}

/// Return `true` when `a` fits within its disjoint 4 GiB address window, which
/// only a 64-bit address space has.
pub fn alloc_addr_representable(a: &Allocation) -> bool {
    TargetLayout::current().has_synthetic_addrs()
        && a.alloc_id != 0
        && a.alloc_id < ALLOC_BASE_ADDR_STRIDE
        && (a.bytes.len() as u64) < ALLOC_BASE_ADDR_STRIDE
}

impl PartialEq for MemoryState {
    fn eq(&self, other: &Self) -> bool {
        self.next_alloc_id == other.next_alloc_id
            && self.allocations == other.allocations
            && self.exposed_allocs == other.exposed_allocs
    }
}

impl Eq for MemoryState {}

impl Default for MemoryState {
    fn default() -> Self {
        Self::entry_memory()
    }
}

fn max_val_ptr_alloc_id(v: &Val) -> u64 {
    match v {
        Val::Ptr(p)
        | Val::SlicePtr { ptr: p, .. }
        | Val::DynPtr { ptr: p, .. }
        | Val::Vec { ptr: p, .. }
        | Val::BoxPtr { ptr: p, .. } => p.alloc_id.unwrap_or(0),
        Val::AdtVal { payload, .. } => max_val_ptr_alloc_id(payload),
        Val::Tuple(vs) | Val::Array(vs) => vs.iter().map(max_val_ptr_alloc_id).max().unwrap_or(0),
        Val::OptionVal(Some(inner)) => max_val_ptr_alloc_id(inner),
        Val::OptionVal(None) => 0,
        Val::Bytes(bs) => bs
            .iter()
            .filter_map(|b| match b {
                AllocByte::Init { prov: Some(pid), .. } => Some(*pid),
                AllocByte::Init { prov: None, .. } | AllocByte::Uninit => None,
            })
            .max()
            .unwrap_or(0),
        Val::Scalar(_)
        | Val::DynMeta(_)
        | Val::Bool(_)
        | Val::Char(_)
        | Val::Ordering(_)
        | Val::Unit
        | Val::EnumVal { .. }
        | Val::Range { .. }
        | Val::RangeTo(_)
        | Val::RangeFrom(_) => 0,
    }
}

impl MemoryState {
    /// Construct a memory state with explicit `next_alloc_id` and
    /// `allocations`.
    pub const fn new(next_alloc_id: u64, allocations: Vec<Allocation>) -> Self {
        Self {
            next_alloc_id,
            allocations,
            caller_alloc_limit: 0,
            released_sizes: BTreeMap::new(),
            exposed_allocs: Vec::new(),
            undo: None,
            vtables: None,
        }
    }

    /// Empty memory starting with allocation id `1`.
    pub const fn empty() -> Self {
        Self::new(1, Vec::new())
    }

    /// Entry memory reserving allocation id `1` for the caller return place.
    pub const fn entry_memory() -> Self {
        Self::new(2, Vec::new())
    }

    /// Profile v2 entry memory pre-populated with caller allocations,
    /// matching `Trusted.MirSemantics.entryMemoryWithCaller` (advancing
    /// `next_alloc_id` past both caller allocation ids and provenance ids
    /// stored inside caller bytes), failing closed if an id would overflow
    /// `next_alloc_id`.
    pub fn entry_memory_with_caller(cm: &CallerMemory) -> Result<Self, FaultDetail> {
        let max_alloc_id = cm.allocations.iter().map(|a| a.alloc_id).max().unwrap_or(0);
        let max_prov_id = cm
            .allocations
            .iter()
            .flat_map(|a| a.bytes.iter())
            .filter_map(|b| match b {
                AllocByte::Init { prov: Some(pid), .. } => Some(*pid),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let max_id = max_alloc_id.max(max_prov_id);
        let next_from_caller = max_id.checked_add(1).ok_or_else(|| {
            FaultDetail::unsupported(
                "caller allocation or provenance id u64::MAX overflows next_alloc_id",
            )
        })?;
        let next_alloc_id = Self::entry_memory().next_alloc_id.max(next_from_caller);
        let caller_alloc_limit = if cm.allocations.is_empty() { 0 } else { next_alloc_id };
        Ok(Self {
            next_alloc_id,
            allocations: cm.allocations.clone(),
            caller_alloc_limit,
            released_sizes: BTreeMap::new(),
            exposed_allocs: Vec::new(),
            undo: None,
            vtables: None,
        })
    }

    /// Resolve trait-object pointers with the vtables of `program`.
    pub(crate) fn set_vtables(&mut self, vtables: &[VtableDesc]) {
        self.vtables = (!vtables.is_empty()).then(|| Arc::new(vtables.to_vec()));
    }

    pub(crate) fn vtables(&self) -> &[VtableDesc] {
        self.vtables.as_ref().map_or(&[], |v| v.as_slice())
    }

    pub(crate) fn vtable(&self, index: u64) -> Option<&VtableDesc> {
        self.vtables().get(usize::try_from(index).ok()?)
    }

    /// Start recording inverse mutations for [`Self::roll_back`].
    pub(crate) fn begin_step(&mut self) {
        self.undo = Some(Vec::new());
    }

    /// Keep every mutation since [`Self::begin_step`].
    pub(crate) fn commit_step(&mut self) {
        self.undo = None;
    }

    /// Reverse every mutation since [`Self::begin_step`].
    pub(crate) fn roll_back(&mut self) {
        for entry in self.undo.take().unwrap_or_default().into_iter().rev() {
            match entry {
                UndoEntry::Bytes { alloc_id, start, old } => {
                    if let Some(alloc) = self.find_mut(alloc_id) {
                        alloc.bytes[start..start + old.len()].copy_from_slice(&old);
                    }
                }
                UndoEntry::Allocated => {
                    self.allocations.pop();
                    self.next_alloc_id -= 1;
                }
                UndoEntry::Deallocated { alloc_id, released } => {
                    if let Some(alloc) = self.find_mut(alloc_id) {
                        alloc.live = true;
                        if let Some(bytes) = released {
                            alloc.bytes = bytes;
                            self.released_sizes.remove(&alloc_id);
                        }
                    }
                }
                UndoEntry::Exposed(old) => self.exposed_allocs = old,
            }
        }
    }

    /// Record that `alloc_id` was exposed with `mutability` (`.Mut` dominates).
    pub fn mark_alloc_exposed(&mut self, alloc_id: u64, mutability: Mutability) {
        if let Some(log) = &mut self.undo {
            log.push(UndoEntry::Exposed(self.exposed_allocs.clone()));
        }
        if let Some((_, old_m)) = self.exposed_allocs.iter_mut().find(|(id, _)| *id == alloc_id) {
            if matches!(mutability, Mutability::Mut) {
                *old_m = Mutability::Mut;
            }
        } else {
            self.exposed_allocs.push((alloc_id, mutability));
        }
    }

    /// Resolve a live exposed allocation whose closed `[base, base + size]`
    /// footprint contains `addr`, returning `(alloc_id, byte_offset, mut)`.
    pub fn find_exposed_alloc_at(&self, addr: u64) -> Option<(u64, u64, Mutability)> {
        for &(aid, exp_mut) in &self.exposed_allocs {
            if let Some(a) = self.find(aid)
                && a.live
                && alloc_addr_representable(a)
            {
                let base = alloc_base_addr(aid);
                let end = base.saturating_add(a.bytes.len() as u64);
                if addr >= base && addr <= end {
                    return Some((aid, addr - base, exp_mut));
                }
            }
        }
        None
    }

    /// Whether `addr` is in the window of an exposed allocation, so that it is
    /// an address only in the model (`Trusted.MirSemantics.isExposedAddr`).
    pub fn is_exposed_addr(&self, addr: u64) -> bool {
        self.exposed_allocs.iter().any(|&(aid, _)| addr / ALLOC_BASE_ADDR_STRIDE == aid)
    }

    /// Profile v2 entry memory for `(param_tys, args)`, matching
    /// `Trusted.MirSemantics.entryMemoryForArgsV2` by additionally advancing
    /// `next_alloc_id` past provenance ids carried in raw-pointer parameters.
    pub fn entry_memory_for_args_v2(
        cm: &CallerMemory,
        param_tys: &[Ty],
        args: &[Val],
    ) -> Result<Self, FaultDetail> {
        let mut base = Self::entry_memory_with_caller(cm)?;
        if param_tys.iter().any(Ty::has_raw_ptr_v2) {
            let max_arg_ptr = args.iter().map(max_val_ptr_alloc_id).max().unwrap_or(0);
            let next_from_args = max_arg_ptr.checked_add(1).ok_or_else(|| {
                FaultDetail::unsupported(
                    "raw pointer argument alloc_id u64::MAX overflows next_alloc_id",
                )
            })?;
            base.next_alloc_id = base.next_alloc_id.max(next_from_args);
        }
        Ok(base)
    }

    /// Snapshot caller-visible allocations in the original order of `orig`,
    /// matching `Trusted.MirSemantics.extractCallerMemory`.
    pub fn extract_caller_memory(&self, orig: &CallerMemory) -> CallerMemory {
        let allocations = orig
            .allocations
            .iter()
            .map(|a| self.find(a.alloc_id).cloned().unwrap_or_else(|| a.clone()))
            .collect();
        CallerMemory { allocations }
    }

    /// Memory that outlives the call: the caller's allocations and each heap
    /// buffer that is still live. `frame_allocs` are the stack allocations of
    /// the returning frame (`extractReturnMemoryV2`).
    pub(crate) fn extract_return_memory(
        &self,
        orig: &CallerMemory,
        frame_allocs: &BTreeSet<u64>,
    ) -> CallerMemory {
        let mut out = self.extract_caller_memory(orig);
        let known: BTreeSet<u64> = orig.allocations.iter().map(|a| a.alloc_id).collect();
        out.allocations.extend(
            self.allocations
                .iter()
                .filter(|a| a.live && a.mutability == Mutability::Mut)
                .filter(|a| !known.contains(&a.alloc_id) && !frame_allocs.contains(&a.alloc_id))
                .cloned(),
        );
        out
    }

    fn reserve_alloc_id(&mut self) -> Result<u64, FaultDetail> {
        let id = self.next_alloc_id;
        let next = self
            .next_alloc_id
            .checked_add(1)
            .ok_or_else(|| FaultDetail::unsupported("stack allocation id space exhausted"))?;
        self.next_alloc_id = next;
        Ok(id)
    }

    /// Byte length of allocation `alloc_id`, preserving original sizes after
    /// [`Self::deallocate_stack`] clears callee host storage.
    pub fn alloc_byte_len(&self, alloc_id: u64) -> Option<u64> {
        self.find(alloc_id).map(|alloc| {
            self.released_sizes.get(&alloc_id).copied().unwrap_or(alloc.bytes.len() as u64)
        })
    }

    /// Index of allocation `alloc_id` in [`Self::allocations`].
    ///
    /// Callee allocations take consecutive ids and are pushed in id order, so
    /// their position follows from the distance to `next_alloc_id`. Caller
    /// allocations may carry any id and fall back to a scan.
    fn position(&self, alloc_id: u64) -> Option<usize> {
        let guess = self
            .next_alloc_id
            .checked_sub(alloc_id)
            .and_then(|back| usize::try_from(back).ok())
            .and_then(|back| self.allocations.len().checked_sub(back));
        if let Some(idx) = guess
            && self.allocations.get(idx).is_some_and(|a| a.alloc_id == alloc_id)
        {
            return Some(idx);
        }
        self.allocations.iter().position(|a| a.alloc_id == alloc_id)
    }

    /// Look up an allocation by id (live or deallocated).
    pub fn find(&self, alloc_id: u64) -> Option<&Allocation> {
        self.position(alloc_id).map(|idx| &self.allocations[idx])
    }

    fn find_mut(&mut self, alloc_id: u64) -> Option<&mut Allocation> {
        self.position(alloc_id).map(|idx| &mut self.allocations[idx])
    }

    /// Allocate a fresh live read-only allocation holding `bytes`, matching
    /// `Trusted.MirSemantics.allocRodataMemory`.
    pub fn try_allocate_rodata(
        &mut self,
        bytes: Vec<AllocByte>,
        align_log2: u32,
    ) -> Result<u64, FaultDetail> {
        let alloc_id = self.reserve_alloc_id()?;
        self.allocations.push(Allocation {
            alloc_id,
            align_log2,
            mutability: Mutability::Shared,
            bytes,
            live: true,
        });
        if let Some(log) = &mut self.undo {
            log.push(UndoEntry::Allocated);
        }
        Ok(alloc_id)
    }

    /// Allocate a fresh mutable uninitialized stack object of `layout`,
    /// failing closed with [`FaultKind::Unsupported`] if the allocation size
    /// exceeds [`MAX_HOST_ALLOC_BYTES`] or the allocation id space is
    /// exhausted.
    pub fn try_allocate_stack(&mut self, layout: LayoutData) -> Result<MemPlace, FaultDetail> {
        if layout.size > MAX_HOST_ALLOC_BYTES {
            return Err(FaultDetail::unsupported("allocation exceeds evaluator host byte limit"));
        }
        let size = usize::try_from(layout.size).map_err(|_| {
            FaultDetail::unsupported("stack layout size exceeds host address space")
        })?;
        let alloc_id = self.reserve_alloc_id()?;
        self.allocations.push(Allocation {
            alloc_id,
            align_log2: layout.align_log2,
            mutability: Mutability::Mut,
            bytes: vec![AllocByte::Uninit; size],
            live: true,
        });
        if let Some(log) = &mut self.undo {
            log.push(UndoEntry::Allocated);
        }
        Ok(MemPlace { alloc_id, offset: 0 })
    }

    /// Allocate a fresh mutable uninitialized stack object of `layout`.
    ///
    /// # Panics
    ///
    /// Panics if `layout.size` exceeds [`MAX_HOST_ALLOC_BYTES`] or the
    /// allocation id space is exhausted. Evaluator code should call
    /// [`Self::try_allocate_stack`] so oversized requests fail closed.
    pub fn allocate_stack(&mut self, layout: LayoutData) -> MemPlace {
        self.try_allocate_stack(layout).expect("stack allocation id and size fit host limits")
    }

    /// Deallocate the stack allocation beginning at `place`.
    pub fn deallocate_stack(&mut self, place: MemPlace) -> Result<(), FaultDetail> {
        if place.offset != 0 {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "deallocating non-zero offset within allocation",
            ));
        }
        let release_bytes = place.alloc_id >= self.caller_alloc_limit;
        let Some(alloc) = self.find_mut(place.alloc_id) else {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "deallocating missing allocation",
            ));
        };
        if !alloc.live {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "double free / use-after-free on stack allocation",
            ));
        }
        if alloc.mutability != Mutability::Mut {
            return Err(FaultDetail::undefined_classified(
                UbClass::WriteToReadOnlyMemory,
                "deallocating immutable allocation",
            ));
        }
        let orig_len = alloc.bytes.len() as u64;
        alloc.live = false;
        // Release callee host storage while recording the original length in
        // `released_sizes`; caller bytes stay intact for
        // `extract_caller_memory` (`Memory.lean:176-178, 449-451`).
        let released = release_bytes.then(|| core::mem::take(&mut alloc.bytes));
        if release_bytes {
            self.released_sizes.insert(place.alloc_id, orig_len);
        }
        if let Some(log) = &mut self.undo {
            log.push(UndoEntry::Deallocated { alloc_id: place.alloc_id, released });
        }
        Ok(())
    }

    /// Whether `[offset, offset + size)` lies within `alloc`.
    pub fn is_in_bounds(alloc: &Allocation, offset: u64, size: u64) -> bool {
        offset.checked_add(size).is_some_and(|end| end <= alloc.bytes.len() as u64)
    }

    /// Whether `offset` with alignment `2^align_log2` is aligned in `alloc`.
    pub fn is_aligned(alloc: &Allocation, offset: u64, align_log2: u32) -> bool {
        if align_log2 > alloc.align_log2 {
            return false;
        }
        offset_is_aligned(offset, align_log2)
    }

    /// Read `size` bytes from `place`, matching
    /// `Trusted.MirSemantics.readBytes`.
    ///
    /// Resolves `place.alloc_id` first (faulting as [`span_fault`] says if
    /// unknown), then checks alignment even when `size == 0` (skipping liveness
    /// and bounds at `size == 0`).
    pub fn read_bytes(
        &self,
        place: MemPlace,
        size: u64,
        align_log2: u32,
    ) -> Result<Vec<AllocByte>, FaultDetail> {
        let Some(alloc) = self.find(place.alloc_id) else {
            return Err(span_fault(
                None,
                place.offset,
                size,
                UbClass::DanglingOrUnknownAllocAccess,
                "memory read from unknown allocation",
            ));
        };
        if size == 0 {
            if !Self::is_aligned(alloc, place.offset, align_log2) {
                let class = if align_log2 > alloc.align_log2 {
                    UbClass::SymbolicAllocAlignment
                } else {
                    UbClass::MisalignedMemoryAccess
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "misaligned zero-sized memory read",
                ));
            }
            return Ok(Vec::new());
        }
        if !alloc.live {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "use-after-free memory read",
            ));
        }
        if !Self::is_in_bounds(alloc, place.offset, size) {
            return Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "out-of-bounds memory read",
            ));
        }
        if !Self::is_aligned(alloc, place.offset, align_log2) {
            let class = if align_log2 > alloc.align_log2 {
                UbClass::SymbolicAllocAlignment
            } else {
                UbClass::MisalignedMemoryAccess
            };
            return Err(FaultDetail::undefined_classified(class, "misaligned memory read"));
        }
        let start = usize::try_from(place.offset).expect("in-bounds offset fits usize");
        let len = usize::try_from(size).expect("in-bounds size fits usize");
        Ok(alloc.bytes[start..start + len].to_vec())
    }

    fn check_write_range(
        &mut self,
        place: MemPlace,
        size: u64,
        align_log2: u32,
    ) -> Result<Option<(&mut Allocation, usize, usize)>, FaultDetail> {
        let Some(alloc) = self.find_mut(place.alloc_id) else {
            return Err(span_fault(
                None,
                place.offset,
                size,
                UbClass::DanglingOrUnknownAllocAccess,
                "memory write to unknown allocation",
            ));
        };
        if size == 0 {
            if !Self::is_aligned(alloc, place.offset, align_log2) {
                let class = if align_log2 > alloc.align_log2 {
                    UbClass::SymbolicAllocAlignment
                } else {
                    UbClass::MisalignedMemoryAccess
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "misaligned zero-sized memory write",
                ));
            }
            return Ok(None);
        }
        if !alloc.live {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "use-after-free memory write",
            ));
        }
        if !Self::is_in_bounds(alloc, place.offset, size) {
            return Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "out-of-bounds memory write",
            ));
        }
        if !Self::is_aligned(alloc, place.offset, align_log2) {
            let class = if align_log2 > alloc.align_log2 {
                UbClass::SymbolicAllocAlignment
            } else {
                UbClass::MisalignedMemoryAccess
            };
            return Err(FaultDetail::undefined_classified(class, "misaligned memory write"));
        }
        if alloc.mutability != Mutability::Mut {
            return Err(FaultDetail::undefined_classified(
                UbClass::WriteToReadOnlyMemory,
                "write to immutable allocation",
            ));
        }
        let start = usize::try_from(place.offset).expect("in-bounds offset fits usize");
        let len = usize::try_from(size).expect("in-bounds size fits usize");
        Ok(Some((alloc, start, len)))
    }

    fn log_overwrite(&mut self, alloc_id: u64, start: usize, old: Vec<AllocByte>) {
        if let Some(log) = &mut self.undo {
            log.push(UndoEntry::Bytes { alloc_id, start, old });
        }
    }

    /// Overwrite `bytes` at `place`, matching
    /// `Trusted.MirSemantics.writeBytes`.
    ///
    /// Resolves `place.alloc_id` first (faulting as [`span_fault`] says if
    /// unknown), then checks alignment even when `bytes.is_empty()` (skipping
    /// liveness, bounds, and mutability at size 0).
    pub fn write_bytes(
        &mut self,
        place: MemPlace,
        align_log2: u32,
        bytes: &[AllocByte],
    ) -> Result<(), FaultDetail> {
        if let Some((alloc, start, len)) =
            self.check_write_range(place, bytes.len() as u64, align_log2)?
        {
            let dst = &mut alloc.bytes[start..start + len];
            let old = dst.to_vec();
            dst.copy_from_slice(bytes);
            self.log_overwrite(place.alloc_id, start, old);
        }
        Ok(())
    }

    /// Mark `size` bytes at `place` uninitialized, matching
    /// `Trusted.MirSemantics.writeUninit`.
    pub fn write_uninit(
        &mut self,
        place: MemPlace,
        size: u64,
        align_log2: u32,
    ) -> Result<(), FaultDetail> {
        if let Some((alloc, start, len)) = self.check_write_range(place, size, align_log2)? {
            let dst = &mut alloc.bytes[start..start + len];
            let old = dst.to_vec();
            dst.fill(AllocByte::Uninit);
            self.log_overwrite(place.alloc_id, start, old);
        }
        Ok(())
    }
}

/// Whether every byte in `bytes` is initialized (`AllocByte::Init`).
pub fn is_slice_all_init(bytes: &[AllocByte]) -> bool {
    bytes.iter().all(|b| matches!(b, AllocByte::Init { .. }))
}

/// Whether a pointer with provenance into `alloc`, which is `None` if no such
/// allocation is known, leads to zero bytes at an offset where no live memory
/// is (`isStaleEmptySpanV2`). Rust accepts such a pointer and the model does
/// not.
pub(crate) fn is_stale_empty_span(alloc: Option<&Allocation>, offset: u64, size: u64) -> bool {
    size == 0 && !alloc.is_some_and(|a| a.live && MemoryState::is_in_bounds(a, offset, 0))
}

/// The fault of a pointer with provenance into `alloc` that a check rejects for
/// the `size` bytes at `offset` (`spanFaultV2`). It is undefined behavior of
/// class `class`, unless Rust accepts the pointer ([`is_stale_empty_span`]).
pub(crate) fn span_fault(
    alloc: Option<&Allocation>,
    offset: u64,
    size: u64,
    class: UbClass,
    reason: &str,
) -> FaultDetail {
    if is_stale_empty_span(alloc, offset, size) {
        FaultDetail::unsupported(reason)
    } else {
        FaultDetail::undefined_classified(class, reason)
    }
}

/// Checked Rust `pointer::add` in `mem`, matching
/// `Trusted.MirSemantics.ptrAddInMem`.
pub fn ptr_add_in_mem(
    mem: &MemoryState,
    elem_size: u64,
    ptr: PtrVal,
    count: u64,
) -> Result<PtrVal, FaultDetail> {
    let delta = u128::from(count) * u128::from(elem_size);
    if delta >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return Err(FaultDetail::undefined_classified(
            UbClass::PtrOffsetOverflowOrOob,
            "pointer offset delta exceeds isize::MAX",
        ));
    }
    let delta_u64 = delta as u64;
    match ptr.alloc_id {
        None => {
            if delta_u64 == 0 {
                Ok(ptr)
            } else {
                Err(FaultDetail::undefined_classified(
                    UbClass::PtrOffsetOverflowOrOob,
                    "non-zero pointer offset on provenance-free pointer",
                ))
            }
        }
        Some(aid) => {
            let Some(alloc) = mem.find(aid) else {
                return Err(span_fault(
                    None,
                    ptr.offset_bytes,
                    delta_u64,
                    UbClass::PtrOffsetOverflowOrOob,
                    "pointer offset into unknown allocation",
                ));
            };
            let end = u128::from(ptr.offset_bytes) + delta;
            if !alloc.live || end > alloc.bytes.len() as u128 {
                return Err(span_fault(
                    Some(alloc),
                    ptr.offset_bytes,
                    delta_u64,
                    UbClass::PtrOffsetOverflowOrOob,
                    "pointer offset out of bounds or on dead allocation",
                ));
            }
            Ok(PtrVal { offset_bytes: ptr.offset_bytes.wrapping_add(delta_u64), ..ptr })
        }
    }
}

/// Whether the already-validated `&str` slice `(ptr, len)` in `mem` holds
/// valid UTF-8, matching `Trusted.MirSemantics.strSliceUtf8InMem`.
///
/// This checks the bytes with `core::str::from_utf8`, so it also cross-checks
/// the Lean `validUtf8Bytes` state machine against the real `core` validator.
pub fn str_slice_utf8_in_mem(mem: &MemoryState, ptr: PtrVal, len: u64) -> bool {
    if len == 0 {
        return true;
    }
    let Some(aid) = ptr.alloc_id else {
        return false;
    };
    let Some(alloc) = mem.find(aid) else {
        return false;
    };
    let (Ok(start), Ok(n)) = (usize::try_from(ptr.offset_bytes), usize::try_from(len)) else {
        return false;
    };
    let Some(end) = start.checked_add(n) else {
        return false;
    };
    let Some(slice) = alloc.bytes.get(start..end) else {
        return false;
    };
    let mut raw = Vec::with_capacity(n);
    for b in slice {
        match b {
            AllocByte::Init { byte, .. } => raw.push(*byte),
            AllocByte::Uninit => return false,
        }
    }
    core::str::from_utf8(&raw).is_ok()
}

/// Validate slice-reference invariants for `&[uN]` / `&mut [uN]` in `mem`,
/// matching `Trusted.MirSemantics.sliceFromRawPartsCheck`.
pub fn slice_from_raw_parts_check(
    mem: &MemoryState,
    is_mut: bool,
    elem_size: u64,
    elem_align_log2: u32,
    ptr: PtrVal,
    len: u64,
) -> Result<Val, FaultDetail> {
    let bytes = slice_ref_raw_check(mem, is_mut, elem_size, elem_align_log2, ptr, len)?;
    if !is_slice_all_init(bytes) {
        return Err(FaultDetail::undefined_classified(
            UbClass::RefPointeeUninitOrInvalid,
            "slice reference points to uninitialized bytes",
        ));
    }
    Ok(Val::SlicePtr { ptr, len })
}

/// Check the bounds, liveness, alignment, and mutability of a slice reference
/// without reading its elements, matching
/// `Trusted.MirSemantics.sliceRefRawCheck`, and return the bytes it covers.
fn slice_ref_raw_check(
    mem: &MemoryState,
    is_mut: bool,
    elem_size: u64,
    elem_align_log2: u32,
    ptr: PtrVal,
    len: u64,
) -> Result<&[AllocByte], FaultDetail> {
    let total_bytes = u128::from(len) * u128::from(elem_size);
    if total_bytes >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return Err(FaultDetail::undefined_classified(
            UbClass::InvalidReferenceProduced,
            "slice byte length exceeds isize::MAX",
        ));
    }
    let total_u64 = total_bytes as u64;
    match ptr.alloc_id {
        None => {
            if ptr.offset_bytes == 0 || total_u64 > 0 {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "null or non-empty provenance-free slice reference",
                ));
            }
            if !offset_is_aligned(ptr.offset_bytes, elem_align_log2) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "misaligned provenance-free empty slice reference",
                ));
            }
            Ok(&[])
        }
        Some(aid) => {
            let Some(alloc) = mem.find(aid) else {
                return Err(span_fault(
                    None,
                    ptr.offset_bytes,
                    total_u64,
                    UbClass::InvalidReferenceProduced,
                    "slice reference points to unknown allocation",
                ));
            };
            if !alloc.live || !MemoryState::is_in_bounds(alloc, ptr.offset_bytes, total_u64) {
                return Err(span_fault(
                    Some(alloc),
                    ptr.offset_bytes,
                    total_u64,
                    UbClass::InvalidReferenceProduced,
                    "slice reference is dangling or out of bounds",
                ));
            }
            if !MemoryState::is_aligned(alloc, ptr.offset_bytes, elem_align_log2) {
                let class = if elem_align_log2 > alloc.align_log2 {
                    UbClass::SymbolicAllocAlignment
                } else {
                    UbClass::InvalidReferenceProduced
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "slice reference is misaligned",
                ));
            }
            if is_mut && total_u64 > 0 && alloc.mutability != Mutability::Mut {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "mutable slice reference points to immutable allocation",
                ));
            }
            let start = usize::try_from(ptr.offset_bytes).expect("in-bounds offset fits usize");
            let byte_len = usize::try_from(total_u64).expect("in-bounds length fits usize");
            Ok(&alloc.bytes[start..start + byte_len])
        }
    }
}

/// Checked `slice::get_unchecked` subslice (`[start_off..end_off]` of
/// `(ptr, len)` with element byte size `elem_size`), matching
/// `Trusted.MirSemantics.sliceGetUncheckedCheck`.
pub fn slice_get_unchecked_check(
    mem: &MemoryState,
    ptr: PtrVal,
    len: u64,
    start_off: u64,
    end_off: u64,
    elem_size: u64,
) -> Result<Val, FaultDetail> {
    if start_off > end_off || end_off > len {
        return Err(FaultDetail::undefined_classified(
            UbClass::SliceGetUncheckedOutOfBounds,
            "slice::get_unchecked range exceeds slice bounds",
        ));
    }
    let advanced = ptr_add_in_mem(mem, elem_size, ptr, start_off)?;
    Ok(Val::SlicePtr { ptr: advanced, len: end_off - start_off })
}

/// Decode a typed constant literal matching `Trusted.MirSemantics.evalConstLit`.
pub fn eval_const_lit(ty: &Ty, lit: &ConstLit) -> Result<Val, FaultDetail> {
    eval_const_lit_with_class(ty, lit, UbClass::SyntheticInvalidConstOrSwitch)
}

fn eval_const_lit_with_class(
    ty: &Ty,
    lit: &ConstLit,
    invalid_val_class: UbClass,
) -> Result<Val, FaultDetail> {
    match (ty, lit) {
        (Ty::Int(ity), ConstLit::Scalar { bits }) => {
            if (*bits & ity.width.mask()) != *bits {
                Err(FaultDetail::unsupported("scalar constant exceeds declared width"))
            } else {
                Ok(Val::Scalar(ScalarVal::new(ity.width, ity.signed, *bits)))
            }
        }
        (Ty::Bool, ConstLit::Scalar { bits }) => {
            if (*bits & 0xff) != *bits {
                Err(FaultDetail::unsupported("bool constant exceeds 8-bit scalar"))
            } else if *bits == 0 {
                Ok(Val::Bool(false))
            } else if *bits == 1 {
                Ok(Val::Bool(true))
            } else {
                Err(FaultDetail::undefined_classified(
                    invalid_val_class,
                    "invalid boolean bit pattern",
                ))
            }
        }
        (Ty::Unit, ConstLit::ZeroSized) => Ok(Val::Unit),
        (Ty::Char, ConstLit::Scalar { bits }) => {
            if (*bits & 0xffff_ffff) != *bits {
                Err(FaultDetail::unsupported("char constant exceeds 32 bits"))
            } else if is_unicode_scalar(*bits) {
                let c = char::from_u32(*bits as u32).ok_or_else(|| {
                    FaultDetail::undefined_classified(invalid_val_class, "invalid char scalar")
                })?;
                Ok(Val::Char(c))
            } else {
                Err(FaultDetail::undefined_classified(
                    invalid_val_class,
                    "surrogate or out-of-range char scalar",
                ))
            }
        }
        (Ty::Ordering, ConstLit::Scalar { bits }) => {
            if (*bits & 0xff) != *bits {
                Err(FaultDetail::unsupported("Ordering constant exceeds 8 bits"))
            } else {
                OrderingVal::from_tag_bits(*bits).map(Val::Ordering).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        invalid_val_class,
                        "invalid Ordering discriminant tag",
                    )
                })
            }
        }
        (Ty::Enum(ety), ConstLit::ZeroSized) => {
            if is_zst_enum_ty(ety) {
                Ok(Val::EnumVal { ty: ety.clone(), variant: 0 })
            } else {
                Err(FaultDetail::unsupported("ZeroSized constant on non-ZST or unadmitted enum"))
            }
        }
        (Ty::Enum(ety), ConstLit::Scalar { bits }) => match ety.tag_repr {
            EnumTagRepr::ZeroSized => {
                Err(FaultDetail::unsupported("scalar constant for zero-sized enum"))
            }
            EnumTagRepr::Scalar(tag) => {
                if !enum_admitted(ety) || (*bits & tag.width.mask()) != *bits {
                    return Err(FaultDetail::unsupported(
                        "unadmitted enum or constant exceeding tag width",
                    ));
                }
                let discr_bits = tag_bits_to_discr_bits(tag, ety.discr_width, *bits);
                find_discr_variant(discr_bits, &ety.discriminants)
                    .map(|variant| Val::EnumVal { ty: ety.clone(), variant })
                    .ok_or_else(|| {
                        FaultDetail::undefined_classified(
                            invalid_val_class,
                            "invalid fieldless enum tag",
                        )
                    })
            }
        },
        _ => Err(FaultDetail::unsupported("unsupported constant type/literal combination")),
    }
}

/// Encode the low `n` bytes (`<= 16`) of `value` in byte order `endian`.
pub fn encode_uint(endian: TargetEndian, n: usize, value: u128) -> Vec<u8> {
    let le = value.to_le_bytes();
    let mut out: Vec<u8> = (0..n).map(|i| *le.get(i).unwrap_or(&0)).collect();
    if endian == TargetEndian::Big {
        out.reverse();
    }
    out
}

/// Decode up to 16 bytes in byte order `endian` into an unsigned `u128`.
pub fn decode_uint(endian: TargetEndian, bytes: &[u8]) -> u128 {
    let mut acc = 0u128;
    match endian {
        TargetEndian::Little => {
            for (idx, &b) in bytes.iter().enumerate() {
                if idx < 16 {
                    acc |= u128::from(b) << (idx * 8);
                }
            }
        }
        TargetEndian::Big => {
            for &b in bytes {
                acc = (acc << 8) | u128::from(b);
            }
        }
    }
    acc
}

fn init_bytes(bytes: &[AllocByte]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(bytes.len());
    for byte in bytes {
        match byte {
            AllocByte::Uninit => return None,
            AllocByte::Init { byte, .. } => out.push(*byte),
        }
    }
    Some(out)
}

fn init_alloc_bytes(raw: Vec<u8>, prov: Option<u64>) -> Vec<AllocByte> {
    raw.into_iter().map(|byte| AllocByte::Init { byte, prov }).collect()
}

/// Check initialization and extract uniform provenance across `bytes`,
/// matching `Trusted.MirSemantics.readPtrProv?`.
pub fn read_ptr_prov(bytes: &[AllocByte]) -> Option<Option<u64>> {
    let (first, rest) = bytes.split_first()?;
    let AllocByte::Init { prov: mut cur, .. } = *first else {
        return None;
    };
    for byte in rest {
        let AllocByte::Init { prov, .. } = *byte else {
            return None;
        };
        cur = match (cur, prov) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        };
    }
    Some(cur)
}

/// Encode runtime value `val` of type `ty` into bytes matching
/// `Trusted.MirSemantics`'s `encodeVal` (v1) and `encodeValV2` (v2).
pub fn encode_val(
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    enable_profile_v2: bool,
) -> Result<Vec<AllocByte>, FaultDetail> {
    if !check_val(val, ty, enable_profile_v2) {
        return Err(FaultDetail::unsupported("value does not match declared storage type"));
    }
    if enable_profile_v2 {
        let word = TargetLayout::current().pointer_bytes();
        match (ty, val) {
            (Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }, Val::Ptr(p)) => {
                if pointee.is_unsized() {
                    return Err(FaultDetail::unsupported(
                        "cannot encode thin pointer for unsized pointee",
                    ));
                }
                return Ok(init_alloc_bytes(
                    encode_uint(endian, word, u128::from(p.offset_bytes)),
                    p.alloc_id,
                ));
            }
            (Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }, Val::SlicePtr { ptr, len })
                if matches!(pointee.as_ref(), Ty::Slice { .. } | Ty::Str) =>
            {
                let mut out = init_alloc_bytes(
                    encode_uint(endian, word, u128::from(ptr.offset_bytes)),
                    ptr.alloc_id,
                );
                out.extend(init_alloc_bytes(encode_uint(endian, word, u128::from(*len)), None));
                return Ok(out);
            }
            (Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }, Val::DynPtr { ptr, vtable })
                if matches!(pointee.as_ref(), Ty::DynTrait { .. }) =>
            {
                let mut out = init_alloc_bytes(
                    encode_uint(endian, word, u128::from(ptr.offset_bytes)),
                    ptr.alloc_id,
                );
                out.extend(adt_codec::enc_vtable(endian, *vtable)?);
                return Ok(out);
            }
            (Ty::RangeTo { elem }, Val::RangeTo(bound))
            | (Ty::RangeFrom { elem }, Val::RangeFrom(bound))
                if elem.is_usize() =>
            {
                return Ok(init_alloc_bytes(encode_uint(endian, word, u128::from(*bound)), None));
            }
            _ => {
                if let Some(bytes) = adt_codec::encode_val_v2(endian, ty, val)? {
                    return Ok(bytes);
                }
            }
        }
    }
    if let (Some(ity), Val::Tuple(fields)) = (ty.as_overflow_pair(), val)
        && fields.len() == 2
        && let (Val::Scalar(sv), Val::Bool(overflowed)) = (&fields[0], &fields[1])
    {
        let width_bytes = ity.width.byte_size();
        let mut out = init_alloc_bytes(encode_uint(endian, width_bytes, sv.bits), None);
        out.push(AllocByte::Init { byte: u8::from(*overflowed), prov: None });
        out.resize(overflow_pair_layout(ity.width).size as usize, AllocByte::Uninit);
        return Ok(out);
    }
    match (ty, val) {
        (Ty::Int(ity), Val::Scalar(sv)) => {
            Ok(init_alloc_bytes(encode_uint(endian, ity.width.byte_size(), sv.bits), None))
        }
        (Ty::Bool, Val::Bool(b)) => Ok(vec![AllocByte::Init { byte: u8::from(*b), prov: None }]),
        (Ty::Char, Val::Char(c)) => {
            Ok(init_alloc_bytes(encode_uint(endian, 4, u128::from(u32::from(*c))), None))
        }
        (Ty::Ordering, Val::Ordering(ord)) => {
            Ok(init_alloc_bytes(encode_uint(endian, 1, ord.tag_bits()), None))
        }
        (Ty::Unit, Val::Unit) => Ok(Vec::new()),
        (Ty::Enum(ety), Val::EnumVal { variant, .. }) => match ety.tag_repr {
            EnumTagRepr::ZeroSized => Ok(Vec::new()),
            EnumTagRepr::Scalar(tag) => {
                let Some(&disc) = ety.discriminants.get(*variant) else {
                    return Err(FaultDetail::unsupported("enum variant index out of bounds"));
                };
                Ok(init_alloc_bytes(encode_uint(endian, tag.width.byte_size(), disc), None))
            }
        },
        _ => Err(FaultDetail::unsupported("cannot encode unsupported (ty, val) pair to bytes")),
    }
}

/// Decode `bytes` of type `ty` matching `Trusted.MirSemantics.decodeVal`
/// (Profile v1) and `decodeValV2` (Profile v2), subject to a cumulative host
/// [`MAX_HOST_DECODE_NODES`] node budget.
pub fn decode_val(
    endian: TargetEndian,
    ty: &Ty,
    bytes: &[AllocByte],
    enable_profile_v2: bool,
) -> Result<Option<Val>, FaultDetail> {
    let mut budget = MAX_HOST_DECODE_NODES;
    decode_val_with_budget(endian, ty, bytes, enable_profile_v2, &mut budget)
}

pub(super) fn decode_val_with_budget(
    endian: TargetEndian,
    ty: &Ty,
    bytes: &[AllocByte],
    enable_profile_v2: bool,
    budget: &mut u64,
) -> Result<Option<Val>, FaultDetail> {
    charge_decode_nodes(budget, 1)?;
    if enable_profile_v2 {
        let word = TargetLayout::current().pointer_bytes();
        match ty {
            Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. } => {
                let exclusive = matches!(ty, Ty::Ref { mutability: Mutability::Mut, .. });
                if **pointee == Ty::FmtFormatter && !exclusive {
                    return Err(FaultDetail::unsupported("unsupported formatter pointer"));
                }
                if pointee.is_unsized() {
                    if bytes.len() != 2 * word {
                        return Err(FaultDetail::unsupported("wide pointer byte length mismatch"));
                    }
                    let (p_bytes, m_bytes) = bytes.split_at(word);
                    let (Some(p_raw), Some(prov), Some(m_raw)) =
                        (init_bytes(p_bytes), read_ptr_prov(p_bytes), init_bytes(m_bytes))
                    else {
                        return Ok(None);
                    };
                    let ptr = PtrVal {
                        alloc_id: prov,
                        offset_bytes: decode_uint(endian, &p_raw) as u64,
                        width: IntWidth::Isize,
                    };
                    let meta = decode_uint(endian, &m_raw) as u64;
                    if !matches!(pointee.as_ref(), Ty::DynTrait { .. }) {
                        return Ok(Some(Val::SlicePtr { ptr, len: meta }));
                    }
                    let is_vtable = read_ptr_prov(m_bytes) == Some(adt_codec::VTABLE_PROV);
                    return Ok(is_vtable.then_some(Val::DynPtr { ptr, vtable: meta }));
                }
                if bytes.len() != word {
                    return Err(FaultDetail::unsupported("thin pointer byte length mismatch"));
                }
                return match (init_bytes(bytes), read_ptr_prov(bytes)) {
                    (Some(p_raw), Some(prov)) => Ok(Some(Val::Ptr(PtrVal {
                        alloc_id: prov,
                        offset_bytes: decode_uint(endian, &p_raw) as u64,
                        width: IntWidth::Isize,
                    }))),
                    _ => Ok(None),
                };
            }
            Ty::RangeTo { elem } if elem.is_usize() => {
                if bytes.len() != word {
                    return Err(FaultDetail::unsupported("RangeTo byte length mismatch"));
                }
                return Ok(
                    init_bytes(bytes).map(|raw| Val::RangeTo(decode_uint(endian, &raw) as u64))
                );
            }
            Ty::RangeFrom { elem } if elem.is_usize() => {
                if bytes.len() != word {
                    return Err(FaultDetail::unsupported("RangeFrom byte length mismatch"));
                }
                return Ok(
                    init_bytes(bytes).map(|raw| Val::RangeFrom(decode_uint(endian, &raw) as u64))
                );
            }
            _ => {
                if let Some(res) = adt_codec::decode_val_v2(endian, ty, bytes, budget)? {
                    return Ok(res);
                }
            }
        }
    }
    if matches!(ty, Ty::Never) {
        return Ok(None);
    }
    if let Some(ity) = ty.as_overflow_pair() {
        let pair_layout = overflow_pair_layout(ity.width);
        if (bytes.len() as u64) != pair_layout.size {
            return Err(FaultDetail::unsupported("overflow pair byte length mismatch"));
        }
        let width_bytes = ity.width.byte_size();
        let (Some(int_raw), Some(bool_raw)) =
            (init_bytes(&bytes[..width_bytes]), init_bytes(&bytes[width_bytes..width_bytes + 1]))
        else {
            return Ok(None);
        };
        let int_val = eval_const_lit_with_class(
            &Ty::Int(ity),
            &ConstLit::Scalar { bits: decode_uint(endian, &int_raw) },
            UbClass::InvalidMemoryValue,
        )?;
        let bool_val = eval_const_lit_with_class(
            &Ty::Bool,
            &ConstLit::Scalar { bits: decode_uint(endian, &bool_raw) },
            UbClass::InvalidMemoryValue,
        )?;
        charge_decode_nodes(budget, 2)?;
        return Ok(Some(Val::Tuple(vec![int_val, bool_val])));
    }
    let Some(layout) = layout_of_ty(ty, false) else {
        return Err(FaultDetail::unsupported("type has no layout"));
    };
    if (bytes.len() as u64) != layout.size {
        return Err(FaultDetail::unsupported("byte length differs from type layout"));
    }
    if layout.size == 0 {
        let val = eval_const_lit_with_class(ty, &ConstLit::ZeroSized, UbClass::InvalidMemoryValue)?;
        return Ok(Some(val));
    }
    let Some(raw) = init_bytes(bytes) else {
        return Ok(None);
    };
    let val = eval_const_lit_with_class(
        ty,
        &ConstLit::Scalar { bits: decode_uint(endian, &raw) },
        UbClass::InvalidMemoryValue,
    )?;
    Ok(Some(val))
}

/// Load an indirect value from memory matching
/// `Trusted.MirSemantics.loadIndirect` (Profile v1) and `loadIndirectV2`
/// (Profile v2).
pub fn load_indirect(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    place: MemPlace,
    enable_profile_v2: bool,
) -> Result<Option<Val>, FaultDetail> {
    let mut budget = MAX_HOST_DECODE_NODES;
    load_indirect_with_budget(mem, endian, ty, place, enable_profile_v2, &mut budget)
}

pub(crate) fn load_indirect_with_budget(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    place: MemPlace,
    enable_profile_v2: bool,
    budget: &mut u64,
) -> Result<Option<Val>, FaultDetail> {
    let Some(layout) = layout_of_ty(ty, enable_profile_v2) else {
        return Err(FaultDetail::unsupported("cannot load indirect local without layout"));
    };
    let bytes = mem.read_bytes(place, layout.size, layout.align_log2)?;
    decode_val_with_budget(endian, ty, &bytes, enable_profile_v2, budget)
}

/// Store `val` of type `ty` into an indirect memory place matching
/// `Trusted.MirSemantics.storeIndirect` / `storeIndirectV2`.
pub fn store_indirect(
    mem: &mut MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    place: MemPlace,
    val: &Val,
    enable_profile_v2: bool,
) -> Result<(), FaultDetail> {
    let Some(layout) = layout_of_ty(ty, enable_profile_v2) else {
        return Err(FaultDetail::unsupported("cannot store indirect local without layout"));
    };
    let bytes = encode_val(endian, ty, val, enable_profile_v2)?;
    mem.write_bytes(place, layout.align_log2, &bytes)
}

/// Mark bytes of `ty` at `place` uninitialized (`deinitIndirect` /
/// `deinitIndirectV2`).
pub fn deinit_indirect(
    mem: &mut MemoryState,
    ty: &Ty,
    place: MemPlace,
    enable_profile_v2: bool,
) -> Result<(), FaultDetail> {
    let Some(layout) = layout_of_ty(ty, enable_profile_v2) else {
        return Err(FaultDetail::unsupported("cannot deinitialize indirect local without layout"));
    };
    mem.write_uninit(place, layout.size, layout.align_log2)
}

/// Whether every initialized byte string of the size of `ty` is a valid value
/// of it: an integer or float, or an array or vector of them. Validating such
/// a pointee needs no decoding.
fn is_valid_when_init(ty: &Ty) -> bool {
    match ty {
        Ty::Int(_) | Ty::Float { .. } => true,
        Ty::Simd { .. } => simd_elem(ty).is_some(),
        Ty::Array { elem, .. } => is_valid_when_init(elem),
        _ => false,
    }
}

/// Check that `bytes` hold one valid `ty`, classifying every failure as an
/// invalid reference pointee.
fn pointee_bytes_valid(
    endian: TargetEndian,
    ty: &Ty,
    bytes: &[AllocByte],
) -> Result<(), FaultDetail> {
    let invalid =
        |reason| FaultDetail::undefined_classified(UbClass::RefPointeeUninitOrInvalid, reason);
    if is_valid_when_init(ty) && !bytes.is_empty() {
        if is_slice_all_init(bytes) {
            return Ok(());
        }
        return Err(invalid("reference points to uninitialized or uninhabited memory"));
    }
    match decode_val(endian, ty, bytes, true) {
        Ok(Some(_)) => Ok(()),
        Ok(None) => Err(invalid(if bytes.is_empty() {
            "reference points to uninhabited or invalid ZST pointee"
        } else {
            "reference points to uninitialized or uninhabited memory"
        })),
        Err(err) if err.kind == FaultKind::Undefined => {
            Err(FaultDetail::undefined_classified(UbClass::RefPointeeUninitOrInvalid, err.reason))
        }
        Err(err) => Err(err),
    }
}

/// Check that `bytes` hold valid elements of type `elem`, each of `size` bytes.
fn elems_valid(
    endian: TargetEndian,
    elem: &Ty,
    size: u64,
    bytes: &[AllocByte],
) -> Result<(), FaultDetail> {
    if is_valid_when_init(elem) && !bytes.is_empty() {
        return pointee_bytes_valid(endian, elem, bytes);
    }
    // An element of size 0 has no bytes to check.
    let size = usize::try_from(size).unwrap_or(usize::MAX).max(1);
    bytes.chunks(size).try_for_each(|b| pointee_bytes_valid(endian, elem, b))
}

/// A reference that is being checked: the memory that it may point to, and the
/// allocations between it and the value that holds it.
struct RefCheck<'a> {
    mem: &'a MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    outer: Vec<Owned>,
}

impl<'a> RefCheck<'a> {
    fn new(mem: &'a MemoryState, endian: TargetEndian, req_mut: Mutability) -> Self {
        Self { mem, endian, is_mut: req_mut == Mutability::Mut, outer: Vec::new() }
    }

    /// Bytes of a sized pointee, whose place is live, in bounds, aligned, and
    /// writable for `&mut`.
    fn place_bytes(&self, lay: LayoutData, ptr: PtrVal) -> Result<&'a [AllocByte], FaultDetail> {
        let invalid = |class, reason| Err(FaultDetail::undefined_classified(class, reason));
        let Some(aid) = ptr.alloc_id else {
            return if ptr.offset_bytes == 0 || lay.size > 0 {
                invalid(
                    UbClass::InvalidReferenceProduced,
                    "null or non-ZST provenance-free reference",
                )
            } else if !offset_is_aligned(ptr.offset_bytes, lay.align_log2) {
                invalid(
                    UbClass::InvalidReferenceProduced,
                    "misaligned provenance-free ZST reference",
                )
            } else {
                Ok(&[])
            };
        };
        let dangling = |alloc, reason| {
            let class = UbClass::InvalidReferenceProduced;
            Err(span_fault(alloc, ptr.offset_bytes, lay.size, class, reason))
        };
        let Some(alloc) = self.mem.find(aid) else {
            return dangling(None, "reference points to unknown allocation");
        };
        if !alloc.live || !MemoryState::is_in_bounds(alloc, ptr.offset_bytes, lay.size) {
            return dangling(Some(alloc), "reference is dangling or out of bounds");
        }
        if !MemoryState::is_aligned(alloc, ptr.offset_bytes, lay.align_log2) {
            let class = if lay.align_log2 > alloc.align_log2 {
                UbClass::SymbolicAllocAlignment
            } else {
                UbClass::InvalidReferenceProduced
            };
            return invalid(class, "reference is misaligned");
        }
        if self.is_mut && lay.size > 0 && alloc.mutability != Mutability::Mut {
            return invalid(
                UbClass::InvalidReferenceProduced,
                "mutable reference points to immutable allocation",
            );
        }
        let start = usize::try_from(ptr.offset_bytes).expect("in-bounds offset fits usize");
        let len = usize::try_from(lay.size).expect("in-bounds size fits usize");
        Ok(&alloc.bytes[start..start + len])
    }

    /// Check a reference to a sized type.
    fn thin(&mut self, pointee: &Ty, ptr: PtrVal) -> Result<(), FaultDetail> {
        let Some(lay) = layout_of_ty(pointee, true) else {
            return Err(FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG));
        };
        let bytes = self.place_bytes(lay, ptr)?;
        self.outer.extend(ptr.alloc_id.map(Owned::Alloc));
        self.value_bytes(pointee, bytes)
    }

    /// A key, position or cursor option can hold an active shared loan.
    /// Include the outer slot while following the referent's owners.
    fn key_enum(&mut self, ty: &Ty, ptr: PtrVal) -> Result<Val, FaultDetail> {
        if self.is_mut {
            return Err(FaultDetail::unsupported(
                "mutable reference to a shared key or cursor slot",
            ));
        }
        let Some(lay) = layout_of_ty(ty, true) else {
            return Err(FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG));
        };
        let bytes = self.place_bytes(lay, ptr)?;
        let invalid = || {
            FaultDetail::undefined_classified(
                UbClass::RefPointeeUninitOrInvalid,
                "reference to an invalid key or cursor enum",
            )
        };
        let val = decode_val(self.endian, ty, bytes, true)?.ok_or_else(invalid)?;
        self.outer.extend(ptr.alloc_id.map(Owned::Alloc));
        let (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) = (ty, &val) else {
            return Err(invalid());
        };
        let (Some(Ty::Struct(sty)), Val::Tuple(vals)) =
            (aty.variants.get(*variant), payload.as_ref())
        else {
            return Err(invalid());
        };
        for (field, val) in sty.fields.iter().zip(vals) {
            match (field, val) {
                (Ty::Ref { pointee, .. }, Val::SlicePtr { ptr, len }) => match pointee.as_ref() {
                    Ty::Slice { elem } => self.slice(elem, *ptr, *len)?,
                    _ => return Err(invalid()),
                },
                (Ty::Ref { pointee, .. }, Val::Ptr(ptr)) => self.thin(pointee, *ptr)?,
                (owned, val) => OwnedBuffers {
                    mem: self.mem,
                    endian: self.endian,
                    is_mut: false,
                    owned: self.outer.clone(),
                }
                .check(owned, val)?,
            }
        }
        Ok(val)
    }

    /// Check a reference to a slice of `elem`.
    fn slice(&mut self, elem: &Ty, ptr: PtrVal, len: u64) -> Result<(), FaultDetail> {
        if !self.is_mut && (crate::value::is_stored_pair(elem) || is_byte_cow(elem)) {
            // A shared builder slice can start inside an allocation.
            // Validate each loan and keep a single owner set across all
            // active Cow variants, including the enclosing buffer itself.
            let lay = layout_of_ty(elem, true)
                .ok_or_else(|| FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG))?;
            slice_ref_raw_check(self.mem, false, lay.size, lay.align_log2, ptr, len)?;
            let mut owned = OwnedBuffers {
                mem: self.mem,
                endian: self.endian,
                is_mut: false,
                owned: ptr.alloc_id.map(Owned::Alloc).into_iter().collect(),
            };
            for item in heap::read_elems(self.mem, self.endian, elem, ptr, len)? {
                refs_valid_in_mem(self.mem, self.endian, elem, &item)?;
                owned.check(elem, &item)?;
            }
            return Ok(());
        }
        if !is_sized_no_ref_v2(elem) && !is_owned_data_ty_v2(elem) {
            return Err(FaultDetail::unsupported("unsupported slice reference element type"));
        }
        let Some(lay) = layout_of_ty(elem, true) else {
            return Err(FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG));
        };
        if is_valid_when_init(elem) {
            return slice_from_raw_parts_check(
                self.mem,
                self.is_mut,
                lay.size,
                lay.align_log2,
                ptr,
                len,
            )
            .map(|_| ());
        }
        if len > 0 && is_uninhabited_v2(elem) {
            return Err(FaultDetail::undefined_classified(
                UbClass::RefPointeeUninitOrInvalid,
                "non-empty slice reference to an uninhabited element type",
            ));
        }
        let bytes = slice_ref_raw_check(self.mem, self.is_mut, lay.size, lay.align_log2, ptr, len)?;
        let by_elem = has_interior_mutability_v2(elem) || has_heap_handle_v2(elem);
        if !by_elem || bytes.is_empty() {
            return elems_valid(self.endian, elem, lay.size, bytes);
        }
        self.outer.extend(ptr.alloc_id.map(Owned::Alloc));
        let mut owned = OwnedBuffers {
            mem: self.mem,
            endian: self.endian,
            is_mut: self.is_mut,
            owned: self.outer.clone(),
        };
        for elem_bytes in bytes.chunks(lay.size as usize) {
            if has_interior_mutability_v2(elem) {
                self.value_bytes(elem, elem_bytes)?;
            } else {
                pointee_bytes_valid(self.endian, elem, elem_bytes)?;
                if let Some(val) = decode_val(self.endian, elem, elem_bytes, true)? {
                    owned.check(elem, &val)?;
                }
            }
        }
        Ok(())
    }

    /// Check that `bytes` hold a valid `ty` whose heap buffers are valid too.
    /// The contents of a cell may change behind a shared reference, so nothing
    /// is known about them (`refPointeeBytesValidV2`).
    fn value_bytes(&self, ty: &Ty, bytes: &[AllocByte]) -> Result<(), FaultDetail> {
        if has_interior_mutability_v2(ty) {
            return match ty {
                Ty::Struct(sty) => {
                    sty.layout.field_offsets.iter().zip(&sty.fields).try_for_each(|(&off, f)| {
                        let field = layout_of_ty(f, true)
                            .and_then(|l| bytes.get(off..off + l.size as usize))
                            .ok_or_else(|| FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG))?;
                        self.value_bytes(f, field)
                    })
                }
                Ty::RecAdt { defn, .. } => self.value_bytes(defn, bytes),
                _ => Ok(()),
            };
        }
        pointee_bytes_valid(self.endian, ty, bytes)?;
        if !has_heap_handle_v2(ty) {
            return Ok(());
        }
        let Some(val) = decode_val(self.endian, ty, bytes, true)? else { return Ok(()) };
        OwnedBuffers {
            mem: self.mem,
            endian: self.endian,
            is_mut: self.is_mut,
            owned: self.outer.clone(),
        }
        .check(ty, &val)
    }
}

/// Read the NonNull slot of the private service Arc. Its allocation
/// must contain two live counts and an initialized token without
/// provenance. No access to the service fields is exposed.
pub(crate) fn read_service_arc(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
) -> Result<PtrVal, FaultDetail> {
    let invalid = || FaultDetail::undefined("invalid service Arc");
    let place = MemPlace { alloc_id: ptr.alloc_id.ok_or_else(invalid)?, offset: ptr.offset_bytes };
    let Some(Val::Tuple(fields)) = load_indirect(mem, endian, ty, place, true)? else {
        return Err(invalid());
    };
    service_arc_inner(mem, ty, &fields)
}

fn service_arc_inner(mem: &MemoryState, ty: &Ty, fields: &[Val]) -> Result<PtrVal, FaultDetail> {
    let invalid = || FaultDetail::undefined("invalid service Arc");
    let layout = crate::value::arc_service_layout(ty).ok_or_else(invalid)?;
    let [Val::Ptr(p)] = fields else { return Err(invalid()) };
    let id = p.alloc_id.ok_or_else(invalid)?;
    let a = mem.find(id).ok_or_else(invalid)?;
    let live_count = |bs: &[AllocByte]| {
        bs.iter().any(|b| matches!(b, AllocByte::Init { byte, .. } if *byte != 0))
    };
    if id == 0
        || p.width != IntWidth::Isize
        || p.offset_bytes != 0
        || !a.live
        || a.align_log2 != 3
        || a.mutability != Mutability::Mut
        || a.bytes.len() != layout.size + 16
        || !crate::value::is_opaque_token(&a.bytes)
        || !live_count(&a.bytes[..8])
        || !live_count(&a.bytes[8..16])
    {
        return Err(invalid());
    }
    Ok(*p)
}

/// The table's tracker and optional concrete queue own service counts
/// outside the record. A stub-managed queue has only its opaque token.
fn table_arcs(mem: &MemoryState, ty: &Ty, value: &Val) -> Result<Vec<PtrVal>, FaultDetail> {
    let invalid = || FaultDetail::undefined("invalid table service");
    let (Ty::Struct(s), Val::Tuple(fields)) = (ty, value) else { return Err(invalid()) };
    let [_, _, _, queue, _, tracker, _, _] = s.fields.as_slice() else { return Err(invalid()) };
    let [_, _, _, q, _, Val::Tuple(t), _, _] = fields.as_slice() else { return Err(invalid()) };
    let mut arcs = vec![service_arc_inner(mem, tracker, t)?];
    match q {
        Val::Tuple(slot) => arcs.push(service_arc_inner(mem, queue, slot)?),
        _ if crate::value::is_opaque_val(q, queue) => {}
        _ => return Err(invalid()),
    }
    Ok(arcs)
}

/// Validate Rust language validity invariants for a reference value in `mem`
/// (`Trusted.MirSemantics.refValidInMemWithVTables`).
pub fn ref_valid_in_mem(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    pointee: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    follow_ref(mem, endian, req_mut, pointee, val).map_err(|err| {
        if stored_ref_is_wrong(mem, endian, pointee, val) {
            FaultDetail::unsupported(err.reason)
        } else {
            err
        }
    })
}

/// Whether the reference `val`, which is not valid, points to a valid place for
/// a `pointee` that holds references or service handles. Then there is no
/// verdict about it (`storedRefValidV2`).
fn stored_ref_is_wrong(mem: &MemoryState, endian: TargetEndian, pointee: &Ty, val: &Val) -> bool {
    let place = RefCheck::new(mem, endian, Mutability::Shared);
    match (pointee, val) {
        (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) if has_ref_leaf_v2(elem) => {
            layout_of_ty(elem, true).is_some_and(|lay| {
                slice_ref_raw_check(mem, false, lay.size, lay.align_log2, *ptr, *len).is_ok()
            })
        }
        (pt, Val::Ptr(p))
            if has_ref_leaf_v2(pt)
                || crate::value::is_table_owner(pt)
                || crate::value::arc_service_layout(pt).is_some() =>
        {
            layout_of_ty(pt, true).is_some_and(|lay| place.place_bytes(lay, *p).is_ok())
        }
        _ => false,
    }
}

fn follow_ref(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    pointee: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    let mut check = RefCheck::new(mem, endian, req_mut);
    match (pointee, val) {
        (Ty::Str, Val::SlicePtr { ptr, len }) => {
            slice_from_raw_parts_check(mem, check.is_mut, 1, 0, *ptr, *len).map(|_| ())
        }
        (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => check.slice(elem, *ptr, *len),
        (Ty::Str | Ty::Slice { .. }, _) => {
            Err(FaultDetail::unsupported("slice reference requires a SlicePtr runtime value"))
        }
        (Ty::DynTrait { trait_id }, Val::DynPtr { ptr, vtable }) => {
            let concrete = dyn_concrete_ty(mem, *trait_id, *vtable)?;
            check.thin(concrete, *ptr)
        }
        // The formatter is opaque: only its first byte must be writable.
        (Ty::FmtFormatter, Val::Ptr(p)) if check.is_mut => {
            check.place_bytes(LayoutData { size: 1, align_log2: 0 }, *p).map(|_| ())
        }
        (Ty::Ref { mutability: inner_mut, pointee: inner_pt }, Val::Ptr(p))
            if !check.is_mut
                && (is_supported_nested_ref_v2(inner_pt)
                    || matches!(inner_pt.as_ref(), Ty::Range { elem } if elem.is_usize())) =>
        {
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG));
            };
            let slot = check.place_bytes(lay, *p)?;
            let Some(inner_val) = decode_val(endian, pointee, slot, true)? else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::RefPointeeUninitOrInvalid,
                    "two-level reference points to uninitialized inner reference slot",
                ));
            };
            let mut inner = RefCheck::new(mem, endian, *inner_mut);
            inner.outer.extend(p.alloc_id.map(Owned::Alloc));
            match (inner_pt.as_ref(), &inner_val) {
                (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => inner.slice(elem, *ptr, *len),
                (Ty::Str, Val::SlicePtr { ptr, len }) => {
                    slice_from_raw_parts_check(mem, inner.is_mut, 1, 0, *ptr, *len).map(|_| ())
                }
                (pt, Val::Ptr(inner_ptr)) => inner.thin(pt, *inner_ptr),
                _ => Err(FaultDetail::unsupported("unsupported two-level reference value")),
            }
        }
        (pt, Val::Ptr(p)) if !check.is_mut && crate::value::arc_service_layout(pt).is_some() => {
            read_service_arc(mem, endian, pt, *p).map(|_| ())
        }
        (pt, Val::Ptr(p))
            if check.is_mut
                && (crate::value::is_pair_cursor(pt) || crate::value::is_record_cursor(pt)) =>
        {
            check.thin(pt, *p)
        }
        (pt, Val::Ptr(p))
            if crate::value::is_table_owner(pt)
                || crate::value::is_loan_record(pt, check.is_mut) =>
        {
            let lay = layout_of_ty(pt, true)
                .ok_or_else(|| FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG))?;
            let bytes = check.place_bytes(lay, *p)?;
            let owner = decode_val(endian, pt, bytes, true)?
                .ok_or_else(|| FaultDetail::undefined("invalid service loans"))?;
            if crate::value::is_table_owner(pt) {
                table_arcs(mem, pt, &owner)?;
                check.outer.extend(p.alloc_id.map(Owned::Alloc));
                OwnedBuffers { mem, endian, is_mut: check.is_mut, owned: check.outer }
                    .check(pt, &owner)
            } else {
                refs_valid_in_mem(mem, endian, pt, &owner)
            }
        }
        (pt, Val::Ptr(p)) if is_key_enum_receiver(pt) || crate::value::is_cursor_option(pt) => {
            check.key_enum(pt, *p).map(|_| ())
        }
        (pt, Val::Ptr(p)) if is_ref_holder_ty_v2(pt) => check.holder(pt, *p),
        (pt, Val::Ptr(p)) => {
            if !is_supported_pointee_v2(pt)
                && !is_iterator_ty_v2(pt)
                && !crate::value::is_buffer_cursor(pt)
                && !crate::value::is_record_cursor(pt)
                && !crate::value::is_child_chain(pt, true)
                && !crate::value::is_borrowing_vec(pt)
                && !crate::value::is_stored_pair(pt)
                && !is_owned_data_ty_v2(pt)
            {
                return Err(FaultDetail::unsupported("unsupported reference pointee type"));
            }
            check.thin(pt, *p)
        }
        _ => Err(FaultDetail::unsupported("reference type requires a pointer runtime value")),
    }
}

/// Check the shared reference `ptr` to the `Cow` or `Bound` of type `ty` and
/// read what it points to.
pub(crate) fn read_key_enum(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
) -> Result<Val, FaultDetail> {
    RefCheck::new(mem, endian, Mutability::Shared).key_enum(ty, ptr)
}

/// The type behind a trait-object pointer, from the vtable that it names.
pub(crate) fn dyn_concrete_ty(
    mem: &MemoryState,
    trait_id: u32,
    vtable: u64,
) -> Result<&Ty, FaultDetail> {
    let invalid = |reason| FaultDetail::undefined(reason);
    let vt = mem.vtable(vtable).ok_or_else(|| invalid("trait object with an unknown vtable"))?;
    if vt.trait_id != trait_id || !is_dyn_concrete_ty_v2(&vt.concrete_ty) {
        return Err(invalid("trait object with the vtable of another trait"));
    }
    let described = LayoutData { size: vt.size, align_log2: vt.align_log2 };
    if layout_of_ty(&vt.concrete_ty, true) != Some(described) {
        return Err(invalid("vtable disagrees with the layout of its type"));
    }
    Ok(&vt.concrete_ty)
}

/// Whether `err` is a limit of the evaluator, which says nothing about whether
/// the reference that [`ref_valid_in_mem`] checked is valid.
fn is_evaluator_limit(err: &FaultDetail) -> bool {
    err.kind == FaultKind::Unsupported
        && [HOST_ZST_ARRAY_LIMIT_MSG, HOST_DECODE_NODE_LIMIT_MSG, NO_POINTEE_LAYOUT_MSG]
            .contains(&err.reason.as_str())
}

/// Validate all references inside `(ty, val)` against `mem`, matching
/// `Trusted.MirSemantics.refsValidInMem`.
///
/// Lean's `refsValidInMem` is `false` whenever `refValidInMem` returns an
/// error, so the error here is the fault of the step that needs the value
/// ([`values_fault`]). Where that is the fault of the check of a reference
/// itself, the step calls [`ref_or_refs_valid`] instead.
pub fn refs_valid_in_mem(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    check_refs(mem, endian, false, ty, val)
        .map_err(|err| values_fault(Held::one(mem, endian, ty, val), err))
}

/// Like [`refs_valid_in_mem`], but a reference to a place that holds
/// references, or one that only Tree Borrows has, keeps the fault that
/// [`ref_valid_in_mem`] names (`Trusted.MirSemantics.refFaultV2`).
pub(crate) fn ref_or_refs_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    let held = Held::one(mem, endian, ty, val);
    check_refs(mem, endian, false, ty, val).map_err(|err| match ty {
        Ty::Ref { .. }
            if (leads_to_refs_v2(ty) || !is_supported_v2_local_ty(ty))
                && !held.has_stale_empty_ref(mem) =>
        {
            err
        }
        _ => values_fault(held, err),
    })
}

/// `err`, which says why a slice in the private state `val` of an iterator of
/// type `ty` is not valid or overlaps another one, with the kind of fault that
/// a step has then (`Trusted.MirSemantics.iteratorFaultV2`).
pub(crate) fn iterator_fault(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    err: FaultDetail,
) -> FaultDetail {
    // Every model has the iterators over scalars.
    if is_slice_iterator_state(ty) && is_iterator_receiver_v2(ty) {
        values_fault(Held::one(mem, endian, ty, val), err)
    } else {
        FaultDetail::unsupported(err.reason)
    }
}

/// `Trusted.MirSemantics.refsValidInMem`, with the reason of a failure. It
/// checks only the place of a slice iterator behind a reference unless
/// `iterators` is set.
fn check_refs(
    mem: &MemoryState,
    endian: TargetEndian,
    iterators: bool,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    match (ty, val) {
        (Ty::Ref { mutability, pointee }, v) => {
            ref_valid_in_mem(mem, endian, *mutability, pointee, v).and_then(|()| match iterators {
                true => iterator_slices_valid(mem, endian, ty, v),
                false => Ok(()),
            })
        }
        (Ty::RawPtr { pointee, .. }, Val::DynPtr { vtable, .. }) => match pointee.as_ref() {
            Ty::DynTrait { trait_id } => dyn_concrete_ty(mem, *trait_id, *vtable).map(|_| ()),
            _ => Ok(()),
        },
        (Ty::DynMetadata { trait_id }, Val::DynMeta(vtable)) => {
            dyn_concrete_ty(mem, *trait_id, *vtable).map(|_| ())
        }
        (Ty::Vec { .. } | Ty::Box { .. } | Ty::RecAdt { .. }, v) => {
            owned_valid(mem, endian, true, ty, v)
        }
        (Ty::AdtEnum(_) | Ty::Array { .. }, v)
            if has_heap_handle_v2(ty)
                && !matches!(ty, Ty::Array { elem, .. } if crate::value::is_stored_pair(elem))
                && !is_ref_enum_ty_v2(ty)
                && !is_byte_cow(ty)
                && !is_ref_holder_ty_v2(ty) =>
        {
            owned_valid(mem, endian, true, ty, v)
        }
        (Ty::UnsafeCell { inner }, v) => check_refs(mem, endian, iterators, inner, v),
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => {
            check_refs_list(mem, endian, iterators, fields, vals)
        }
        (Ty::Option { elem }, Val::OptionVal(Some(inner))) => {
            check_refs(mem, endian, iterators, elem, inner)
        }
        (Ty::Array { elem, .. }, Val::Array(vals)) if elem.has_ref_v2() => {
            vals.iter().try_for_each(|v| check_refs(mem, endian, iterators, elem, v))
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => match aty.variants.get(*variant) {
            Some(vty) => check_refs(mem, endian, iterators, vty, payload),
            None => Err(FaultDetail::undefined("payload enum variant index out of bounds")),
        },
        _ => Ok(()),
    }
}

/// Validate pairwise references across `(tys, vals)` against `mem`, matching
/// `Trusted.MirSemantics.refsValidInMemList`. Every failure is undefined
/// behavior, as at the entry of a program (`initStateV2`), except that a limit
/// of the evaluator stays [`FaultKind::Unsupported`]. A step has its own fault
/// for the values ([`values_fault`]).
pub fn refs_valid_in_mem_list(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> Result<(), FaultDetail> {
    check_refs_list(mem, endian, false, tys, vals).map_err(ref_holders::undefined)
}

/// [`refs_valid_in_mem_list`] of the entry arguments, which checks the slices
/// of an iterator behind a reference as well (`iteratorSlicesOkV2`).
pub(crate) fn entry_refs_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> Result<(), FaultDetail> {
    check_refs_list(mem, endian, true, tys, vals).map_err(ref_holders::undefined)
}

fn check_refs_list(
    mem: &MemoryState,
    endian: TargetEndian,
    iterators: bool,
    tys: &[Ty],
    vals: &[Val],
) -> Result<(), FaultDetail> {
    if tys.len() != vals.len() {
        return Err(FaultDetail::undefined(
            "tuple or argument arity mismatch during reference validation",
        ));
    }
    for (ty, val) in tys.iter().zip(vals.iter()) {
        check_refs(mem, endian, iterators, ty, val)?;
    }
    Ok(())
}

/// Provenance-backed byte access span of a reference (`(isMut, allocId,
/// offset, byteSize)` in `Trusted.MirSemantics.refAccessSpans`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RefAccessSpan {
    pub is_mut: bool,
    pub alloc_id: u64,
    pub offset: u64,
    pub size: u128,
}

/// Extract provenance-backed access spans for every reference in `(ty, val)`.
pub fn ref_access_spans(ty: &Ty, val: &Val) -> Vec<RefAccessSpan> {
    let mut out = Vec::new();
    collect_ref_access_spans(&[], ty, val, &mut out);
    out
}

/// Extract provenance-backed access spans across `(tys, vals)`.
pub fn ref_access_spans_list(tys: &[Ty], vals: &[Val]) -> Vec<RefAccessSpan> {
    let mut out = Vec::new();
    for (ty, val) in tys.iter().zip(vals.iter()) {
        collect_ref_access_spans(&[], ty, val, &mut out);
    }
    out
}

/// The memory of each reference in `val` and of each heap buffer that it owns
/// without following another pointer
/// (`Trusted.MirSemantics.refAccessSpansWithVTables`).
fn collect_ref_access_spans(
    vtables: &[VtableDesc],
    ty: &Ty,
    val: &Val,
    out: &mut Vec<RefAccessSpan>,
) {
    match (ty, val) {
        (Ty::Ref { mutability, pointee }, val) => {
            let size_of = |t: &Ty| layout_of_ty(t, true).map(|l| u128::from(l.size));
            let (ptr, size) = match (pointee.as_ref(), val) {
                (Ty::Str, Val::SlicePtr { ptr, len }) => (ptr, Some(u128::from(*len))),
                (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
                    (ptr, size_of(elem).map(|size| u128::from(*len) * size))
                }
                (Ty::DynTrait { .. }, Val::DynPtr { ptr, vtable }) => {
                    let vt = usize::try_from(*vtable).ok().and_then(|i| vtables.get(i));
                    (ptr, vt.map(|vt| u128::from(vt.size)))
                }
                (Ty::FmtFormatter, Val::Ptr(ptr)) => (ptr, Some(1)),
                (pt, Val::Ptr(ptr)) => (ptr, size_of(pt)),
                _ => return,
            };
            if let (Some(alloc_id), Some(size)) = (ptr.alloc_id, size) {
                out.push(RefAccessSpan {
                    is_mut: *mutability == Mutability::Mut,
                    alloc_id,
                    offset: ptr.offset_bytes,
                    size,
                });
            }
        }
        (Ty::Vec { elem }, Val::Vec { ptr, cap, .. }) => {
            out.extend(buffer_span(true, elem, *ptr, *cap));
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => {
            out.extend(match (pointee.as_ref(), len) {
                (Ty::Slice { elem }, Some(len)) => buffer_span(true, elem, *ptr, *len),
                (pt, _) => buffer_span(true, pt, *ptr, 1),
            });
        }
        (Ty::RecAdt { id, defn }, v) => {
            collect_ref_access_spans(vtables, &unfold_rec(*id, defn), v, out);
        }
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => {
            for (t, v) in fields.iter().zip(vals.iter()) {
                collect_ref_access_spans(vtables, t, v, out);
            }
        }
        (Ty::Array { elem, .. }, Val::Array(vals)) if elem.has_ref_v2() => {
            for v in vals {
                collect_ref_access_spans(vtables, elem, v, out);
            }
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
            if let Some(vty) = aty.variants.get(*variant) {
                collect_ref_access_spans(vtables, vty, payload, out);
            }
        }
        (Ty::Option { elem }, Val::OptionVal(Some(inner))) => {
            collect_ref_access_spans(vtables, elem, inner, out);
        }
        (Ty::UnsafeCell { inner }, v) => collect_ref_access_spans(vtables, inner, v, out),
        _ => {}
    }
}

fn spans_disjoint(a: RefAccessSpan, b: RefAccessSpan) -> bool {
    if !(a.is_mut || b.is_mut) || a.size == 0 || b.size == 0 || a.alloc_id != b.alloc_id {
        return true;
    }
    let a_start = u128::from(a.offset);
    let b_start = u128::from(b.offset);
    a_start + a.size <= b_start || b_start + b.size <= a_start
}

/// Check pairwise disjointness across active mutable borrow spans, matching
/// `Trusted.MirSemantics.spansPairwiseDisjoint`.
pub fn spans_pairwise_disjoint(spans: &[RefAccessSpan]) -> bool {
    for (idx, &a) in spans.iter().enumerate() {
        for &b in &spans[idx + 1..] {
            if !spans_disjoint(a, b) {
                return false;
            }
        }
    }
    true
}

/// Collect the allocation ids of every reference or raw pointer inside
/// `(ty, val)`, matching `Trusted.MirSemantics.ptrOrRefAllocIds`.
fn collect_ptr_or_ref_alloc_ids(ty: &Ty, val: &Val, out: &mut Vec<u64>) {
    match (ty, val) {
        (
            Ty::Ref { .. } | Ty::RawPtr { .. },
            Val::Ptr(ptr) | Val::SlicePtr { ptr, .. } | Val::DynPtr { ptr, .. },
        ) => out.extend(ptr.alloc_id),
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals))
            if fields.len() == vals.len() =>
        {
            for (t, v) in fields.iter().zip(vals.iter()) {
                collect_ptr_or_ref_alloc_ids(t, v, out);
            }
        }
        (Ty::Array { elem, .. }, Val::Array(vals)) => {
            for v in vals {
                collect_ptr_or_ref_alloc_ids(elem, v, out);
            }
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
            if let Some(vty) = aty.variants.get(*variant) {
                collect_ptr_or_ref_alloc_ids(vty, payload, out);
            }
        }
        (Ty::Option { elem }, Val::OptionVal(Some(inner))) => {
            collect_ptr_or_ref_alloc_ids(elem, inner, out);
        }
        _ => {}
    }
}

/// Whether any reference or raw pointer inside `(ty, val)` points into a
/// callee-allocated read-only `.rodata` allocation (in `mem` with shared
/// mutability, absent from `cm`), matching
/// `Trusted.MirSemantics.hasEscapingRodataPtr`.
pub fn has_escaping_rodata_ptr(cm: &CallerMemory, mem: &MemoryState, ty: &Ty, val: &Val) -> bool {
    let mut ids = Vec::new();
    collect_ptr_or_ref_alloc_ids(ty, val, &mut ids);
    ids.into_iter().any(|aid| {
        !cm.allocations.iter().any(|a| a.alloc_id == aid)
            && mem.find(aid).is_some_and(|a| a.mutability == Mutability::Shared)
    })
}

/// Whether every reference in `(ty, val)` has the provenance of an allocation
/// of `cm`, matching `Trusted.MirSemantics.refsStayInCallerMem`.
pub fn refs_stay_in_caller_mem(cm: &CallerMemory, ty: &Ty, val: &Val) -> bool {
    match (ty, val) {
        (Ty::Ref { .. }, Val::SlicePtr { ptr, .. } | Val::Ptr(ptr) | Val::DynPtr { ptr, .. }) => {
            ptr.alloc_id.is_none_or(|aid| cm.allocations.iter().any(|a| a.alloc_id == aid))
        }
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => {
            fields.iter().zip(vals).all(|(t, v)| refs_stay_in_caller_mem(cm, t, v))
        }
        (Ty::Array { elem, .. }, Val::Array(vals)) => {
            vals.iter().all(|v| refs_stay_in_caller_mem(cm, elem, v))
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
            aty.variants.get(*variant).is_none_or(|vty| refs_stay_in_caller_mem(cm, vty, payload))
        }
        (Ty::Option { elem }, Val::OptionVal(Some(inner))) => {
            refs_stay_in_caller_mem(cm, elem, inner)
        }
        _ => true,
    }
}
