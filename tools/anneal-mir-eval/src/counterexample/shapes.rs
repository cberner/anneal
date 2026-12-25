// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Candidate inputs that point to other values or own them: references to any
//! sized value, slices, trait objects, `Vec`, `Box`, `String`, function
//! pointers, recursive types, and handles that a body cannot look into.

use alloc::{boxed::Box, collections::BTreeSet, string::String, vec, vec::Vec};

use super::{
    ArgCandidate, SplitMix64, boundary_candidates_for_ty, combine_candidates, probe_value_count,
    random_candidate_for_ty, sample_stratified_slice_len,
};
use crate::{
    eval::body_operands,
    ir::{ConstLit, FloatWidth, IntTy, IntWidth, Mutability, Operand, Program, Rvalue, Ty},
    memory::{
        Allocation, MAX_HOST_ALLOC_BYTES, TargetEndian, dangling_ptr, encode_val, layout_of_ty,
    },
    value::{AllocByte, PtrVal, ScalarVal, Val, is_supported_v2_local_ty, unfold_rec},
};

/// How often the prober nests a recursive type in itself.
pub(super) const MAX_REC_DEPTH: u32 = 3;

/// What candidate values depend on besides their type.
#[derive(Clone, Copy)]
pub(super) struct Shapes<'a> {
    pub(super) program: &'a Program,
    pub(super) enable_profile_v2: bool,
    pub(super) endian: TargetEndian,
    /// How often a recursive type may still be nested.
    pub(super) rec_depth: u32,
}

/// Store the values of `elems`, which have type `elem`, one after another in a
/// new allocation with room for `cap` of them, and point to it. The new
/// allocation comes after those of the values.
pub(super) fn store_elems(
    elem: &Ty,
    elems: &[ArgCandidate],
    cap: usize,
    mutability: Mutability,
    endian: TargetEndian,
) -> Option<(PtrVal, Vec<Allocation>)> {
    let lay = layout_of_ty(elem, true)?;
    let ArgCandidate { val: Val::Array(vals), mut allocs } = combine_candidates(elems, Val::Array)
    else {
        return None;
    };
    let mut bytes = Vec::new();
    for val in &vals {
        bytes.extend(encode_val(endian, elem, val, true).ok()?);
    }
    bytes.resize(usize::try_from(lay.size).ok()?.checked_mul(cap)?, AllocByte::Uninit);
    let alloc_id = allocs.len() as u64 + 1;
    allocs.push(Allocation { alloc_id, align_log2: lay.align_log2, mutability, bytes, live: true });
    let ptr = PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize };
    Some((ptr, allocs))
}

/// A heap buffer with room for `cap` elements that starts with `elems`. One of
/// no bytes is no allocation.
fn heap_buffer(
    elem: &Ty,
    elems: &[ArgCandidate],
    cap: usize,
    endian: TargetEndian,
) -> Option<(PtrVal, Vec<Allocation>)> {
    let lay = layout_of_ty(elem, true)?;
    if lay.size == 0 || cap == 0 {
        Some((dangling_ptr(lay.align_log2), Vec::new()))
    } else {
        store_elems(elem, elems, cap, Mutability::Mut, endian)
    }
}

/// Runs of `elem` values, the empty one first.
fn boundary_runs(elem: &Ty, shapes: Shapes<'_>) -> Option<Vec<Vec<ArgCandidate>>> {
    let pool = boundary_candidates_for_ty(elem, shapes)?;
    let lens: &[usize] = if pool.is_empty() { &[0] } else { &[0, 1, 4, 3] };
    let run = |len| (0..len).map(|i| pool[i % pool.len()].clone()).collect();
    Some(lens.iter().map(|&len| run(len)).collect())
}

fn random_run(elem: &Ty, shapes: Shapes<'_>, rng: &mut SplitMix64) -> Option<Vec<ArgCandidate>> {
    let pool = boundary_candidates_for_ty(elem, shapes)?;
    let len = if pool.is_empty() {
        0
    } else if let Ty::Int(ity) = elem {
        sample_stratified_slice_len(rng, ity.width.byte_size())
    } else {
        rng.choose_index((256 / probe_value_count(elem).max(1)).clamp(1, 8) as usize + 1)
    };
    (0..len).map(|_| random_candidate_for_ty(elem, &pool, rng, shapes)).collect()
}

fn slice_ref(
    elem: &Ty,
    run: &[ArgCandidate],
    mutability: Mutability,
    endian: TargetEndian,
) -> Option<ArgCandidate> {
    let len = run.len() as u64;
    let (ptr, allocs) = if run.is_empty() {
        (dangling_ptr(layout_of_ty(elem, true)?.align_log2), Vec::new())
    } else {
        store_elems(elem, run, run.len(), mutability, endian)?
    };
    Some(ArgCandidate { val: Val::SlicePtr { ptr, len }, allocs })
}

/// Pointers to slices of `elem`, which is not an integer type.
pub(super) fn boundary_slices(
    elem: &Ty,
    mutability: Mutability,
    shapes: Shapes<'_>,
) -> Option<Vec<ArgCandidate>> {
    boundary_runs(elem, shapes)?
        .iter()
        .map(|run| slice_ref(elem, run, mutability, shapes.endian))
        .collect()
}

pub(super) fn random_slice(
    elem: &Ty,
    mutability: Mutability,
    shapes: Shapes<'_>,
    rng: &mut SplitMix64,
) -> Option<ArgCandidate> {
    slice_ref(elem, &random_run(elem, shapes, rng)?, mutability, shapes.endian)
}

/// References to trait objects that hold values of the types for which the
/// program has a vtable. `None` if it has none.
pub(super) fn boundary_trait_objects(
    trait_id: u32,
    mutability: Mutability,
    shapes: Shapes<'_>,
) -> Option<Vec<ArgCandidate>> {
    let mut out = Vec::new();
    for (idx, vtable) in shapes.program.vtables.iter().enumerate() {
        if vtable.trait_id != trait_id {
            continue;
        }
        let ty = &vtable.concrete_ty;
        for cand in boundary_candidates_for_ty(ty, shapes)?.into_iter().take(4) {
            let (ptr, allocs) = store_elems(ty, &[cand], 1, mutability, shapes.endian)?;
            out.push(ArgCandidate { val: Val::DynPtr { ptr, vtable: idx as u64 }, allocs });
        }
    }
    (!out.is_empty()).then_some(out)
}

/// The one thing that the model knows of a formatter: its first byte may be
/// written.
pub(super) fn formatter_ref() -> ArgCandidate {
    ArgCandidate {
        val: Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize }),
        allocs: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Mut,
            bytes: vec![AllocByte::Uninit],
            live: true,
        }],
    }
}

/// A name of a boxed error or a panic location (`is_opaque_val`).
const fn opaque_name(name: u64) -> PtrVal {
    PtrVal { alloc_id: Some(0), offset_bytes: name, width: IntWidth::Isize }
}

/// Give each boxed error in `vals` a name of its own, because no two values own
/// the same error. No other wide pointer is into allocation 0.
pub(super) fn name_boxed_errors(vals: &mut [Val]) {
    fn walk(val: &mut Val, next: &mut u64) {
        match val {
            Val::DynPtr { ptr: ptr @ PtrVal { alloc_id: Some(0), .. }, .. } => {
                *ptr = opaque_name(*next);
                *next += 1;
            }
            Val::Tuple(vals) | Val::Array(vals) => vals.iter_mut().for_each(|v| walk(v, next)),
            Val::AdtVal { payload: val, .. } | Val::OptionVal(Some(val)) => walk(val, next),
            _ => {}
        }
    }
    let mut next = 1;
    vals.iter_mut().for_each(|val| walk(val, &mut next));
}

/// Up to eight characters of one to four bytes each.
pub(super) fn random_text(rng: &mut SplitMix64) -> String {
    const CHARS: [char; 5] = ['a', 'Z', '\u{e9}', '\u{20ac}', '\u{1f600}'];
    let count = rng.choose_index(9);
    (0..count).map(|_| CHARS[rng.choose_index(CHARS.len())]).collect()
}

/// A `String` with room for `spare` more bytes. Unlike a `&str`, it always
/// holds valid UTF-8.
fn string_candidate(text: &str, spare: usize, endian: TargetEndian) -> Option<ArgCandidate> {
    let bytes: Vec<_> = text.bytes().map(|byte| ArgCandidate::pure(Val::u8(byte))).collect();
    let vec = vec_candidate(&Ty::Int(IntTy::U8), &bytes, spare, endian)?;
    Some(combine_candidates(&[vec], Val::Tuple))
}

pub(super) fn boundary_strings(endian: TargetEndian) -> Option<Vec<ArgCandidate>> {
    [("", 0), ("a", 0), ("", 2), ("\u{e9}\u{1f600}", 3)]
        .into_iter()
        .map(|(text, spare)| string_candidate(text, spare, endian))
        .collect()
}

pub(super) fn random_string(rng: &mut SplitMix64, endian: TargetEndian) -> Option<ArgCandidate> {
    let text = random_text(rng);
    string_candidate(&text, rng.choose_index(4), endian)
}

/// The functions that the program turns into pointers of type `ty`.
fn reified_functions(program: &Program, ty: &Ty) -> BTreeSet<usize> {
    let mut callees = BTreeSet::new();
    for body in &program.bodies {
        for rv in body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|s| s.as_assign()) {
            if let Rvalue::ReifyFnPtr { callee, ty: ptr_ty, .. } = rv.2
                && ptr_ty.structural_eq(ty)
            {
                callees.insert(*callee);
            }
        }
        for operand in body_operands(body) {
            if let Operand::Constant { ty: ptr_ty, lit: ConstLit::FnPtr { callee } } = operand
                && ptr_ty.structural_eq(ty)
            {
                callees.insert(*callee);
            }
        }
    }
    callees
}

fn float_boundaries(width: FloatWidth) -> impl Iterator<Item = Val> {
    const F32: [f32; 5] = [0.0, 1.0, f32::from_bits(1), f32::MAX, f32::INFINITY];
    const F64: [f64; 5] = [0.0, 1.0, f64::from_bits(1), f64::MAX, f64::INFINITY];
    let bits = move |i: usize, negative: bool| match width {
        FloatWidth::F32 => u128::from(if negative { -F32[i] } else { F32[i] }.to_bits()),
        FloatWidth::F64 => u128::from(if negative { -F64[i] } else { F64[i] }.to_bits()),
    };
    let nan = match width {
        FloatWidth::F32 => u128::from(f32::NAN.to_bits()),
        FloatWidth::F64 => u128::from(f64::NAN.to_bits()),
    };
    (0..F32.len())
        .flat_map(move |i| [bits(i, false), bits(i, true)])
        .chain([nan])
        .map(move |bits| Val::Scalar(ScalarVal::new(width.bits_width(), false, bits)))
}

/// Boundary candidates of the types that only Profile v2 has and that are not
/// plain aggregates.
pub(super) fn boundary_candidates_v2(ty: &Ty, shapes: Shapes<'_>) -> Option<Vec<ArgCandidate>> {
    if !shapes.enable_profile_v2 || !is_supported_v2_local_ty(ty) {
        return None;
    }
    let pure = |vals: Vec<Val>| Some(vals.into_iter().map(ArgCandidate::pure).collect());
    match ty {
        Ty::NonZero(ity) => {
            let mut out = boundary_candidates_for_ty(&Ty::Int(*ity), shapes)?;
            out.retain(|cand| matches!(&cand.val, Val::Scalar(sv) if sv.bits != 0));
            Some(out)
        }
        Ty::Float { width } => pure(float_boundaries(*width).collect()),
        Ty::FnDef { .. } => pure(vec![Val::Unit]),
        Ty::OpaquePanicLocation => pure(vec![Val::Ptr(opaque_name(1)), Val::Ptr(opaque_name(2))]),
        Ty::OpaqueBoxedError => {
            pure([0, 1].map(|vtable| Val::DynPtr { ptr: opaque_name(1), vtable }).to_vec())
        }
        Ty::OpaqueHandle(layout) if layout.size as u64 <= MAX_HOST_ALLOC_BYTES => {
            let token = |byte| Val::Bytes(vec![AllocByte::Init { byte, prov: None }; layout.size]);
            pure([0, 1, 0xff].map(token).to_vec())
        }
        Ty::FnPtr { .. } => {
            let callees = reified_functions(shapes.program, ty);
            let to_ptr = |callee| {
                Val::Ptr(PtrVal {
                    alloc_id: Some(0),
                    offset_bytes: callee as u64 + 1,
                    width: IntWidth::Isize,
                })
            };
            (!callees.is_empty()).then(|| pure(callees.into_iter().map(to_ptr).collect()))?
        }
        Ty::DynMetadata { trait_id } => {
            let vtables = shapes.program.vtables.iter().enumerate();
            let of_trait = vtables.filter(|(_, vtable)| vtable.trait_id == *trait_id);
            pure(of_trait.map(|(idx, _)| Val::DynMeta(idx as u64)).collect())
        }
        Ty::Union(uty) => {
            let size = layout_of_ty(ty, true)?.size as usize;
            let mut out = Vec::new();
            for field in &uty.fields {
                for cand in boundary_candidates_for_ty(field, shapes)?.into_iter().take(4) {
                    let mut bytes = encode_val(shapes.endian, field, &cand.val, true).ok()?;
                    bytes.resize(size, AllocByte::Uninit);
                    out.push(ArgCandidate::pure(Val::Bytes(bytes)));
                }
            }
            Some(out)
        }
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => {
            boundary_candidates_for_ty(inner, shapes)
        }
        // A type nested too deeply has no candidates, like an uninhabited one.
        Ty::RecAdt { .. } if shapes.rec_depth == 0 => Some(Vec::new()),
        Ty::RecAdt { id, defn } => {
            let shapes = Shapes { rec_depth: shapes.rec_depth - 1, ..shapes };
            boundary_candidates_for_ty(&unfold_rec(*id, defn), shapes)
        }
        Ty::Vec { elem } => {
            let runs = boundary_runs(elem, shapes)?;
            let with_spare =
                [(Vec::new(), 2)].into_iter().chain(runs.last().cloned().map(|r| (r, 5)));
            runs.iter()
                .cloned()
                .map(|run| (run, 0))
                .chain(with_spare)
                .map(|(run, spare)| vec_candidate(elem, &run, spare, shapes.endian))
                .collect()
        }
        Ty::Box { pointee } => match pointee.as_ref() {
            Ty::Slice { elem } => boundary_runs(elem, shapes)?
                .iter()
                .map(|run| box_candidate(elem, run, Some(run.len()), shapes.endian))
                .collect(),
            sized => boundary_candidates_for_ty(sized, shapes)?
                .iter()
                .map(|cand| box_candidate(sized, core::slice::from_ref(cand), None, shapes.endian))
                .collect(),
        },
        _ => None,
    }
}

fn vec_candidate(
    elem: &Ty,
    run: &[ArgCandidate],
    spare: usize,
    endian: TargetEndian,
) -> Option<ArgCandidate> {
    let is_zst = layout_of_ty(elem, true)?.size == 0;
    let cap = if is_zst { 0 } else { run.len() + spare };
    let (ptr, allocs) = heap_buffer(elem, run, cap, endian)?;
    Some(ArgCandidate { val: Val::Vec { ptr, cap: cap as u64, len: run.len() as u64 }, allocs })
}

fn box_candidate(
    elem: &Ty,
    run: &[ArgCandidate],
    len: Option<usize>,
    endian: TargetEndian,
) -> Option<ArgCandidate> {
    let (ptr, allocs) = heap_buffer(elem, run, run.len(), endian)?;
    Some(ArgCandidate { val: Val::BoxPtr { ptr, len: len.map(|len| len as u64) }, allocs })
}

/// A random candidate of one of the types of [`boundary_candidates_v2`], or
/// `None` to choose a boundary one.
pub(super) fn random_candidate_v2(
    ty: &Ty,
    shapes: Shapes<'_>,
    rng: &mut SplitMix64,
) -> Option<ArgCandidate> {
    match ty {
        Ty::NonZero(ity) => {
            let bits = rng.next_u128() | 1;
            Some(ArgCandidate::pure(Val::Scalar(ScalarVal::new(ity.width, ity.signed, bits))))
        }
        Ty::Float { width } => Some(ArgCandidate::pure(Val::Scalar(ScalarVal::new(
            width.bits_width(),
            false,
            rng.next_u128(),
        )))),
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => {
            let pool = boundary_candidates_for_ty(inner, shapes)?;
            random_candidate_for_ty(inner, &pool, rng, shapes)
        }
        Ty::RecAdt { id, defn } => {
            let shapes = Shapes { rec_depth: shapes.rec_depth.checked_sub(1)?, ..shapes };
            let whole = unfold_rec(*id, defn);
            let pool = boundary_candidates_for_ty(&whole, shapes)?;
            random_candidate_for_ty(&whole, &pool, rng, shapes)
        }
        Ty::Vec { elem } => {
            let run = random_run(elem, shapes, rng)?;
            vec_candidate(elem, &run, rng.choose_index(4), shapes.endian)
        }
        Ty::Box { pointee } => match pointee.as_ref() {
            Ty::Slice { elem } => {
                let run = random_run(elem, shapes, rng)?;
                box_candidate(elem, &run, Some(run.len()), shapes.endian)
            }
            sized => {
                let pool = boundary_candidates_for_ty(sized, shapes)?;
                let cand = random_candidate_for_ty(sized, &pool, rng, shapes)?;
                box_candidate(sized, &[cand], None, shapes.endian)
            }
        },
        Ty::AdtEnum(aty) => {
            let variant = rng.choose_index(aty.variants.len());
            let payload_ty = aty.variants.get(variant)?;
            let pool = boundary_candidates_for_ty(payload_ty, shapes)?;
            let cand = random_candidate_for_ty(payload_ty, &pool, rng, shapes)?;
            Some(ArgCandidate {
                val: Val::AdtVal { variant, payload: Box::new(cand.val) },
                allocs: cand.allocs,
            })
        }
        _ => None,
    }
}
