// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Walk the enums of the capture schema. Every type and core operation that
//! capture can emit must have a witness here that the evaluator runs to the
//! expected result, or be listed with the reason why Profile v2 cannot run it.
//! The witnesses run on targets of every pointer width and byte order.
//!
//! To support a new construct, add it to `src/ir.rs` or a module of it, add its
//! rule to the module of its neighbors in `src/eval/`, and add a witness next
//! to theirs. An operation in a nested enum has a name such as `Outer::Inner`.

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
};

use anneal_mir_eval::{
    LayoutData, ProbeConfig, TargetLayout, decode_val, encode_val, layout_of_ty, probe_body,
};

use super::{
    library_ops, neon,
    targets::{
        NEON_TARGETS, PTR64_TARGETS, TARGETS, Target, X86_TARGETS, machine, on_each_target,
        on_targets, word_struct, words,
    },
    vec_ops, x86_ops, *,
};

/// The Rust files in `dir`, one after the other.
fn sources(dir: &Path) -> String {
    let files = fs::read_dir(dir).unwrap_or_else(|err| panic!("{}: {err}", dir.display()));
    let mut paths: Vec<_> = files.map(|file| file.unwrap().path()).collect();
    paths.sort();
    let paths = paths.iter().filter(|path| path.extension().is_some_and(|ext| ext == "rs"));
    paths.map(|path| fs::read_to_string(path).unwrap()).collect()
}

/// Set to `1` to test a copy of this crate outside of the repository, where
/// there is no schema to walk, as `ci/check_mir_differential.py` does.
const NO_SCHEMA: &str = "ANNEAL_MIR_EVAL_NO_SCHEMA";

/// The sources that define what a capture can contain, from the directory
/// `trusted` of the repository. If there is no such directory, the walk would
/// check nothing, so this fails unless `may_be_absent`.
fn schema_in(trusted: &Path, may_be_absent: bool) -> Option<String> {
    if trusted.exists() {
        return Some(sources(&trusted.join("rustc-capture/src/ir")));
    }
    let dir = trusted.display();
    assert!(may_be_absent, "no capture schema: {dir} is missing, and {NO_SCHEMA} is not 1");
    None
}

fn schema() -> Option<String> {
    let trusted = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../trusted");
    schema_in(&trusted, env::var_os(NO_SCHEMA).is_some_and(|value| value == "1"))
}

#[test]
fn a_missing_schema_must_be_expected() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    assert_eq!(schema_in(&src.join("missing"), true), None);
    let missing = std::panic::catch_unwind(|| schema_in(&src.join("missing"), false));
    let message = *missing.unwrap_err().downcast::<String>().unwrap();
    assert!(message.starts_with("no capture schema: "), "{message}");
    // A `trusted` without the schema is an error even if none is expected.
    assert!(std::panic::catch_unwind(|| schema_in(&src, true)).is_err());
}

/// The variants of the enum `name` in `rustfmt`-formatted source, each with the
/// types of its fields.
fn variants<'a>(source: &'a str, name: &str) -> Vec<(&'a str, Vec<&'a str>)> {
    let head = format!("\npub enum {name} {{\n");
    let at = source.find(&head).unwrap_or_else(|| {
        panic!("no `enum {name}` in the schema: if it is a parameter, add it to `PARAMETERS`")
    });
    let mut variants = Vec::new();
    for line in source[at + head.len()..].lines().take_while(|line| !line.starts_with('}')) {
        let code = line.trim_start();
        if code.starts_with("//") || code.starts_with("#[") {
            continue;
        }
        let words = code.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
        let mut names = words.filter(|word| word.starts_with(|c: char| c.is_ascii_uppercase()));
        if line.strip_prefix("    ") == Some(code) && code.starts_with(char::is_uppercase) {
            variants.push((names.next().unwrap(), Vec::new()));
        }
        if let Some((_, types)) = variants.last_mut() {
            types.extend(names);
        }
    }
    variants
}

/// The types of the parameters of core operations. A field of any other type
/// must be an enum that has operations of its own.
const PARAMETERS: &[&str] = &[
    "Ty",
    "IntTy",
    "IntWidth",
    "Mutability",
    "Ordering",
    "BinOp",
    "Vec",
    "X86Feature",
    "X86Vector",
];

/// The enum of operations in the fields of an operation, if there is one.
fn nested<'a>(types: &[&'a str]) -> Option<&'a str> {
    types.iter().copied().find(|ty| !PARAMETERS.contains(ty))
}

/// The enum `name` and the enums of operations nested in it.
fn operation_enums(source: &str, name: &str) -> Vec<String> {
    let mut enums = vec![name.to_owned()];
    for (_, types) in variants(source, name) {
        enums.extend(nested(&types).into_iter().flat_map(|name| operation_enums(source, name)));
    }
    enums
}

/// The operations in the enum `name`. An operation in a nested enum has a name
/// such as `Outer::Inner`.
fn operations(source: &str, name: &str) -> Vec<String> {
    let mut names = Vec::new();
    for (variant, types) in variants(source, name) {
        match nested(&types) {
            None => names.push(variant.to_owned()),
            Some(inner) => names.extend(
                operations(source, inner).iter().map(|operation| format!("{variant}::{operation}")),
            ),
        }
    }
    names
}

#[test]
fn the_walk_descends_into_nested_enums() {
    let source = "
/// Not an operation: `Struct`.
pub enum Op {
    /// See [`Inner`].
    Plain,
    Typed(IntTy),
    Outer {
        /// The operation.
        op: Inner,
    },
    #[serde(rename = \"last\")]
    Last { elem: Ty },
}

pub enum Inner {
    First { mutability: Mutability },
    Deep { op: Innermost },
}

pub enum Innermost {
    Only,
}
";
    assert_eq!(operation_enums(source, "Op"), ["Op", "Inner", "Innermost"]);
    assert_eq!(
        operations(source, "Op"),
        ["Plain", "Typed", "Outer::First", "Outer::Deep::Only", "Last"]
    );
    assert_eq!(
        op_json("Outer::Deep::Only", json!({ "elem": 1 })),
        json!({
            "kind": "outer",
            "op": { "kind": "deep", "op": { "kind": "only", "elem": 1 } },
        })
    );
}

/// The words of `list` that start with `prefix`, without it.
fn names(list: &str, prefix: &str) -> BTreeSet<String> {
    let word = |c: char| c.is_ascii_alphanumeric();
    let names = list.split(prefix).skip(1).map(|rest| rest.split(|c| !word(c)).next().unwrap());
    names.map(|name| name[..1].to_uppercase() + &name[1..]).collect()
}

/// Lean, capture, and the evaluator each list the operations that may take the
/// private state of an iterator.
#[test]
fn the_lists_of_iterator_operations_agree() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let trusted = root.join("../../trusted");
    if schema().is_none() {
        return;
    }
    let list = |path: PathBuf, start: &str, end: &str| {
        let source = fs::read_to_string(path).unwrap();
        let (_, list) = source.split_once(start).unwrap_or_else(|| panic!("no `{start}`"));
        list.split_once(end).unwrap().0.to_owned()
    };
    let lean = trusted.join("lean/Trusted/MirSemantics/State.lean");
    let lean = names(&list(lean, "coreCallTakesIteratorV2 : CoreCallOp → Bool", "=> true"), " .");
    let start = "fn takes_iterator(op: &CoreCallOp) -> bool {";
    let capture = list(trusted.join("rustc-capture/src/ir/iterators.rs"), start, "\n}");
    assert_eq!(names(&capture, "CoreCallOp::"), lean);
    let here = list(root.join("src/eval/iterators_v2.rs"), start, "\n}");
    assert_eq!(lean.len(), 21, "{lean:?}");
    assert_eq!(names(&here, "CoreCallOp::"), lean);
}

/// A field of an unknown type could hide an enum of operations.
#[test]
#[should_panic(expected = "if it is a parameter, add it to `PARAMETERS`")]
fn the_walk_refuses_an_unknown_type() {
    operations("\npub enum Op {\n    Outer(Unknown),\n}\n", "Op");
}

/// The JSON name of a variant.
fn wire_name(variant: &str) -> String {
    let mut out = String::new();
    for c in variant.chars() {
        if c.is_ascii_uppercase() && !out.is_empty() {
            out.push('_');
        }
        out.push(c.to_ascii_lowercase());
    }
    out
}

/// The JSON of the operation `name` with the given fields.
fn op_json(name: &str, mut fields: Value) -> Value {
    let mut path = name.rsplit("::");
    fields["kind"] = json!(wire_name(path.next().unwrap()));
    path.fold(fields, |op, outer| json!({ "kind": wire_name(outer), "op": op }))
}

/// A capture that the evaluator cannot even load is worse than one that it
/// cannot run.
#[test]
fn the_evaluator_has_every_construct_of_the_capture_schema() {
    let Some(schema) = &schema() else { return };
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let evaluator = fs::read_to_string(src.join("ir.rs")).unwrap() + &sources(&src.join("ir"));
    let mut enums = operation_enums(schema, "CoreCallOp");
    enums.extend(
        [
            "Ty",
            "ConstLit",
            "SimdElemTy",
            "FloatWidth",
            "EnumTagRepr",
            "Rvalue",
            "CastKind",
            "BinOp",
            "UnOp",
            "Statement",
            "Terminator",
            "CallVia",
            "AssertKind",
            "UnwindAction",
        ]
        .map(str::to_owned),
    );
    for name in &enums {
        let known = variants(&evaluator, name);
        for (variant, _) in variants(schema, name) {
            assert!(
                known.iter().any(|(known, _)| *known == variant),
                "capture emits `{name}::{variant}`, which `src/ir.rs` and its modules do not have"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

const fn vector(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(IntTy { width, signed: false }), lanes, align_log2 }
}

pub(super) fn vec_of(elem: Ty) -> Ty {
    Ty::Vec { elem: Box::new(elem) }
}

pub(super) fn boxed(pointee: Ty) -> Ty {
    Ty::Box { pointee: Box::new(pointee) }
}

fn unsafe_cell() -> Ty {
    Ty::UnsafeCell { inner: Box::new(U8) }
}

fn atomic() -> Ty {
    Ty::Atomic { inner: Box::new(U8) }
}

fn non_zero() -> Ty {
    Ty::NonZero(IntTy { width: IntWidth::I8, signed: false })
}

fn bytes() -> Ty {
    reference(SHARED, slice(U8))
}

fn bytes_mut() -> Ty {
    reference(MUT, slice(U8))
}

fn manually_drop() -> Ty {
    strukt(100, 1, 0, &[(0, U8)])
}

/// `MaybeUninit<u8>`.
pub(super) fn maybe_uninit() -> Ty {
    let layout = json!({ "id": 101, "size": 1, "align_log2": 0, "field_offsets": [0, 0] });
    ty(json!({ "kind": "union", "layout": layout, "fields": [Ty::Unit, manually_drop()] }))
}

/// `Option<u8>`, in the form that capture gives to an `Option` of a type for
/// which the model has no `Option` layout.
fn option_enum(id: u32, payload: Ty) -> Ty {
    tagged(id, 2, 0, &[strukt(id + 1, 2, 0, &[]), strukt(id + 2, 2, 0, &[(1, payload)])])
}

pub(super) fn result(id: u32, ok: Ty, err: Ty) -> Ty {
    tagged(id, 2, 0, &[strukt(id + 1, 2, 0, &[(1, ok)]), strukt(id + 2, 2, 0, &[(1, err)])])
}

/// An enum of which only variant `only` is inhabited, so it needs no tag.
fn single(id: u32, size: u64, only: usize, variants: &[Ty]) -> Ty {
    let mut wire = serde_json::to_value(tagged(id, size, 0, variants)).unwrap();
    wire["layout"]["encoding"] = json!({ "kind": "single" });
    for end in ["tag_valid_start", "tag_valid_end"] {
        wire["layout"][end] = json!(only.to_string());
    }
    ty(wire)
}

/// `Result<!, u8>`, the residual of `?` on a `Result<_, u8>`.
fn result_residual() -> Ty {
    let variants = [strukt(111, 1, 0, &[(0, Ty::Never)]), strukt(112, 1, 0, &[(0, U8)])];
    single(110, 1, 1, &variants)
}

/// `Option<!>`, the residual of `?` on an `Option`.
fn option_residual() -> Ty {
    single(113, 0, 0, &[strukt(114, 0, 0, &[]), strukt(115, 0, 0, &[(0, Ty::Never)])])
}

fn control_flow(id: u32, residual: Ty) -> Ty {
    result(id, U8, residual)
}

/// `Result<&[u8; 2], TryFromSliceError>`, whose error is the null pointer.
fn chunk_result() -> Ty {
    let error = strukt(123, 0, 0, &[(0, Ty::Unit)]);
    let chunk = reference(SHARED, array(U8, 2));
    let variants = [word_struct(121, 1, &[(0, chunk)]), word_struct(122, 1, &[(0, error)])];
    let target = TargetLayout::current();
    let shape = tagged(120, words(1), target.pointer_align_log2, &variants);
    let mut wire = serde_json::to_value(shape).unwrap();
    wire["layout"]["tag"] = json!({ "width": "isize", "signed": false });
    wire["layout"]["tag_valid_end"] = json!(target.usize_max().to_string());
    wire["layout"]["encoding"] =
        json!({ "kind": "niche", "untagged": 0, "first": 1, "last": 1, "start": "0" });
    ty(wire)
}

/// The unsigned integer with the size of a pointer, by its width in bits.
fn word() -> Value {
    json!({ "width": format!("i{}", TargetLayout::current().pointer_bits), "signed": false })
}

/// `Cow<[u8]>`. The capacity of a `Vec<u8>` is at most `isize::MAX`, and
/// `Borrowed` is the capacity `usize::MAX`.
pub(super) fn byte_cow() -> Ty {
    let target = TargetLayout::current();
    let variants = [word_struct(201, 3, &[(1, bytes())]), word_struct(202, 3, &[(0, vec_of(U8))])];
    let shape = tagged(200, words(3), target.pointer_align_log2, &variants);
    let max = target.usize_max();
    let mut wire = serde_json::to_value(shape).unwrap();
    wire["layout"]["tag"] = word();
    wire["layout"]["tag_valid_start"] = json!(max.to_string());
    wire["layout"]["tag_valid_end"] = json!((max / 2).to_string());
    wire["layout"]["encoding"] =
        json!({ "kind": "niche", "untagged": 1, "first": 0, "last": 0, "start": max.to_string() });
    ty(wire)
}

/// `core::ops::Bound<limit>` for a `limit` of `size` words.
pub(super) fn bound(id: u32, size: u64, limit: Ty) -> Ty {
    let limits = [1, 2].map(|variant| word_struct(id + variant, size + 1, &[(1, limit.clone())]));
    let [included, excluded] = limits;
    let variants = [included, excluded, word_struct(id + 3, size + 1, &[])];
    let align_log2 = TargetLayout::current().pointer_align_log2;
    let mut wire =
        serde_json::to_value(tagged(id, words(size + 1), align_log2, &variants)).unwrap();
    wire["layout"]["tag"] = word();
    ty(wire)
}

/// Displace the payload of the inactive Included variant without
/// changing the result type or the other two variants.
pub(super) fn invalid_included(mut ty: Ty) -> Ty {
    let Ty::AdtEnum(e) = &mut ty else { unreachable!() };
    let Ty::Struct(included) = &mut e.variants[0] else { unreachable!() };
    included.layout.field_offsets[0] = e.layout.size;
    ty
}

/// Constrain the valid tags without changing either payload layout.
pub(super) fn tag_interval(mut ty: Ty, start: u128, end: u128) -> Ty {
    let Ty::AdtEnum(e) = &mut ty else { unreachable!() };
    e.layout.tag_valid_start = start;
    e.layout.tag_valid_end = end;
    ty
}

/// `String`, to which capture gives the id that says so.
pub(super) fn string() -> Ty {
    let Ty::Struct(mut text) = word_struct(203, 3, &[(0, vec_of(U8))]) else { unreachable!() };
    text.lean_id = Some(2 << 32);
    Ty::Struct(text)
}

/// A struct that only the contract of a stub looks into.
pub(super) fn opaque_handle() -> Ty {
    ty(json!({
        "kind": "opaque_handle", "id": 204, "size": 4, "align_log2": 1, "field_offsets": [],
    }))
}

/// `struct List { head: u8, tail: Option<Box<List>> }`.
pub(super) fn list() -> Ty {
    let tail = option(boxed(Ty::RecSelf { id: 130 }));
    let node = word_struct(130, 2, &[(0, tail), (1, U8)]);
    Ty::RecAdt { id: 130, defn: Box::new(node) }
}

pub(super) fn variant(variant: usize, fields: &[Val]) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields.to_vec())) }
}

impl Target {
    /// An allocation that holds `val`.
    pub(super) fn holding(self, alloc_id: u64, ty: &Ty, val: &Val) -> Allocation {
        let bytes = encode_val(self.endian, ty, val, true).unwrap();
        Allocation { alloc_id, align_log2: 3, mutability: MUT, bytes, live: true }
    }

    /// Memory of the witnesses: two runs of bytes, a `Vec<u8>` of three
    /// elements with its buffer, and a `Box<u8>` with its buffer.
    pub(super) fn memory(self) -> Vec<Allocation> {
        let buffer = |alloc_id, bytes: &[u8], cap: usize| {
            let mut buffer = Allocation { align_log2: 0, ..alloc(alloc_id, MUT, bytes) };
            buffer.bytes.resize(cap, AllocByte::Uninit);
            buffer
        };
        vec![
            alloc(1, MUT, &[1, 2, 3, 4, 5, 6, 7, 8]),
            alloc(2, MUT, &[11, 12, 13, 14, 15, 16, 17, 18]),
            self.holding(3, &vec_of(U8), &VEC),
            buffer(4, &[21, 22, 23], 4),
            self.holding(5, &boxed(U8), &BOX),
            buffer(6, &[31], 1),
        ]
    }

    /// The base allocations, a Cow, a bound, and a shared slice slot.
    fn op_memory(self) -> Vec<Allocation> {
        let mut mem = self.memory();
        mem.push(self.holding(7, &byte_cow(), &variant(0, &[slice_at(1, 0, 3)])));
        mem.push(self.holding(8, &bound(210, 1, USIZE), &variant(0, &[Val::usize_val(5)])));
        mem.push(self.holding(9, &bytes(), &slice_at(1, 2, 4)));
        mem
    }
}
pub(super) const VEC: Val = Val::Vec { ptr: owned(4), cap: 4, len: 3 };
pub(super) const BOX: Val = Val::BoxPtr { ptr: owned(6), len: None };
/// Id of the first allocation that a core operation makes.
const NEW: u64 = 10;

const fn owned(alloc_id: u64) -> PtrVal {
    PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize }
}

/// A program with a vtable for `u8`, whose only method is the second body.
fn with_vtable(mut program: Value) -> Value {
    program["vtables"] = json!([{
        "trait_id": 9, "concrete_ty": U8, "size": 1, "align_log2": 0,
        "methods": [{ "slot_idx": 3, "callee": 1, "requires_mut": false }],
    }]);
    program
}

/// A local of each type, with one of its values and its layout, if the model
/// gives it one.
fn local_witness(name: &str) -> Option<(Ty, Val, Option<LayoutData>)> {
    let fn_ptr = PtrVal { alloc_id: Some(0), offset_bytes: 1, width: IntWidth::Isize };
    let dyn_ptr = Val::DynPtr { ptr: at(1, 0), vtable: 0 };
    let float = serde_json::from_value(json!({ "kind": "float", "width": "f32" })).unwrap();
    let fieldless = json!({
        "kind": "enum", "id": 140, "discr_width": "isize", "discr_signed": true,
        "tag_repr": { "kind": "scalar", "width": "i8", "signed": false },
        "discriminants": ["0", "7"],
    });
    let Ty::Enum(fieldless) = ty(fieldless) else { unreachable!() };
    let target = TargetLayout::current();
    let plain = |size, align_log2| Some(LayoutData { size, align_log2 });
    let byte = plain(1, 0);
    let (thin, wide) = (Some(target.words(1)), Some(target.words(2)));
    let initialized = |byte| AllocByte::Init { byte, prov: None };
    Some(match name {
        "Bool" => (Ty::Bool, Val::Bool(true), byte),
        "Char" => (Ty::Char, Val::Char('q'), plain(4, target.i32_align_log2)),
        "Ordering" => (Ty::Ordering, Val::Ordering(anneal_mir_eval::OrderingVal::Greater), byte),
        "Unit" => (Ty::Unit, Val::Unit, plain(0, 0)),
        "Int" => (U8, Val::u8(7), byte),
        "Enum" => (Ty::Enum(fieldless.clone()), Val::EnumVal { ty: fieldless, variant: 1 }, byte),
        "Struct" => (strukt(141, 2, 0, &[(1, U8)]), Val::Tuple(vec![Val::u8(7)]), plain(2, 0)),
        "Union" => (maybe_uninit(), Val::Bytes(vec![AllocByte::Uninit]), byte),
        "OverflowPair" => (tuple(&[U8, Ty::Bool]), pair(Val::u8(7), Val::Bool(true)), plain(2, 0)),
        "Tuple" => (tuple(&[U8, U64]), pair(Val::u8(7), Val::u64(8)), None),
        "Ref" => (reference(MUT, U8), ptr(1, 2), thin),
        "RawPtr" => (raw(SHARED, U8), ptr(1, 2), thin),
        "Slice" => (bytes(), slice_at(1, 0, 3), wide),
        "Str" => (reference(SHARED, Ty::Str), slice_at(1, 0, 3), wide),
        "Array" => (array(U8, 2), u8s(&[1, 2]), plain(2, 0)),
        "Vec" => (vec_of(U8), VEC, Some(target.words(3))),
        "Box" => (boxed(U8), BOX, thin),
        "RangeTo" => (Ty::RangeTo { elem: Box::new(USIZE) }, Val::range_to(4), thin),
        "RangeFrom" => (Ty::RangeFrom { elem: Box::new(USIZE) }, Val::range_from(4), thin),
        "Range" => (range(USIZE), Val::range(1, 4), wide),
        "Option" => (option(U8), some(Val::u8(7)), plain(2, 0)),
        "RecAdt" | "RecSelf" => (list(), pair(none(), Val::u8(7)), wide),
        "NonZero" => (non_zero(), Val::u8(7), byte),
        "Float" => (float, Val::u32(1.5f32.to_bits()), plain(4, target.i32_align_log2)),
        "Simd" => {
            (vector(IntWidth::I32, 2, 3), Val::Array(vec![Val::u32(1), Val::u32(2)]), plain(8, 3))
        }
        "FmtFormatter" => (reference(MUT, Ty::FmtFormatter), ptr(1, 0), thin),
        "OpaqueBoxedError" => {
            (Ty::OpaqueBoxedError, Val::DynPtr { ptr: at(0, 1), vtable: 5 }, wide)
        }
        "OpaquePanicLocation" => (Ty::OpaquePanicLocation, ptr(0, 1), thin),
        "OpaqueHandle" => {
            (opaque_handle(), Val::Bytes([1, 2, 3, 4].map(initialized).to_vec()), plain(4, 1))
        }
        "FnDef" => (Ty::FnDef { id: 1 }, Val::Unit, plain(0, 0)),
        "FnPtr" => (Ty::FnPtr { id: 1 }, Val::Ptr(fn_ptr), thin),
        "AdtEnum" => (result(142, U8, Ty::Bool), variant(1, &[Val::Bool(true)]), plain(2, 0)),
        "DynTrait" => (reference(SHARED, Ty::DynTrait { trait_id: 9 }), dyn_ptr, wide),
        "DynMetadata" => (Ty::DynMetadata { trait_id: 9 }, Val::DynMeta(0), thin),
        "UnsafeCell" => (unsafe_cell(), Val::u8(7), byte),
        "Atomic" => (atomic(), Val::u8(7), byte),
        _ => return None,
    })
}

/// Store a value of each type in memory and load it again.
fn round_trip_local_types(on: Target, schema: &str) {
    for (name, _) in variants(schema, "Ty") {
        let Some((ty, val, layout)) = local_witness(name) else { continue };
        assert_eq!(layout_of_ty(&ty, true), layout, "`Ty::{name}`");
        if matches!(ty, Ty::OpaqueBoxedError | Ty::OpaquePanicLocation) {
            // The model gives them a size, but no bytes.
            assert!(encode_val(on.endian, &ty, &val, true).is_err(), "`Ty::{name}`");
        } else if let Some(layout) = layout {
            let bytes = encode_val(on.endian, &ty, &val, true).unwrap();
            assert_eq!(bytes.len() as u64, layout.size, "`Ty::{name}`");
            let loaded = decode_val(on.endian, &ty, &bytes, true).unwrap();
            assert_eq!(loaded, Some(val), "`Ty::{name}`");
        }
    }
}

/// Move a value of each type between locals.
fn run_local_types(on: Target, schema: &str) {
    let ret = json!({ "kind": "ret" });
    let method = body(1, &[U8, reference(SHARED, U8)], &[block(&[], ret.clone())]);
    for (name, _) in variants(schema, "Ty") {
        // `!` has no value, so a body can only declare a local of it.
        let (ty, val, _) = match name {
            "Never" => (Ty::Unit, Val::Unit, None),
            _ => local_witness(name).unwrap_or_else(|| {
                panic!(
                    "capture emits `Ty::{name}`, for which there is no witness: teach \
                     `is_supported_v2_local_ty` and the memory codec about it, then add a local \
                     of the type to `local_witness`"
                )
            }),
        };
        let spare = if name == "Never" { Ty::Never } else { ty.clone() };
        // Through a second local, so the value is moved, stored, and returned.
        let locals = [ty.clone(), ty.clone(), spare];
        let moves: &[Value] = match name {
            "Never" => &[assign(0, usage(mv(1)))],
            _ => &[assign(2, usage(mv(1))), assign(0, usage(mv(2)))],
        };
        let retag = matches!(
            ty,
            Ty::Ref { .. }
                | Ty::Box { .. }
                | Ty::RecAdt { .. }
                | Ty::OpaqueBoxedError
                | Ty::OpaqueHandle(_)
        );
        let moves: Vec<Value> = moves
            .iter()
            .cloned()
            .map(|mut stmt| {
                if retag {
                    stmt["value"]["kind"] = json!("use_retag");
                }
                stmt
            })
            .collect();
        let entry = body(1, &locals, &[block(&moves, ret.clone())]);
        let program = with_vtable(program(&[entry, method.clone()]));
        let (got, _) = on.run(program, std::slice::from_ref(&val), &on.memory());
        assert_eq!(got, Returned(val), "a local of `Ty::{name}`");
    }
}

#[test]
fn every_local_type_of_the_capture_schema_runs() {
    let Some(schema) = schema() else { return };
    on_each_target(|on| {
        run_local_types(on, &schema);
        round_trip_local_types(on, &schema);
    });
}

/// The prober makes arguments of each type, and an empty body accepts all of
/// them.
#[test]
fn every_local_type_of_the_capture_schema_has_valid_inputs() {
    let Some(schema) = schema() else { return };
    let empty = |ty: Ty| body(1, &[Ty::Unit, ty], &[block(&[], json!({ "kind": "ret" }))]);
    // The prober tries only functions of which the program takes the address.
    let pointer = json!({ "kind": "fn_ptr", "callee": 1 });
    let pointer = json!({ "kind": "constant", "ty": Ty::FnPtr { id: 1 }, "lit": pointer });
    let taker = [block(&[assign(0, usage(pointer))], json!({ "kind": "ret" }))];
    on_each_target(|on| {
        for (name, _) in variants(&schema, "Ty") {
            let Some((ty, ..)) = local_witness(name) else { continue };
            let bodies =
                [empty(ty), empty(reference(SHARED, U8)), body(0, &[Ty::FnPtr { id: 1 }], &taker)];
            let program = on.load(with_vtable(program(&bodies)));
            let config = EvalConfig::for_program(&program, None).unwrap();
            let probe = ProbeConfig { max_cases: 64, fuel: 100, seed: 1 };
            let report = probe_body(&program, 0, &probe, &config);
            assert!(!report.unsupported_param_shape && report.cases_run > 0, "`Ty::{name}`");
            assert_eq!(report.returned_count, report.cases_run, "`Ty::{name}`: {report:?}");
        }
    });
}

// ---------------------------------------------------------------------------
// Core operations
// ---------------------------------------------------------------------------

/// Why no body of sequential Profile v2 can run a core operation.
fn not_in_profile_v2(name: &str) -> Option<&'static str> {
    Some(match name {
        "CellNew" | "CellAsPtr" | "CellGet" | "CellSet" | "CellReplace" | "CellGetMut"
        | "CellIntoInner" => "`Cell` operations belong to Profile v3",
        "AtomicLoad"
        | "AtomicStore"
        | "AtomicSwap"
        | "AtomicCompareExchange"
        | "AtomicCompareExchangeWeak"
        | "AtomicFetchAdd"
        | "AtomicFetchSub"
        | "AtomicFetchAnd"
        | "AtomicFetchOr"
        | "AtomicFetchXor"
        | "AtomicFetchMax"
        | "AtomicFetchMin"
        | "AtomicFence"
        | "AtomicCompilerFence" => "ordered atomic accesses belong to the concurrent model",
        "MaybeUninitAsPtr"
        | "MaybeUninitAsMutPtr"
        | "UnsafeCellGet"
        | "AtomicAsPtr"
        | "SliceFromRawParts"
        | "SliceFromRawPartsMut"
        | "VecAsPtr" => "references and raw pointers mix only in Profile v3",
        "NeonDetect" => "a NEON detector call has no modeled answer",
        "ArcAsBytes" | "ArcCloneBytes" => "only Tree Borrows captures contain this call",
        _ => return None,
    })
}

/// Run one core call of the operation `name` with the given fields in
/// [`Target::op_memory`]. If `after` is given, the bytes of that allocation
/// must be the given ones afterwards.
fn run_op(
    on: Target,
    name: &str,
    op: Value,
    args: &[(Ty, Val)],
    ret: &Ty,
    after: Option<(u64, &[u8])>,
) -> Got {
    let op = op_json(name, op);
    let mut locals = vec![ret.clone()];
    locals.extend(args.iter().map(|(ty, _)| ty.clone()));
    let operands: Vec<Value> = (1..=args.len()).map(mv).collect();
    let mut call = core_call(op, &operands, 0, 1);
    if *ret == Ty::Never {
        call["target"] = Value::Null;
    }
    let blocks = [block(&[], call), block(&[], json!({ "kind": "ret" }))];
    let vals: Vec<Val> = args.iter().map(|(_, val)| val.clone()).collect();
    let program = with_vtable(program(&[
        body(args.len(), &locals, &blocks),
        body(1, &[U8, reference(SHARED, U8)], &blocks[1..]),
    ]));
    let mut memory = on.op_memory();
    match name {
        "OptionBorrow" => {
            let ty = tagged(
                234,
                24,
                3,
                &[word_struct(235, 3, &[]), word_struct(236, 3, &[(1, range(USIZE))])],
            );
            memory.push(on.holding(NEW, &ty, &variant(1, &[Val::range(3, 6)])));
        }
        "RangeIsEmpty" | "RangeLen" | "RangeClone" | "SliceLastMut" | "VecPop"
        | "OptionOrRange" => {
            let item = range(USIZE);
            memory.push(on.holding(NEW, &item, &Val::range(3, 6)));
            if name == "VecPop" {
                let v = Val::Vec { ptr: at(NEW, 0), cap: 1, len: 1 };
                memory.push(on.holding(NEW + 1, &vec_of(item), &v));
            }
        }
        "OptionCloneVec" | "OptionVecAsDeref" => {
            let v = Val::Vec { ptr: at(NEW, 0), cap: 2, len: 2 };
            memory.push(Allocation { align_log2: 0, ..alloc(NEW, MUT, &[51, 52]) });
            memory.push(on.holding(NEW + 1, &option(vec_of(U8)), &some(v)));
        }
        _ => {}
    }
    let (got, mem) = on.run(program, &vals, &memory);
    if let Some((id, bytes)) = after {
        let written = mem.iter().find(|alloc| alloc.alloc_id == id).expect("live allocation");
        let want: Vec<AllocByte> =
            bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
        assert_eq!(written.bytes, want, "allocation {id} after `{name}`");
    }
    got
}

/// An option carrying a pointer with a checked enum layout.
fn checked_option(id: u32, words: u64, item: Ty) -> Ty {
    let size = words * 8;
    tagged(id, size, 3, &[strukt(id + 1, size, 3, &[]), strukt(id + 2, size, 3, &[(8, item)])])
}

#[test]
fn slice_results_use_the_destination_option_layout() {
    on_targets(PTR64_TARGETS, |on| {
        let span = (bytes(), slice_at(1, 0, 2));
        let item = checked_option(610, 2, reference(SHARED, U8));
        let view = checked_option(613, 3, bytes());
        let run =
            |op, args: &[(Ty, Val)], dst: &Ty| run_op(on, op, json!({"elem":U8}), args, dst, None);
        let source = core::slice::from_ref(&span);
        assert_eq!(run("SliceLast", source, &item), Returned(variant(1, &[ptr(1, 1)])));
        assert_eq!(run("SliceLast", source, &view), Unsupported);
        let past = [span.clone(), (USIZE, Val::usize_val(2))];
        assert_eq!(run("SliceGet", &past, &item), Returned(variant(0, &[])));
        let get = |end| {
            let args = [span.clone(), (range(USIZE), Val::range(1, end))];
            run("SliceGetRange", &args, &view)
        };
        assert_eq!(get(2), Returned(variant(1, &[slice_at(1, 1, 1)])));
        assert_eq!(get(3), Returned(variant(0, &[])));
        let plan = range(USIZE);
        let out = checked_option(616, 2, reference(MUT, plan.clone()));
        let last = |len| {
            let args = [(reference(MUT, slice(plan.clone())), slice_at(NEW, 0, len))];
            run_op(on, "SliceLastMut", json!({}), &args, &out, None)
        };
        assert_eq!(last(1), Returned(variant(1, &[ptr(NEW, 0)])));
        assert_eq!(last(0), Returned(variant(0, &[])));
    });
}

#[test]
fn expect_moves_the_active_entry_guard() {
    let owner = tagged(
        620,
        32,
        3,
        &[
            word_struct(621, 4, &[(1, service(41))]),
            word_struct(622, 4, &[(1, service(42))]),
            word_struct(623, 4, &[(1, vec_of(U8))]),
            word_struct(624, 4, &[(1, service(43))]),
        ],
    );
    let drop_action = tagged(625, 1, 0, &[strukt(626, 1, 0, &[]), strukt(627, 1, 0, &[])]);
    let guard =
        word_struct(628, 7, &[(0, owner), (4, USIZE), (5, USIZE), (6, drop_action), (6, Ty::Unit)]);
    let opt = checked_option(629, 8, guard.clone());
    let stored = Val::Vec { ptr: at(1, 0), len: 2, cap: 2 };
    let value = Val::Tuple(vec![
        variant(2, &[stored]),
        Val::usize_val(0),
        Val::usize_val(2),
        variant(0, &[]),
        Val::Unit,
    ]);
    let mem =
        [Allocation { align_log2: 0, ..alloc(1, MUT, &[3, 7]) }, alloc(2, SHARED, b"missing")];
    let expect = |payload: Val| {
        let args = [(opt.clone(), payload), (reference(SHARED, Ty::Str), slice_at(2, 0, 7))];
        call_in(&mem, json!({"kind":"option_expect","inner":guard}), &args, &guard).0
    };
    assert_eq!(expect(variant(1, core::slice::from_ref(&value))), Returned(value));
    assert_eq!(expect(variant(0, &[])), Unwound);
}

/// Consume a record with two unobserved service handles. The source
/// buffer has one borrowed and one owned key, plus an unused slot.
fn collect_keys(on: Target) -> (Got, Got) {
    let service = |id| {
        let Ty::Struct(mut ty) = word_struct(id, 1, &[]) else { unreachable!() };
        ty.lean_id = Some((3 << 32) + u64::from(id));
        reference(SHARED, Ty::Struct(ty))
    };
    let source = vec_of(byte_cow());
    let keys = vec_of(vec_of(U8));
    let item = Ty::FnDef { id: 3 };
    let input = word_struct(
        181,
        6,
        &[(0, USIZE), (1, source.clone()), (4, service(182)), (5, service(183))],
    );
    let output = word_struct(184, 4, &[(0, USIZE), (1, keys.clone())]);
    let iter = iterator(word_struct(185, 4, &[(0, source.clone())]));
    let map = iterator(word_struct(186, 4, &[(0, source.clone()), (3, item.clone())]));
    let take = |i, ty| json!({ "kind": "move_place", "place": { "local": 1, "projection": [field(i, ty)] } });
    let f = json!({ "kind": "constant", "ty": item, "lit": { "kind": "zero_sized" } });
    let call = |name, args: &[Value], dst, target| {
        block(&[], core_call(op_json(name, json!({})), args, dst, target))
    };
    let build = json!({ "kind": "aggregate_struct", "ty": output, "fields": [mv(2), mv(6)] });
    let blocks = [
        block(
            &[assign(2, usage(take(0, &USIZE))), assign(3, usage(take(1, &source)))],
            json!({ "kind": "goto", "block": 1 }),
        ),
        call("VecIntoIter", &[mv(3)], 4, 2),
        call("SliceMap", &[mv(4), f], 5, 3),
        call("VecCollectOwned", &[mv(5)], 6, 4),
        block(&[assign(0, build)], json!({ "kind": "ret" })),
    ];
    let program = program(&[body(1, &[output, input, USIZE, source, iter, map, keys], &blocks)]);
    let mut mem = on.memory();
    let borrowed = variant(0, &[slice_at(1, 1, 2)]);
    let owned = variant(1, &[VEC]);
    let mut buf = on.holding(7, &byte_cow(), &borrowed);
    buf.bytes.extend(on.holding(7, &byte_cow(), &owned).bytes);
    buf.bytes.resize(72, AllocByte::Uninit);
    mem.push(buf);
    mem.push(alloc(8, MUT, &[0; 16]));
    let outer = Val::Vec { ptr: at(7, 0), cap: 3, len: 2 };
    let child = Val::usize_val(42);
    let record = Val::Tuple(vec![child.clone(), outer.clone(), ptr(8, 0), ptr(8, 8)]);
    // The borrow cannot overlap a key buffer or dangle.
    for id in [4, 7, 99] {
        let mut bad = mem.clone();
        let key = variant(0, &[slice_at(id, 0, 2)]);
        let bytes = on.holding(7, &byte_cow(), &key).bytes;
        bad[6].bytes[..24].copy_from_slice(&bytes);
        let (got, _) = on.run(program.clone(), std::slice::from_ref(&record), &bad);
        assert!(matches!(got, Undefined(_)), "{id}: {got:?}");
    }
    let (got, after) = on.run(program, &[record], &mem);
    if matches!(got, Returned(_)) {
        let fresh: Vec<_> = after.iter().filter(|a| a.live && a.alloc_id > 8).collect();
        assert_eq!(fresh.len(), 1);
        let copy_id = fresh[0].alloc_id;
        let copied = Val::Vec { ptr: at(copy_id, 0), cap: 2, len: 2 };
        let mut want = on.holding(7, &vec_of(U8), &copied).bytes;
        want.extend(on.holding(7, &vec_of(U8), &VEC).bytes);
        want.resize(72, AllocByte::Uninit);
        let bytes = |id| &after.iter().find(|a| a.alloc_id == id).unwrap().bytes;
        assert_eq!(*bytes(7), want);
        assert_eq!(*bytes(copy_id), alloc(copy_id, MUT, &[2, 3]).bytes);
        assert_eq!(*bytes(4), mem[3].bytes);
    }
    (got, Returned(Val::Tuple(vec![child, outer])))
}

pub(super) fn ring_types() -> (Ty, Ty) {
    let pair = word_struct(213, 4, &[(0, range(USIZE)), (2, range(USIZE))]);
    let slot = ty(json!({ "kind": "union", "layout": {
        "id": 214, "size": 32, "align_log2": 3, "field_offsets": [0, 0]
    }, "fields": [Ty::Unit, array(USIZE, 4)] }));
    let Ty::Struct(mut s) = word_struct(215, 4, &[(0, vec_of(slot)), (3, USIZE)]) else {
        unreachable!()
    };
    s.lean_id = Some((2 << 32) + 2);
    let ring = Ty::Struct(s);
    (ring, pair)
}

/// A full wrapped allocation grows by moving the shorter piece.
/// Prepending wraps to the last slot. Extend writes through the end,
/// consumes its vector and leaves the unused slot uninitialized.
fn ring(on: Target, name: &str) -> (Got, Got) {
    let (ring, pair) = ring_types();
    let header = |buf, cap, head, n| {
        let prefix = Val::Vec { ptr: at(buf, 0), cap, len: head };
        on.holding(8, &ring, &Val::Tuple(vec![prefix, Val::usize_val(n)]))
    };
    let record = |j: u64| Val::Tuple(vec![Val::range(j, j + 1), Val::range(j + 1, j + 3)]);
    let slots = |ids: &[u64]| {
        ids.iter()
            .flat_map(|&i| {
                if i == 0 {
                    vec![AllocByte::Uninit; 32]
                } else {
                    on.holding(7, &pair, &record(i)).bytes
                }
            })
            .collect::<Vec<_>>()
    };
    let query = name == "DequeLen";
    let out = if query { USIZE } else { Ty::Unit };
    let mut last = Unsupported;
    for head in if name == "DequeReserve" { &[1, 3][..] } else { &[0] } {
        let mut tys = vec![out.clone(), reference(if query { SHARED } else { MUT }, ring.clone())];
        let mut args = vec![ptr(8, 0)];
        let mut mem = on.memory();
        let mut inputs = vec![mv(1)];
        let (old, new, start, next, count, final_len) = match name {
            "DequeReserve" => {
                tys.push(USIZE);
                args.push(Val::usize_val(1));
                let (next, new) = if *head == 1 {
                    (1, vec![1, 2, 3, 4, 1, 0, 0, 0])
                } else {
                    (7, vec![1, 2, 3, 4, 0, 0, 0, 4])
                };
                (vec![1, 2, 3, 4], new, *head, next, 4, 4)
            }
            "DequeExtend" => {
                tys.push(vec_of(pair.clone()));
                args.push(Val::Vec { ptr: at(9, 0), cap: 3, len: 2 });
                (vec![0, 0, 1, 2, 0], vec![4, 0, 1, 2, 3], 2, 2, 2, 4)
            }
            "DequePushFront" => {
                tys.push(pair.clone());
                args.push(record(9));
                (vec![1, 2, 0, 0], vec![1, 2, 0, 9], 0, 3, 2, 3)
            }
            _ => (vec![2, 0, 0, 1], vec![2, 0, 0, 1], 3, 3, 2, 2),
        };
        let data = Allocation {
            alloc_id: 7,
            align_log2: 3,
            mutability: MUT,
            live: true,
            bytes: slots(&old),
        };
        mem.push(data.clone());
        mem.push(header(7, old.len() as u64, start, count));
        if name == "DequeExtend" {
            mem.push(Allocation { alloc_id: 9, bytes: slots(&[3, 4, 0]), ..data });
        }
        if !query {
            inputs.push(mv(2));
        }
        let blocks = [
            block(&[], core_call(op_json(name, json!({})), &inputs, 0, 1)),
            block(&[], json!({ "kind": "ret" })),
        ];
        let prog = program(&[body(args.len(), &tys, &blocks)]);
        let (got, after) = on.run(prog.clone(), &args, &mem);
        if !matches!(got, Returned(_)) {
            return (got, Returned(Val::Unit));
        }
        let get = |id| after.iter().find(|a| a.alloc_id == id).unwrap();
        let grew = new.len() != old.len();
        assert_ne!(get(7).live, grew);
        if name == "DequeExtend" {
            assert!(!get(9).live);
        }
        let buf = if grew {
            after.iter().find(|a| a.live && a.alloc_id > 8).unwrap().alloc_id
        } else {
            7
        };
        assert_eq!(get(buf).bytes, slots(&new), "{name} head {head}");
        assert_eq!(get(8).bytes, header(buf, new.len() as u64, next, final_len).bytes);
        if query {
            mem[7] = header(7, 4, 4, 2);
            assert!(matches!(on.run(prog, &args, &mem).0, Undefined(_)));
        }
        last = got;
    }
    (last, Returned(if query { Val::usize_val(2) } else { Val::Unit }))
}

/// Vec::extend moves the nested byte allocation into a spare slot.
/// The old source buffer dies. The byte allocation stays live.
fn transfer_child(on: Target) -> (Got, Got) {
    let page = word_struct(195, 1, &[(0, USIZE)]);
    let child = strukt(
        196,
        48,
        4,
        &[(16, page), (0, int(IntWidth::I128, false)), (24, option(vec_of(U8)))],
    );
    let child_vec = vec_of(child.clone());
    let bound = Val::Vec { ptr: at(7, 0), cap: 2, len: 2 };
    let value = Val::Tuple(vec![Val::Tuple(vec![Val::usize_val(3)]), Val::u128(9), some(bound)]);
    let mut mem = on.memory();
    mem.push(Allocation { align_log2: 0, ..alloc(7, MUT, &[31, 32]) });
    let src = Allocation { align_log2: 4, ..on.holding(8, &child, &value) };
    mem.push(src.clone());
    mem.push(Allocation {
        alloc_id: 9,
        align_log2: 4,
        mutability: MUT,
        live: true,
        bytes: vec![AllocByte::Uninit; 48],
    });
    mem.push(on.holding(10, &child_vec, &Val::Vec { ptr: at(9, 0), cap: 1, len: 0 }));
    let blocks = [
        block(&[], core_call(op_json("VecExtendMove", json!({})), &[mv(1), mv(2)], 0, 1)),
        block(&[], json!({ "kind": "ret" })),
    ];
    let tys = [Ty::Unit, reference(MUT, child_vec.clone()), child_vec.clone()];
    let args = [ptr(10, 0), Val::Vec { ptr: at(8, 0), cap: 1, len: 1 }];
    let (got, after) = on.run(program(&[body(2, &tys, &blocks)]), &args, &mem);
    if matches!(got, Returned(_)) {
        let get = |id| after.iter().find(|a| a.alloc_id == id).unwrap();
        assert!(get(7).live && !get(8).live && get(9).live);
        assert_eq!(get(9).bytes, src.bytes);
        let dest = Val::Vec { ptr: at(9, 0), cap: 1, len: 1 };
        assert_eq!(get(10).bytes, on.holding(10, &child_vec, &dest).bytes);
    }
    (got, Returned(Val::Unit))
}

/// Rev moves the back lease. Drop drains the front, sees None, then
/// releases the whole buffer. A premature deallocation must fail.
fn drain_path(on: Target) -> (Got, Got) {
    let pair = word_struct(188, 2, &[(0, opaque_handle()), (1, USIZE)]);
    let buf = vec_of(pair.clone());
    let iter = |id| iterator(word_struct(id, 4, &[(0, buf.clone()), (3, USIZE)]));
    let (forward, reverse) = (iter(189), iter(190));
    let item =
        tagged(191, 24, 3, &[word_struct(192, 3, &[]), word_struct(193, 3, &[(1, pair.clone())])]);
    let out = word_struct(194, 9, &[(0, item.clone()), (3, item.clone()), (6, item.clone())]);
    let tys = [
        out.clone(),
        buf,
        forward,
        reverse.clone(),
        reference(MUT, reverse),
        item.clone(),
        item.clone(),
        item,
        Ty::Unit,
    ];
    let value = |n: u8| {
        Val::Tuple(vec![
            Val::Bytes(vec![AllocByte::Init { byte: n, prov: None }; 4]),
            Val::usize_val(u64::from(n)),
        ])
    };
    let mut mem = on.memory();
    let mut allocation = on.holding(7, &pair, &value(1));
    allocation.bytes.extend(on.holding(7, &pair, &value(2)).bytes);
    allocation.bytes.resize(48, AllocByte::Uninit);
    mem.push(allocation);
    let run = |early| {
        let mut blocks = vec![
            block(&[], core_call(op_json("VecIntoIter", json!({})), &[mv(1)], 2, 1)),
            block(&[], core_call(op_json("VecIntoIterRev", json!({})), &[mv(2)], 3, 2)),
        ];
        let borrow = json!({ "kind": "ref", "mutability": "mut",
            "place": { "local": 3, "projection": [] } });
        for (i, op) in
            ["VecIntoIterNextBack", "VecIntoIterNext", "VecIntoIterNext"].iter().enumerate()
        {
            blocks.push(block(
                &[assign(4, borrow.clone())],
                core_call(
                    op_json(op, json!({})),
                    &[mv(4)],
                    i + 5,
                    if early && i == 0 { 5 } else { i + 3 },
                ),
            ));
        }
        blocks.push(block(
            &[],
            json!({
                "kind": "drop", "place": { "local": 3, "projection": [] },
                "target": 6, "unwind": "continue",
            }),
        ));
        let build =
            json!({ "kind": "aggregate_struct", "ty": out, "fields": [mv(5), mv(6), mv(7)] });
        blocks.push(block(&[assign(0, build)], json!({ "kind": "ret" })));
        let (got, after) = on.run(
            program(&[body(1, &tys, &blocks)]),
            &[Val::Vec { ptr: at(7, 0), cap: 3, len: 2 }],
            &mem,
        );
        if matches!(got, Returned(_)) {
            assert!(!after.iter().find(|a| a.alloc_id == 7).unwrap().live);
        }
        got
    };
    assert_eq!(run(true), Unsupported);
    (
        run(false),
        Returned(Val::Tuple(vec![
            variant(1, &[value(2)]),
            variant(1, &[value(1)]),
            variant(0, &[]),
        ])),
    )
}

/// Consume one borrowed pair and check the cursor at exhaustion.
fn next_pair(on: Target) -> (Got, Got) {
    let Ty::Struct(mut pair) = word_struct(181, 4, &[(0, bytes()), (2, bytes())]) else {
        unreachable!()
    };
    pair.lean_id = Some((7 << 32) + 181);
    let pair = Ty::Struct(pair);
    let buf = vec_of(pair.clone());
    let handle = |id| {
        let Ty::Struct(s) = word_struct(id, 1, &[]) else { unreachable!() };
        reference(SHARED, Ty::OpaqueHandle(s.layout))
    };
    let input = word_struct(182, 5, &[(0, buf.clone()), (3, handle(183)), (4, handle(184))]);
    let it = iterator(word_struct(185, 4, &[(0, buf.clone()), (3, USIZE)]));
    let tys = [
        int(IntWidth::Isize, true),
        input,
        buf.clone(),
        it.clone(),
        reference(MUT, it),
        option(tuple(&[bytes(), bytes()])),
    ];
    let take =
        json!({ "kind": "move_place", "place": { "local": 1, "projection": [field(0, &buf)] } });
    let mut mem = on.memory();
    let data = Val::Tuple(vec![slice_at(1, 1, 2), slice_at(1, 3, 1)]);
    let mut allocation = on.holding(7, &pair, &data);
    allocation.bytes.resize(64, AllocByte::Uninit);
    mem.push(allocation);
    mem.push(alloc(8, MUT, &[0; 16]));
    let record = Val::Tuple(vec![Val::Vec { ptr: at(7, 0), cap: 2, len: 1 }, ptr(8, 0), ptr(8, 8)]);
    let run = |times: usize| {
        let mut blocks = vec![block(
            &[assign(2, usage(take.clone()))],
            core_call(op_json("VecIntoIter", json!({})), &[mv(2)], 3, 1),
        )];
        for i in 1..=times {
            let borrow = json!({ "kind": "ref", "mutability": "mut",
                "place": { "local": 3, "projection": [] } });
            blocks.push(block(
                &[assign(4, borrow)],
                core_call(op_json("VecIntoIterNext", json!({})), &[mv(4)], 5, i + 1),
            ));
        }
        let disc = json!({ "kind": "discriminant", "place": { "local": 5, "projection": [] } });
        blocks.push(block(
            &[assign(0, disc)],
            json!({
                "kind": "drop", "place": { "local": 3, "projection": [] },
                "target": times + 2, "unwind": "continue",
            }),
        ));
        blocks.push(block(&[], json!({ "kind": "ret" })));
        let (got, after) =
            on.run(program(&[body(1, &tys, &blocks)]), std::slice::from_ref(&record), &mem);
        if matches!(got, Returned(_)) {
            assert!(!after.iter().find(|a| a.alloc_id == 7).unwrap().live);
        }
        got
    };
    assert_eq!(run(1), Returned(Val::isize_val(1)));
    (run(2), Returned(Val::isize_val(0)))
}

pub(super) fn service(id: u32) -> Ty {
    let Ty::Struct(s) = word_struct(id, 1, &[]) else { unreachable!() };
    Ty::OpaqueHandle(s.layout)
}

pub(super) fn transaction(on: Target) -> (Ty, Ty, Vec<Allocation>) {
    let Ty::Struct(mut slot) = word_struct(185, 1, &[(0, raw(SHARED, array(U8, 24)))]) else {
        unreachable!()
    };
    slot.lean_id = Some((6 << 32) + 42);
    let arc = Ty::Struct(slot);
    let loan = reference(SHARED, arc.clone());
    let queue = vec_of(U8);
    let marker = strukt(186, 0, 0, &[(0, Ty::Unit)]);
    let owner = word_struct(
        187,
        4,
        &[
            (0, reference(MUT, U64)),
            (1, reference(SHARED, service(41))),
            (2, reference(MUT, queue.clone())),
            (3, loan.clone()),
            (4, Ty::Unit),
            (4, Ty::Unit),
            (4, marker),
        ],
    );
    let record = Val::Tuple(vec![
        ptr(1, 0),
        ptr(2, 0),
        ptr(3, 0),
        ptr(4, 0),
        Val::Unit,
        Val::Unit,
        Val::Tuple(vec![Val::Unit]),
    ]);
    let mut counts = [0; 24];
    counts[0] = 1;
    counts[8] = 1;
    let mem = vec![
        alloc(1, MUT, &[0; 8]),
        alloc(2, SHARED, &[0; 8]),
        on.holding(3, &queue, &Val::Vec { ptr: at(5, 0), cap: 1, len: 0 }),
        on.holding(4, &arc, &Val::Tuple(vec![ptr(6, 0)])),
        Allocation { align_log2: 0, ..alloc(5, MUT, &[0]) },
        alloc(6, MUT, &counts),
        on.holding(7, &owner, &record),
    ];
    (owner, loan, mem)
}

/// Project a private service behind the fourth transaction loan.
fn borrow_service(on: Target) -> (Got, Got) {
    let (owner, loan, mem) = transaction(on);
    let vals = [ptr(7, 0)];
    let read = assign(2, usage(copy_place(1, &[json!({ "kind": "deref" }), field(3, &loan)])));
    let blocks = [
        block(&[read], core_call(op_json("ArcServiceRef", json!({})), &[mv(2)], 3, 1)),
        block(&[], json!({ "kind": "ret" })),
    ];
    let dst = reference(SHARED, service(42));
    let locals = [Ty::Unit, reference(MUT, owner.clone()), loan, dst];
    let program = program(&[body(1, &locals, &blocks)]);
    for off in [0, 8] {
        let mut bad = mem.clone();
        bad[5].bytes[off] = AllocByte::Init { byte: 0, prov: None };
        let (got, _) = on.run(program.clone(), &vals, &bad);
        assert!(matches!(got, Undefined(_)), "{off}: {got:?}");
    }
    let (got, _) = on.run(program, &vals, &mem);
    (got, Returned(Val::Unit))
}

/// Chain the unchanged left interval, the replacement slice, and
/// the right interval. A second run exchanges the two inputs of
/// the first chain. They have incompatible logical fields.
fn chain_children(on: Target) -> (Got, Got) {
    use super::iterator_maps::child_mapper;
    let (owner, _, mut mem) = transaction(on);
    let page = word_struct(260, 2, &[(0, USIZE), (1, USIZE)]);
    let item = word_struct(261, 5, &[(0, page.clone()), (2, vec_of(U8))]);
    let view = reference(SHARED, slice(item.clone()));
    let empty = strukt(262, 0, 0, &[]);
    let handle = reference(SHARED, service(41));
    let reader = word_struct(263, 4, &[(0, handle.clone()), (1, USIZE), (2, option(USIZE))]);
    let read = reference(SHARED, reader.clone());
    let env = word_struct(264, 1, &[(0, read.clone())]);
    let f = reference(SHARED, env.clone());
    let r = range(USIZE);
    let it = iterator(word_struct(265, 2, &[(0, view.clone())]));
    let old = iterator(word_struct(266, 3, &[(0, r.clone()), (2, f.clone())]));
    let new = iterator(word_struct(267, 2, &[(0, view.clone()), (2, empty.clone())]));
    let fields = [
        (0, r.clone()),
        (2, f.clone()),
        (3, view.clone()),
        (5, empty.clone()),
        (5, r.clone()),
        (7, f.clone()),
    ];
    let first = iterator(word_struct(268, 5, &fields[..4]));
    let both = iterator(word_struct(269, 9, &fields));
    let seq = vec_of(item.clone());
    let borrow = |dst, local: usize| {
        assign(
            dst,
            json!({
                "kind": "ref", "mutability": "shared", "place": {"local": local, "projection": []},
            }),
        )
    };
    let make = |dst, ty: &Ty, fields: &[Value]| {
        assign(
            dst,
            json!({
                "kind": "aggregate_struct", "ty": ty, "fields": fields,
            }),
        )
    };
    let child = tuple(&[page.clone(), int(IntWidth::I128, false), option(bytes())]);
    let locals = [
        int(IntWidth::Isize, true),
        reference(MUT, owner),
        handle,
        USIZE,
        option(USIZE),
        r.clone(),
        r,
        empty.clone(),
        seq.clone(),
        reader.clone(),
        read,
        env.clone(),
        f.clone(),
        reference(SHARED, seq),
        view,
        it,
        old.clone(),
        new,
        first,
        old,
        both.clone(),
        reference(MUT, both),
        option(child.clone()),
    ];
    let init = [
        make(9, &reader, &[mv(2), mv(3), mv(4)]),
        borrow(10, 9),
        make(11, &env, &[mv(10)]),
        borrow(12, 11),
        borrow(13, 8),
    ];
    let child = Val::Tuple(vec![Val::usize_val(7), Val::usize_val(8)]);
    let key = Val::Vec { ptr: at(9, 0), cap: 1, len: 1 };
    mem.push(on.holding(8, &item, &Val::Tuple(vec![child, key])));
    mem.push(Allocation { align_log2: 0, ..alloc(9, MUT, &[42]) });
    let args = [
        ptr(7, 0),
        ptr(2, 0),
        Val::usize_val(5),
        none(),
        Val::range(0, 2),
        Val::range(4, 5),
        Val::Tuple(vec![]),
        Val::Vec { ptr: at(8, 0), cap: 1, len: 1 },
    ];
    let run = |pair: [Value; 2], n: usize, panic| {
        let call = |name, args: &[Value], dst, target| {
            block(&[], core_call(op_json(name, json!({})), args, dst, target))
        };
        let mut blocks = vec![
            block(&init, core_call(op_json("VecDeref", json!({})), &[mv(13)], 14, 1)),
            call("SliceIter", &[mv(14)], 15, 2),
            call("SliceMap", &[mv(5), cp(12)], 16, 3),
            call("SliceMap", &[mv(15), mv(7)], 17, 4),
            call("IterChain", &pair, 18, 5),
            call("SliceMap", &[mv(6), mv(12)], 19, 6),
            call("IterChain", &[mv(18), mv(19)], 20, 7),
        ];
        for _ in 0..n {
            let borrow = json!({"kind":"ref","mutability":"mut",
                "place":{"local":20,"projection":[]}});
            let next = json!({"kind":"call_via","via":{"kind":"chain_next","inserted":2},
                "callee":1,"args":[mv(21)],"dst":22,"target":blocks.len()+1,"unwind":"continue"});
            blocks.push(block(&[assign(21, borrow)], next));
        }
        let disc = json!({"kind":"discriminant","place":{"local":22,"projection":[]}});
        blocks.push(block(&[assign(0, disc)], json!({"kind":"ret"})));
        let view = tuple(&[page.clone(), int(IntWidth::I128, false), option(bytes())]);
        let keep = child_mapper(&view, &page, f.clone(), USIZE, false);
        let replace = child_mapper(
            &view,
            &page,
            reference(MUT, empty.clone()),
            reference(SHARED, item.clone()),
            panic,
        );
        let mut p = program(&[body(8, &locals, &blocks), keep, replace]);
        p["panic"] = json!("abort");
        on.run(p, &args, &mem).0
    };
    assert_eq!(run([mv(17), mv(16)], 1, false), Unsupported);
    let forward = || [mv(16), mv(17)];
    let present = Returned(Val::isize_val(1));
    assert_eq!(run(forward(), 2, true), present);
    assert_eq!(run(forward(), 3, true), Aborted);
    assert_eq!(run(forward(), 4, false), present);
    (run(forward(), 5, false), Returned(Val::isize_val(0)))
}
/// Moving the adapter records the predicate but does not call it.
/// A state with the same field types and a different layout is not a
/// byte zip. The predicate is exercised separately by prefix_count.
fn take_while(on: Target) -> (Got, Got) {
    let env = strukt(270, 0, 0, &[]);
    let iter = iterator(word_struct(271, 2, &[(0, bytes())]));
    let prefix = iterator(word_struct(273, 7, &[(0, bytes()), (2, bytes()), (4, env.clone())]));
    let run = |words, cursor| {
        let zip = iterator(word_struct(272, words, &[(0, bytes()), (2, bytes())]));
        let locals = [Ty::Unit, bytes(), bytes(), env.clone(), iter.clone(), zip, prefix.clone()];
        let call = |name, args: &[Value], dst, target| {
            block(&[], core_call(op_json(name, json!({})), args, dst, target))
        };
        let blocks = [
            call("SliceIter", &[mv(1)], 4, 1),
            call("SliceZip", &[mv(4), mv(2)], 5, 2),
            call("SliceTakeWhile", &[cursor, mv(3)], 6, 3),
            block(&[], json!({"kind":"ret"})),
        ];
        let args = [slice_at(1, 0, 2), slice_at(2, 0, 2), Val::Tuple(vec![])];
        on.run(program(&[body(3, &locals, &blocks)]), &args, &on.memory()).0
    };
    assert_eq!(run(4, mv(5)), Unsupported);
    assert_eq!(run(6, cp(5)), Unsupported);
    (run(6, mv(5)), Returned(Val::Unit))
}

/// A builder borrows two pairs, takes at most one, then calls next twice.
fn take_pairs(on: Target) -> (Got, Got) {
    let Ty::Struct(mut pair) = word_struct(274, 4, &[(0, bytes()), (2, bytes())]) else {
        unreachable!()
    };
    pair.lean_id = Some((7 << 32) + 274);
    let pair = Ty::Struct(pair);
    let buf = vec_of(pair.clone());
    let handle = |id| {
        let Ty::Struct(s) = word_struct(id, 1, &[]) else { unreachable!() };
        reference(SHARED, Ty::OpaqueHandle(s.layout))
    };
    let owner = word_struct(275, 5, &[(0, buf.clone()), (3, handle(276)), (4, handle(277))]);
    let view = reference(SHARED, slice(pair.clone()));
    let iter = iterator(word_struct(278, 2, &[(0, view.clone())]));
    let limit = iterator(word_struct(279, 3, &[(0, view.clone()), (2, USIZE)]));
    let tys = [
        int(IntWidth::Isize, true),
        owner,
        USIZE,
        buf.clone(),
        reference(SHARED, buf.clone()),
        view,
        iter,
        limit.clone(),
        reference(MUT, limit),
        option(reference(SHARED, pair.clone())),
    ];
    let take =
        json!({ "kind": "move_place", "place": { "local": 1, "projection": [field(0, &buf)] } });
    let mut mem = on.memory();
    let data = Val::Tuple(vec![slice_at(1, 1, 2), slice_at(1, 3, 1)]);
    let mut allocation = on.holding(7, &pair, &data);
    allocation.bytes.extend(on.holding(7, &pair, &data).bytes);
    mem.push(allocation);
    mem.push(alloc(8, MUT, &[0; 16]));
    let record = Val::Tuple(vec![Val::Vec { ptr: at(7, 0), cap: 2, len: 2 }, ptr(8, 0), ptr(8, 8)]);
    let run = |n| {
        let borrow = |m, local: usize| {
            json!({ "kind":"ref", "mutability":m,
            "place": { "local":local, "projection":[] } })
        };
        let call = |name, args: &[Value], dst, target| {
            core_call(op_json(name, json!({})), args, dst, target)
        };
        let disc = json!({ "kind":"discriminant", "place": { "local":9, "projection":[] } });
        let blocks = [
            block(
                &[assign(3, usage(take.clone())), assign(4, borrow("shared", 3))],
                call("VecDeref", &[mv(4)], 5, 1),
            ),
            block(&[], call("SliceIter", &[mv(5)], 6, 2)),
            block(&[], call("SliceTake", &[mv(6), mv(2)], 7, 3)),
            block(&[assign(8, borrow("mut", 7))], call("SliceNext", &[mv(8)], 9, 4)),
            block(&[assign(8, borrow("mut", 7))], call("SliceNext", &[mv(8)], 9, 5)),
            block(&[assign(0, disc)], json!({"kind":"ret"})),
        ];
        let args = [record.clone(), Val::usize_val(n)];
        on.run(program(&[body(2, &tys, &blocks)]), &args, &mem).0
    };
    assert_eq!(run(2), Returned(Val::isize_val(1)));
    (run(1), Returned(Val::isize_val(0)))
}

/// What the witness of the core operation `name` does, and what it should do.
fn op_witness(on: Target, name: &str) -> Option<(Got, Got)> {
    let u8_ref = || reference(SHARED, U8);
    let u8_mut = || reference(MUT, U8);
    let vec_ref = |m| (reference(m, vec_of(U8)), ptr(3, 0));
    let box_ref = |m| (reference(m, boxed(U8)), ptr(5, 0));
    let cow_ref = || (reference(SHARED, byte_cow()), ptr(7, 0));
    // A `Vec<u8>` of `len` elements that the operation makes.
    let copied = |len| Val::Vec { ptr: at(NEW, 0), cap: len, len };
    let len = |n| (USIZE, Val::usize_val(n));
    let byte = |x| (U8, Val::u8(x));
    let run = |op: Value, args: &[(Ty, Val)], ret: &Ty| run_op(on, name, op, args, ret, None);
    let elem = |op: &[(&str, Value)]| {
        let mut out = json!({ "elem": U8 });
        op.iter().for_each(|(key, val)| out[*key] = val.clone());
        out
    };
    // Five bytes, borrowed.
    let input = || (bytes(), slice_at(1, 0, 5));
    // `T op T -> R` on an integer type, given as `(type, bits)`.
    let int_fields = |ty: &Ty| serde_json::to_value(ty).unwrap();
    let on_u8 = |args: &[(Ty, Val)], ret: Ty, want: Val| {
        Some((run(int_fields(&U8), args, &ret), Returned(want)))
    };
    let on_u16 = |want: u16| {
        let got = run(int_fields(&U16), &[(U16, Val::u16(0x1234))], &U16);
        Some((got, Returned(Val::u16(want))))
    };
    let bits = |n| (U32, Val::u32(n));
    let overflow = |x, over| pair(Val::u8(x), Val::Bool(over));
    let pointee = |ty: Ty| json!({ "mutability": "shared", "pointee": ty });
    // A `*const u16` that starts at element 2.
    let half = |offset| (raw(SHARED, U16), ptr(1, offset));
    let signed = |n: i64| (int(IntWidth::Isize, true), Val::isize_val(n));
    let moves_to = |count: (Ty, Val), offset| {
        Some((run(pointee(U16), &[half(4), count], &raw(SHARED, U16)), Returned(ptr(1, offset))))
    };
    let (v, one, two) = (vector_ty(4), lanes(&[7, 8, 9, 10]), lanes(&[1, 2, 3, 10]));
    let on_lanes = |f: fn(u64, u64) -> u64| {
        let args = [(v.clone(), one.clone()), (v.clone(), two.clone())];
        let want = [f(7, 1), f(8, 2), f(9, 3), f(10, 10)];
        Some((run(json!({ "ty": v }), &args, &v), Returned(lanes(&want))))
    };
    let mask = |holds: bool| if holds { u64::MAX } else { 0 };
    let outcomes = || json!({ "ok_ty": U8, "err_ty": U8 });
    let on_ty = || json!({ "ty": U8 });
    let on_inner = || json!({ "inner": U8 });
    let returned = |op: Value, args: &[(Ty, Val)], ret: Ty, want: Val| {
        Some((run(op, args, &ret), Returned(want)))
    };
    let writes = |op: Value, args: &[(Ty, Val)], ret: Ty, want: Val, id: u64, bytes: &[u8]| {
        Some((run_op(on, name, op, args, &ret, Some((id, bytes))), Returned(want)))
    };
    let no_fields = || json!({});
    let items_of = |next: &str, item: &Ty, args: &[(Ty, Val)], make: &[(&str, &[usize], Ty)]| {
        items_for(on.name, next, item, args, make, &on.memory())
    };
    match name {
        // Slices.
        "SliceLen" => returned(no_fields(), &[input()], USIZE, Val::usize_val(5)),
        "SliceGetUncheckedRangeTo" => {
            let to = (Ty::RangeTo { elem: Box::new(USIZE) }, Val::range_to(2));
            returned(no_fields(), &[input(), to], bytes(), slice_at(1, 0, 2))
        }
        "SliceGetUncheckedRangeFrom" => {
            let from = (Ty::RangeFrom { elem: Box::new(USIZE) }, Val::range_from(2));
            returned(no_fields(), &[input(), from], bytes(), slice_at(1, 2, 3))
        }
        "SliceGetUncheckedRange" => {
            let within = (range(USIZE), Val::range(1, 3));
            returned(no_fields(), &[input(), within], bytes(), slice_at(1, 1, 2))
        }
        "SliceGetUncheckedIndex" => returned(no_fields(), &[input(), len(4)], u8_ref(), ptr(1, 4)),
        "SliceIndexRange" => {
            let within = (range(USIZE), Val::range(1, 3));
            let op = elem(&[("mutability", json!("shared"))]);
            returned(op, &[input(), within], bytes(), slice_at(1, 1, 2))
        }
        "SliceIndexRangeFrom" => {
            let from = (Ty::RangeFrom { elem: Box::new(USIZE) }, Val::range_from(2));
            let op = elem(&[("mutability", json!("shared"))]);
            returned(op, &[input(), from], bytes(), slice_at(1, 2, 3))
        }
        "SliceIndexRangeTo" => {
            let to = (Ty::RangeTo { elem: Box::new(USIZE) }, Val::range_to(2));
            let op = elem(&[("mutability", json!("shared"))]);
            returned(op, &[input(), to], bytes(), slice_at(1, 0, 2))
        }
        "SliceGetRange" => returned(
            elem(&[]),
            &[input(), (range(USIZE), Val::range(2, 5))],
            option(bytes()),
            some(slice_at(1, 2, 3)),
        ),
        "SliceLast" => returned(elem(&[]), &[input()], option(u8_ref()), some(ptr(1, 4))),
        "SliceGet" => returned(elem(&[]), &[input(), len(5)], option(u8_ref()), none()),
        "SliceCopyWithin" => {
            let args = [(bytes_mut(), slice_at(1, 0, 6)), (range(USIZE), Val::range(0, 4)), len(2)];
            writes(elem(&[]), &args, Ty::Unit, Val::Unit, 1, &[1, 2, 1, 2, 3, 4, 7, 8])
        }
        "SliceAsRefBytes" => {
            let slot = (reference(SHARED, bytes()), ptr(9, 0));
            returned(no_fields(), &[slot], bytes(), slice_at(1, 2, 4))
        }
        "SliceCopyFromSlice" => {
            let args = [(bytes_mut(), slice_at(1, 0, 3)), (bytes(), slice_at(2, 0, 3))];
            writes(elem(&[]), &args, Ty::Unit, Val::Unit, 1, &[11, 12, 13, 4, 5, 6, 7, 8])
        }
        "SliceSortByKey" => {
            let (got, mem) = slice_sort::sort_on(on.name, U8, &[], 3, &[3, 1, 2]);
            assert_eq!(mem, [alloc(1, MUT, &[1, 2, 3])]);
            Some((got, Returned(Val::Unit)))
        }
        "SliceIsEmpty" => returned(elem(&[]), &[input()], Ty::Bool, Val::Bool(false)),
        "SliceSplitAt" => {
            let op = elem(&[("mutability", json!("shared"))]);
            let halves = pair(slice_at(1, 0, 2), slice_at(1, 2, 3));
            returned(op, &[input(), len(2)], tuple(&[bytes(), bytes()]), halves)
        }
        "SliceFirstChunk" | "SliceLastChunk" => {
            let start = if name == "SliceFirstChunk" { 0 } else { 3 };
            let ret = option(reference(SHARED, array(U8, 2)));
            returned(elem(&[("len", json!(2))]), &[input()], ret, some(ptr(1, start)))
        }
        "SliceAsChunks" | "SliceAsChunksMut" => {
            let m = if name == "SliceAsChunks" { SHARED } else { MUT };
            let ret = tuple(&[reference(m, slice(array(U8, 2))), reference(m, slice(U8))]);
            let input = (reference(m, slice(U8)), slice_at(1, 0, 5));
            let parts = pair(slice_at(1, 0, 2), slice_at(1, 4, 1));
            returned(elem(&[("len", json!(2))]), &[input], ret, parts)
        }
        "ArrayRefTryFromSlice" => {
            let input = (bytes(), slice_at(1, 0, 2));
            let chunk = variant(0, &[ptr(1, 0)]);
            returned(elem(&[("len", json!(2))]), &[input], chunk_result(), chunk)
        }
        "ArrayTryFromSlice" => {
            let error = strukt(153, 0, 0, &[(0, Ty::Unit)]);
            let variants =
                [strukt(151, 3, 0, &[(1, array(U8, 2))]), strukt(152, 3, 0, &[(1, error)])];
            let input = (bytes(), slice_at(1, 0, 2));
            let copy = variant(0, &[u8s(&[1, 2])]);
            returned(elem(&[("len", json!(2))]), &[input], tagged(150, 3, 0, &variants), copy)
        }
        "ArrayEq" => {
            let arrays = [1, 2].map(|id| (reference(SHARED, array(U8, 2)), ptr(id, 0)));
            returned(elem(&[("len", json!(2))]), &arrays, Ty::Bool, Val::Bool(false))
        }
        "SliceAsPtr" | "SliceAsMutPtr" => {
            Some((array_read(on, name == "SliceAsMutPtr"), Returned(Val::Bool(true))))
        }
        // Byte strings.
        "ByteSliceCmp" => {
            let args = [input(), (bytes(), slice_at(2, 0, 3))];
            let less = Val::Ordering(anneal_mir_eval::OrderingVal::Less);
            returned(json!({ "op": "cmp", "by_ref": false }), &args, Ty::Ordering, less)
        }
        "OrderingTest" => {
            let equal = (Ty::Ordering, Val::Ordering(anneal_mir_eval::OrderingVal::Equal));
            returned(json!({ "op": "le" }), &[equal], Ty::Bool, Val::Bool(true))
        }
        // The first byte in memory is 1, which is `Greater`.
        "OrderingEq" => {
            let args = [0, 1].map(|_| (reference(SHARED, Ty::Ordering), ptr(1, 0)));
            returned(json!({ "is_ne": false }), &args, Ty::Bool, Val::Bool(true))
        }
        "ArrayAsSlice" => {
            let chunk = (reference(SHARED, array(U8, 2)), ptr(1, 0));
            returned(no_fields(), &[chunk], bytes(), slice_at(1, 0, 2))
        }
        "VecIndexFull" => {
            let full = (strukt(205, 0, 0, &[]), Val::Tuple(vec![]));
            returned(no_fields(), &[vec_ref(SHARED), full], bytes(), slice_at(4, 0, 3))
        }
        "StrToString" => {
            let text = (reference(SHARED, Ty::Str), slice_at(1, 0, 3));
            returned(no_fields(), &[text], string(), Val::Tuple(vec![copied(3)]))
        }
        "StringAsStr" => {
            let text = (reference(SHARED, string()), ptr(3, 0));
            returned(no_fields(), &[text], reference(SHARED, Ty::Str), slice_at(4, 0, 3))
        }
        "CowAsBytes" => returned(no_fields(), &[cow_ref()], bytes(), slice_at(1, 0, 3)),
        "CowClone" => {
            returned(no_fields(), &[cow_ref()], byte_cow(), variant(0, &[slice_at(1, 0, 3)]))
        }
        "CowFromSlice" => {
            returned(no_fields(), &[input()], byte_cow(), variant(0, &[slice_at(1, 0, 5)]))
        }
        "CowFromVec" => returned(no_fields(), &[(vec_of(U8), VEC)], byte_cow(), variant(1, &[VEC])),
        "CowIdentity" => {
            let value = variant(1, &[VEC]);
            returned(no_fields(), &[(byte_cow(), value.clone())], byte_cow(), value)
        }
        "CowIntoOwned" => {
            let borrowed = (byte_cow(), variant(0, &[slice_at(1, 0, 5)]));
            returned(no_fields(), &[borrowed], vec_of(U8), copied(5))
        }
        "BorrowKey" => {
            let key = reference(SHARED, U64);
            returned(no_fields(), &[(key.clone(), ptr(1, 0))], key, ptr(1, 0))
        }
        "RangeFullBound" => {
            let arg = (reference(SHARED, strukt(224, 0, 0, &[])), ptr(1, 0));
            returned(no_fields(), &[arg], bound(214, 1, reference(SHARED, U64)), variant(2, &[]))
        }
        "RangeKeyBound" => {
            // Allocation 8 contains two initialized, aligned words.
            let range = word_struct(224, 2, &[(0, U64), (1, U64)]);
            let arg = (reference(SHARED, range), ptr(8, 0));
            returned(
                json!({"end": true}),
                &[arg],
                bound(214, 1, reference(SHARED, U64)),
                variant(1, &[ptr(8, words(1))]),
            )
        }
        "BoundAsRef" => {
            let arg = (reference(SHARED, bound(210, 1, USIZE)), ptr(8, 0));
            let limit = variant(0, &[ptr(8, words(1))]);
            returned(no_fields(), &[arg], bound(214, 1, reference(SHARED, USIZE)), limit)
        }
        "Slice::Swap" => {
            let args = [(bytes_mut(), slice_at(1, 0, 5)), len(0), len(4)];
            writes(elem(&[]), &args, Ty::Unit, Val::Unit, 1, &[5, 2, 3, 4, 1, 6, 7, 8])
        }
        "Slice::Reverse" => {
            let args = [(bytes_mut(), slice_at(1, 0, 5))];
            writes(elem(&[]), &args, Ty::Unit, Val::Unit, 1, &[5, 4, 3, 2, 1, 6, 7, 8])
        }
        "Slice::BinarySearch" => {
            let op = json!({ "width": "i8", "signed": false });
            let args = [input(), (u8_ref(), ptr(1, 2))];
            returned(op, &args, library_ops::search_result(), variant(0, &[Val::usize_val(2)]))
        }
        // Values, part by part.
        "Structural::Clone" => {
            let args = [(reference(SHARED, array(U8, 2)), ptr(1, 0))];
            let op = json!({ "ty": array(U8, 2), "copies": true });
            returned(op, &args, array(U8, 2), u8s(&[1, 2]))
        }
        "Structural::Eq" => {
            let op = json!({ "ty": U8, "is_ne": true });
            let args = [(u8_ref(), ptr(1, 0)), (u8_ref(), ptr(1, 1))];
            returned(op, &args, Ty::Bool, Val::Bool(true))
        }
        "Structural::Cmp" => {
            let args = [(u8_ref(), ptr(1, 0)), (u8_ref(), ptr(1, 1))];
            let less = Val::Ordering(anneal_mir_eval::OrderingVal::Less);
            returned(on_ty(), &args, Ty::Ordering, less)
        }
        "ArcServiceRef" => Some(borrow_service(on)),
        "IterChain" => Some(chain_children(on)),
        "DequeLen" | "DequeReserve" | "DequePushFront" | "DequeExtend" => Some(ring(on, name)),
        "BoolThenSome" => returned(
            no_fields(),
            &[(Ty::Bool, Val::Bool(true)), len(7)],
            option(USIZE),
            some(Val::usize_val(7)),
        ),
        "VecIsEmpty" | "VecClearWord" | "VecTakeWord" | "SliceFirstWord" | "SliceReverseWord" => {
            Some(cursors::word_op(on, name, &op_json(name, no_fields())))
        }
        "VecPushPath" => Some(cursors::push_path(on, &op_json(name, no_fields()))),
        "ResultMapSome" => Some(cursors::map_some(on, &op_json(name, no_fields()))),
        "BoundMapBytes" => {
            let input = bound(261, 1, reference(SHARED, vec_of(U8)));
            let output = bound(265, 2, bytes());
            for tag in 0..=1 {
                let arg = (input.clone(), variant(tag, &[ptr(3, 0)]));
                assert_eq!(
                    run(no_fields(), &[arg], &output),
                    Returned(variant(tag, &[slice_at(4, 0, 3)]))
                );
            }
            returned(no_fields(), &[(input, variant(2, &[]))], output, variant(2, &[]))
        }
        "OptionEqWordRef" | "OptionGtWordRef" => {
            let item = option(reference(SHARED, USIZE));
            let mut mem = on.memory();
            for (i, value) in [4, 4, 5].into_iter().enumerate() {
                mem.push(on.holding(i as u64 + 7, &USIZE, &Val::usize_val(value)));
            }
            // Borrow option slots inside the function. A signature
            // containing &Option<&usize> would hide an active loan.
            let by_ref = reference(SHARED, item.clone());
            let locals = [Ty::Bool, item.clone(), item, by_ref.clone(), by_ref];
            let borrow = |dst, src| {
                let place = json!({ "local": src, "projection": [] });
                assign(dst, json!({ "kind": "ref", "mutability": "shared", "place": place }))
            };
            let op = op_json(name, json!({}));
            let blocks = [
                block(&[borrow(3, 1), borrow(4, 2)], core_call(op, &[mv(3), mv(4)], 0, 1)),
                block(&[], json!({ "kind": "ret" })),
            ];
            let prog = program(&[body(2, &locals, &blocks)]);
            let cmp = |a, b| on.run(prog.clone(), &[a, b], &mem).0;
            let a = || some(ptr(7, 0));
            let b = || some(ptr(9, 0));
            let gt = name == "OptionGtWordRef";
            assert_eq!(cmp(a(), b()), Returned(Val::Bool(false)));
            assert_eq!(cmp(b(), a()), Returned(Val::Bool(gt)));
            assert_eq!(cmp(a(), none()), Returned(Val::Bool(gt)));
            assert_eq!(cmp(none(), a()), Returned(Val::Bool(false)));
            assert_eq!(cmp(none(), none()), Returned(Val::Bool(!gt)));
            Some((cmp(a(), some(ptr(8, 0))), Returned(Val::Bool(!gt))))
        }
        "VecExtendMove" => Some(transfer_child(on)),
        "VecIntoIterNext" => Some(next_pair(on)),
        "VecIntoIterRev" | "VecIntoIterNextBack" => Some(drain_path(on)),
        "VecIntoIter" | "SliceMap" | "VecCollectOwned" => Some(collect_keys(on)),
        // Iterators, up to their first item.
        "SliceIter" | "SliceNext" => {
            let iter = iterator(word_struct(160, 2, &[(0, bytes())]));
            let make = [("slice_iter", &[1][..], iter)];
            let got = items_of("slice_next", &u8_ref(), &[input()], &make);
            Some((Returned(got[0].clone()), Returned(ptr(1, 0))))
        }
        "SliceIntoIter" => {
            let iter = iterator(word_struct(160, 2, &[(0, bytes())]));
            let make = [("slice_iter", &[1][..], iter.clone()), ("slice_into_iter", &[2], iter)];
            let got = items_of("slice_next", &u8_ref(), &[input()], &make);
            Some((Returned(got[0].clone()), Returned(ptr(1, 0))))
        }
        "SliceEnumerate" => {
            let iter = iterator(word_struct(160, 2, &[(0, bytes())]));
            let counted = iterator(word_struct(161, 3, &[(0, bytes()), (2, USIZE)]));
            let make = [("slice_iter", &[1][..], iter), ("slice_enumerate", &[2], counted)];
            let item = tuple(&[USIZE, u8_ref()]);
            let got = items_of("slice_next", &item, &[input()], &make);
            Some((Returned(got[1].clone()), Returned(pair(Val::usize_val(1), ptr(1, 1)))))
        }
        "SliceZip" => {
            let iter = iterator(word_struct(160, 2, &[(0, bytes())]));
            let zipped = iterator(word_struct(162, 4, &[(0, bytes()), (2, bytes())]));
            let make = [("slice_iter", &[1][..], iter), ("slice_zip", &[3, 2], zipped)];
            let args = [input(), (bytes(), slice_at(2, 0, 2))];
            let item = tuple(&[u8_ref(), u8_ref()]);
            let got = items_of("slice_next", &item, &args, &make);
            Some((Returned(got[1].clone()), Returned(pair(ptr(1, 1), ptr(2, 1)))))
        }
        "SliceTakeWhile" => Some(take_while(on)),
        "SliceTake" => Some(take_pairs(on)),
        "SliceWindows" => {
            let words = reference(SHARED, slice(USIZE));
            let width = Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false });
            let iter = iterator(word_struct(271, 3, &[(0, words.clone()), (2, width)]));
            let args = [(words.clone(), slice_at(1, 0, 1)), len(1)];
            let make = [("slice_windows", &[1, 2][..], iter)];
            let got = items_of("slice_next", &words, &args, &make);
            Some((Returned(got[0].clone()), Returned(slice_at(1, 0, 1))))
        }
        "SliceChunksExact" => {
            let chunks = iterator(word_struct(163, 3, &[(0, bytes()), (2, USIZE), (3, Ty::Unit)]));
            let make = [("slice_chunks_exact", &[1, 2][..], chunks)];
            let got = items_of("slice_next", &bytes(), &[input(), len(2)], &make);
            Some((Returned(got[1].clone()), Returned(slice_at(1, 2, 2))))
        }
        "Iterator::SizeHint" => {
            let ops = [("next", None), ("size_hint", None)];
            Some((iterators::last_of(on, &ops), iterators::hint(4)))
        }
        "Iterator::SliceNextBack" => {
            Some((iterators::last_of(on, &[("slice_next_back", None)]), Returned(some(ptr(1, 4)))))
        }
        "Iterator::SliceNth" => {
            Some((iterators::last_of(on, &[("slice_nth", Some(2))]), Returned(some(ptr(1, 2)))))
        }
        "Iterator::ArrayIntoIter" | "Iterator::ArrayNext" => {
            let got = iterators::last_of_array(on, &["array_next", "array_next"]);
            Some((got, Returned(some(Val::usize_val(20)))))
        }
        "Iterator::VecIntoIter" | "Iterator::VecNext" => {
            let got = iterators::into_iter(on, (&U8, 1, 0), VEC, 2, &on.memory()).0;
            Some((got, Returned(some(Val::u8(22)))))
        }
        "Iterator::VecDrain" | "Iterator::DrainNext" | "Iterator::DrainDrop" => {
            let (got, kept) = iterators::drain(on, &[1, 2, 3, 4], (1, 3), 1, false);
            assert_eq!(kept, [1, 4]);
            Some((got, Returned(some(Val::u8(2)))))
        }
        "RangeIntoIter" | "RangeNext" => {
            let make = [("range_into_iter", &[1][..], range(USIZE))];
            let args = [(range(USIZE), Val::range(3, 6))];
            let got = items_of("range_next", &USIZE, &args, &make);
            Some((Returned(got[0].clone()), Returned(Val::usize_val(3))))
        }
        "RangeRev" => {
            let make = [("range_rev", &[1][..], word_struct(164, 2, &[(0, range(USIZE))]))];
            let args = [(range(USIZE), Val::range(3, 6))];
            let got = items_of("range_next", &USIZE, &args, &make);
            Some((Returned(got[0].clone()), Returned(Val::usize_val(5))))
        }
        "RangeInclusiveNew" => {
            let closed = word_struct(165, 3, &[(0, USIZE), (1, USIZE), (2, Ty::Bool)]);
            let want = Val::Tuple(vec![Val::usize_val(3), Val::usize_val(6), Val::Bool(false)]);
            returned(no_fields(), &[len(3), len(6)], closed, want)
        }
        // Integers.
        "NumIsMultipleOf" => on_u8(&[byte(12), byte(4)], Ty::Bool, Val::Bool(true)),
        "NumNextMultipleOf" => on_u8(&[byte(13), byte(4)], U8, Val::u8(16)),
        "NumDivCeil" => on_u8(&[byte(13), byte(4)], U8, Val::u8(4)),
        "NumMidpoint" => on_u8(&[byte(250), byte(255)], U8, Val::u8(252)),
        "NumCheckedAdd" => on_u8(&[byte(250), byte(10)], option(U8), none()),
        "NumCheckedMul" => on_u8(&[byte(3), byte(4)], option(U8), some(Val::u8(12))),
        "NumCheckedSub" => on_u8(&[byte(3), byte(4)], option(U8), none()),
        "NumCheckedShl" => on_u8(&[byte(1), bits(3)], option(U8), some(Val::u8(8))),
        "NumSaturatingAdd" => on_u8(&[byte(250), byte(10)], U8, Val::u8(255)),
        "NumSaturatingSub" => on_u8(&[byte(3), byte(4)], U8, Val::u8(0)),
        "NumSaturatingMul" => on_u8(&[byte(100), byte(3)], U8, Val::u8(255)),
        "NumWrappingShl" => on_u8(&[byte(1), bits(9)], U8, Val::u8(2)),
        "NumWrappingShr" => on_u8(&[byte(4), bits(9)], U8, Val::u8(2)),
        "NumRotateLeft" => on_u8(&[byte(0x81), bits(1)], U8, Val::u8(0x03)),
        "NumRotateRight" => on_u8(&[byte(0x81), bits(1)], U8, Val::u8(0xc0)),
        "NumLeadingZeros" => on_u8(&[byte(1)], U32, Val::u32(7)),
        "NumCountOnes" => on_u8(&[byte(7)], U32, Val::u32(3)),
        "NumTrailingZeros" => on_u8(&[byte(8)], U32, Val::u32(3)),
        "NumCountZeros" => on_u8(&[byte(7)], U32, Val::u32(5)),
        "NumSwapBytes" => on_u16(0x3412),
        "NumToBe" | "NumFromBe" => on_u16(on.read_u16([0x12, 0x34])),
        "NumToLe" | "NumFromLe" => on_u16(on.read_u16([0x34, 0x12])),
        "NumReverseBits" => on_u8(&[byte(1)], U8, Val::u8(0x80)),
        "NumNextPowerOfTwo" => on_u8(&[byte(5)], U8, Val::u8(8)),
        "NumIsPowerOfTwo" => on_u8(&[byte(8)], Ty::Bool, Val::Bool(true)),
        "NonZeroGet" => on_u8(&[(non_zero(), Val::u8(7))], U8, Val::u8(7)),
        "NonZeroNew" => on_u8(&[byte(0)], option_enum(170, non_zero()), variant(0, &[])),
        "NonZeroNewUnchecked" => on_u8(&[byte(7)], non_zero(), Val::u8(7)),
        "NumOverflowingAdd" => {
            on_u8(&[byte(250), byte(10)], tuple(&[U8, Ty::Bool]), overflow(4, true))
        }
        "NumOverflowingSub" => {
            on_u8(&[byte(3), byte(4)], tuple(&[U8, Ty::Bool]), overflow(255, true))
        }
        "NumOverflowingMul" => {
            on_u8(&[byte(3), byte(4)], tuple(&[U8, Ty::Bool]), overflow(12, false))
        }
        "CmpMin" => on_u8(&[byte(3), byte(4)], U8, Val::u8(3)),
        "CmpMax" => on_u8(&[byte(3), byte(4)], U8, Val::u8(4)),
        "CmpClamp" => on_u8(&[byte(9), byte(1), byte(5)], U8, Val::u8(5)),
        "UsizeUncheckedSub" => returned(no_fields(), &[len(5), len(3)], USIZE, Val::usize_val(2)),
        "IntToLeBytes" | "IntToNeBytes" | "IntToBeBytes" => {
            let want = match name {
                "IntToLeBytes" => [0x34, 0x12],
                "IntToBeBytes" => [0x12, 0x34],
                _ => on.stored_u16(0x1234),
            };
            let word = [(U16, Val::u16(0x1234))];
            returned(json!({ "int_ty": U16 }), &word, array(U8, 2), u8s(&want))
        }
        "IntFromLeBytes" | "IntFromNeBytes" | "IntFromBeBytes" => {
            let want = match name {
                "IntFromLeBytes" => 0x1234,
                "IntFromBeBytes" => 0x3412,
                _ => on.read_u16([0x34, 0x12]),
            };
            let bytes = [(array(U8, 2), u8s(&[0x34, 0x12]))];
            returned(json!({ "int_ty": U16 }), &bytes, U16, Val::u16(want))
        }
        "IntFrom" => returned(json!({ "src": U8, "dst": U16 }), &[byte(7)], U16, Val::u16(7)),
        "IntTryFrom" => {
            let op = json!({ "src": U16, "dst": U8 });
            returned(op, &[(U16, Val::u16(7))], try_from_result(&U8), variant(0, &[Val::u8(7)]))
        }
        // Whole values in memory.
        "MemReplace" => {
            let args = [(u8_mut(), ptr(1, 0)), byte(99)];
            writes(on_ty(), &args, U8, Val::u8(1), 1, &[99, 2, 3, 4, 5, 6, 7, 8])
        }
        "MemSwap" => {
            let args = [(u8_mut(), ptr(1, 0)), (u8_mut(), ptr(1, 1))];
            writes(on_ty(), &args, Ty::Unit, Val::Unit, 1, &[2, 1, 3, 4, 5, 6, 7, 8])
        }
        "MemSizeOf" => returned(json!({ "ty": U32 }), &[], USIZE, Val::usize_val(4)),
        "MemZeroed" => returned(json!({ "ty": U32 }), &[], U32, Val::u32(0)),
        "MemSizeOfVal" => {
            let words = (reference(SHARED, slice(U16)), slice_at(1, 0, 3));
            returned(json!({ "pointee": slice(U16) }), &[words], USIZE, Val::usize_val(6))
        }
        "MemAlignOfVal" => {
            let object = Ty::DynTrait { trait_id: 9 };
            let arg = (reference(SHARED, object.clone()), Val::DynPtr { ptr: at(1, 0), vtable: 0 });
            returned(json!({ "pointee": object }), &[arg], USIZE, Val::usize_val(1))
        }
        "ManuallyDropNew" => {
            returned(on_ty(), &[byte(7)], manually_drop(), Val::Tuple(vec![Val::u8(7)]))
        }
        "ManuallyDropIntoInner" => {
            let arg = (manually_drop(), Val::Tuple(vec![Val::u8(7)]));
            returned(on_ty(), &[arg], U8, Val::u8(7))
        }
        "ManuallyDropDeref" => {
            let op = json!({ "mutability": "shared", "ty": U8 });
            let arg = (reference(SHARED, manually_drop()), ptr(1, 0));
            returned(op, &[arg], u8_ref(), ptr(1, 0))
        }
        "MaybeUninitUninit" => {
            returned(on_ty(), &[], maybe_uninit(), Val::Bytes(vec![AllocByte::Uninit]))
        }
        "MaybeUninitZeroed" | "MaybeUninitNew" => {
            let (args, byte) =
                if name == "MaybeUninitNew" { (vec![byte(7)], 7) } else { (vec![], 0) };
            let want = Val::Bytes(vec![AllocByte::Init { byte, prov: None }]);
            returned(on_ty(), &args, maybe_uninit(), want)
        }
        "MaybeUninitWrite" => {
            let args = [(reference(MUT, maybe_uninit()), ptr(1, 0)), byte(99)];
            writes(on_ty(), &args, u8_mut(), ptr(1, 0), 1, &[99, 2, 3, 4, 5, 6, 7, 8])
        }
        "MaybeUninitAssumeInit" => {
            let init = Val::Bytes(vec![AllocByte::Init { byte: 7, prov: None }]);
            returned(on_ty(), &[(maybe_uninit(), init)], U8, Val::u8(7))
        }
        "MaybeUninitAssumeInitRead" => {
            let arg = (reference(SHARED, maybe_uninit()), ptr(1, 0));
            returned(on_ty(), &[arg], U8, Val::u8(1))
        }
        "MaybeUninitAssumeInitRef" | "MaybeUninitAssumeInitMut" => {
            let m = if name == "MaybeUninitAssumeInitRef" { SHARED } else { MUT };
            let arg = (reference(m, maybe_uninit()), ptr(1, 0));
            returned(on_ty(), &[arg], reference(m, U8), ptr(1, 0))
        }
        "StrAsBytes" => {
            let text = (reference(SHARED, Ty::Str), slice_at(1, 0, 3));
            returned(no_fields(), &[text], bytes(), slice_at(1, 0, 3))
        }
        "FmtWriteStr" => {
            let ok = strukt(181, 1, 0, &[(1, Ty::Unit)]);
            let err = strukt(182, 1, 0, &[(1, strukt(183, 0, 0, &[]))]);
            let args = [
                (reference(MUT, Ty::FmtFormatter), ptr(2, 0)),
                (reference(SHARED, Ty::Str), slice_at(1, 0, 3)),
            ];
            returned(no_fields(), &args, tagged(180, 1, 0, &[ok, err]), variant(0, &[Val::Unit]))
        }
        "PartialEqNe" => {
            let args = [(u8_ref(), ptr(1, 0)), (u8_ref(), ptr(1, 1))];
            returned(on_ty(), &args, Ty::Bool, Val::Bool(true))
        }
        "RefIntPartialEq" => Some((compare_nested_refs(on), Returned(Val::Bool(true)))),
        "RefIntOrdCmp" => {
            let args = [(u8_ref(), ptr(1, 0)), (u8_ref(), ptr(1, 1))];
            let less = Val::Ordering(anneal_mir_eval::OrderingVal::Less);
            returned(json!({ "int_ty": U8 }), &args, Ty::Ordering, less)
        }
        "UnitPartialEq" => {
            let unit = Val::Ptr(PtrVal { alloc_id: None, ..at(0, 1) });
            let args = [0, 1].map(|_| (reference(SHARED, Ty::Unit), unit.clone()));
            returned(json!({ "is_ne": false }), &args, Ty::Bool, Val::Bool(true))
        }
        "ScalarClone" => returned(on_ty(), &[(u8_ref(), ptr(1, 0))], U8, Val::u8(1)),
        "DefaultVal" => returned(on_ty(), &[], U8, Val::u8(0)),
        "UnsafeCellNew" => returned(on_inner(), &[byte(7)], unsafe_cell(), Val::u8(7)),
        "UnsafeCellIntoInner" => {
            returned(on_inner(), &[(unsafe_cell(), Val::u8(7))], U8, Val::u8(7))
        }
        "UnsafeCellRawGet" => {
            let arg = (raw(SHARED, unsafe_cell()), ptr(1, 0));
            returned(on_inner(), &[arg], raw(MUT, U8), ptr(1, 0))
        }
        "UnsafeCellGetMut" => {
            let arg = (reference(MUT, unsafe_cell()), ptr(1, 0));
            returned(on_inner(), &[arg], u8_mut(), ptr(1, 0))
        }
        "AtomicNew" => returned(on_inner(), &[byte(7)], atomic(), Val::u8(7)),
        "AtomicIntoInner" => returned(on_inner(), &[(atomic(), Val::u8(7))], U8, Val::u8(7)),
        "AtomicGetMut" => {
            let arg = (reference(MUT, atomic()), ptr(1, 0));
            returned(on_inner(), &[arg], u8_mut(), ptr(1, 0))
        }
        "SpinLoop" => returned(no_fields(), &[], Ty::Unit, Val::Unit),
        // Vectors.
        "X86Detect" => returned(json!({ "feature": "avx512f" }), &[], Ty::Bool, Val::Bool(false)),
        "SimdSplat" => {
            let want = lanes(&[5; 4]);
            returned(json!({ "ty": v }), &[(int(IntWidth::I64, true), lane(5))], v.clone(), want)
        }
        "SimdFromArray" | "SimdToArray" => {
            let plain = array(int(IntWidth::I64, true), 4);
            let (from, to) =
                if name == "SimdFromArray" { (plain, v.clone()) } else { (v.clone(), plain) };
            returned(json!({ "ty": v }), &[(from, one.clone())], to, one.clone())
        }
        "X86MulEpu32" | "SimdMul" => on_lanes(|x, y| x * y),
        "SimdAdd" => on_lanes(|x, y| x + y),
        "SimdSub" => on_lanes(|x, y| x - y),
        "SimdDiv" => on_lanes(|x, y| x / y),
        "SimdRem" => on_lanes(|x, y| x % y),
        "SimdShl" => on_lanes(|x, y| x << y),
        "SimdShr" => on_lanes(|x, y| x >> y),
        "SimdAnd" => on_lanes(|x, y| x & y),
        "SimdOr" => on_lanes(|x, y| x | y),
        "SimdXor" => on_lanes(|x, y| x ^ y),
        "SimdEq" | "SimdNe" | "SimdLt" | "SimdLe" | "SimdGt" | "SimdGe" => {
            let holds = |x: u64, y: u64| match name {
                "SimdEq" => x == y,
                "SimdNe" => x != y,
                "SimdLt" => x < y,
                "SimdLe" => x <= y,
                "SimdGt" => x > y,
                _ => x >= y,
            };
            let args = [(v.clone(), one.clone()), (v.clone(), two.clone())];
            let want = [(7, 1), (8, 2), (9, 3), (10, 10)].map(|(x, y)| mask(holds(x, y)));
            returned(json!({ "ty": v }), &args, v.clone(), lanes(&want))
        }
        "X86Set1Epi32" => {
            let dword = (int(IntWidth::I32, true), Val::i32(3));
            returned(json!({ "ty": v }), &[dword], v.clone(), lanes(&[0x0000_0003_0000_0003; 4]))
        }
        "X86SetEpi64" => {
            let args = [4, 3, 2, 1].map(|x| (int(IntWidth::I64, true), lane(x)));
            returned(json!({ "ty": v }), &args, v.clone(), lanes(&[1, 2, 3, 4]))
        }
        "X86SrliEpi64" | "X86SlliEpi64" => {
            let args = [(v.clone(), lanes(&[2, 4, 6, 8]))];
            let want = if name == "X86SrliEpi64" { [1, 2, 3, 4] } else { [4, 8, 12, 16] };
            returned(json!({ "ty": v, "imm": 1 }), &args, v.clone(), lanes(&want))
        }
        "X86ShuffleEpi32" => {
            // `_MM_SHUFFLE(3, 3, 1, 1)` copies the odd dwords down.
            let args = [(v.clone(), lanes(&[0x0000_0002_0000_0001; 4]))];
            let want = lanes(&[0x0000_0002_0000_0002; 4]);
            returned(json!({ "ty": v, "imm": 0b11_11_01_01 }), &args, v.clone(), want)
        }
        _ if name.starts_with("Neon") => neon_witness(name),
        _ if name.starts_with("X86::") => x86_witness(on, name),
        // Pointers.
        "PtrCast" => {
            let arg = (raw(SHARED, U8), ptr(1, 0));
            returned(json!({ "mutability": "shared" }), &[arg], raw(SHARED, U16), ptr(1, 0))
        }
        "PtrAdd" | "PtrWrappingAdd" => moves_to(len(1), 6),
        "PtrSub" | "PtrWrappingSub" => moves_to(len(1), 2),
        "PtrOffset" | "PtrWrappingOffset" => moves_to(signed(-2), 0),
        "PtrByteAdd" | "PtrWrappingByteAdd" => moves_to(len(1), 5),
        "PtrByteSub" | "PtrWrappingByteSub" => moves_to(len(1), 3),
        "PtrByteOffset" | "PtrWrappingByteOffset" => moves_to(signed(-2), 2),
        "PtrIsNull" => returned(pointee(U16), &[half(4)], Ty::Bool, Val::Bool(false)),
        "PtrIsAligned" => returned(pointee(U16), &[half(1)], Ty::Bool, Val::Bool(false)),
        "PtrAlignOffset" => {
            returned(pointee(U16), &[half(1), len(2)], USIZE, Val::usize_val(u64::MAX))
        }
        "PtrNull" => {
            let null = Val::Ptr(PtrVal { alloc_id: None, ..at(0, 0) });
            returned(pointee(U16), &[], raw(SHARED, U16), null)
        }
        "PtrSliceFromRawParts" => {
            let args = [(raw(SHARED, U8), ptr(1, 2)), len(3)];
            let op = elem(&[("mutability", json!("shared"))]);
            returned(op, &args, raw(SHARED, slice(U8)), slice_at(1, 2, 3))
        }
        "PtrReadUnaligned" => {
            let op = json!({ "mutability": "shared", "ty": U16 });
            returned(op, &[half(1)], U16, Val::u16(on.read_u16([2, 3])))
        }
        "PtrRead" => {
            let op = json!({ "mutability": "shared", "ty": U16 });
            returned(op, &[half(2)], U16, Val::u16(on.read_u16([3, 4])))
        }
        "PtrWriteUnaligned" | "PtrWrite" => {
            let [x, y] = on.stored_u16(0x1234);
            let (offset, after) = if name == "PtrWrite" {
                (2, [1, 2, x, y, 5, 6, 7, 8])
            } else {
                (1, [1, x, y, 4, 5, 6, 7, 8])
            };
            let args = [(raw(MUT, U16), ptr(1, offset)), (U16, Val::u16(0x1234))];
            writes(json!({ "ty": U16 }), &args, Ty::Unit, Val::Unit, 1, &after)
        }
        "PtrCopyNonoverlapping" | "PtrCopyFromNonoverlapping" => {
            let (src, dst) = ((raw(SHARED, U8), ptr(2, 0)), (raw(MUT, U8), ptr(1, 1)));
            let (op, args) = if name == "PtrCopyNonoverlapping" {
                (elem(&[("src_mutability", json!("shared"))]), [src, dst, len(2)])
            } else {
                (elem(&[]), [dst, src, len(2)])
            };
            writes(op, &args, Ty::Unit, Val::Unit, 1, &[1, 11, 12, 4, 5, 6, 7, 8])
        }
        "PtrCopy" | "PtrCopyFrom" => {
            let (src, dst) = ((raw(SHARED, U8), ptr(1, 0)), (raw(MUT, U8), ptr(1, 1)));
            let (op, args) = if name == "PtrCopy" {
                (elem(&[("src_mutability", json!("shared"))]), [src, dst, len(3)])
            } else {
                (elem(&[]), [dst, src, len(3)])
            };
            writes(op, &args, Ty::Unit, Val::Unit, 1, &[1, 1, 2, 3, 5, 6, 7, 8])
        }
        "PtrSwap" => {
            let args = [(raw(MUT, U16), ptr(1, 0)), (raw(MUT, U16), ptr(1, 4))];
            let op = json!({ "ty": U16 });
            writes(op, &args, Ty::Unit, Val::Unit, 1, &[5, 6, 3, 4, 1, 2, 7, 8])
        }
        "NonNullNewUnchecked" => {
            let arg = (raw(MUT, U8), ptr(1, 0));
            returned(json!({ "pointee": U8 }), &[arg], raw(MUT, U8), ptr(1, 0))
        }
        // `Option` and `Result`.
        "OptionIsSome" | "OptionIsNone" => {
            let arg = (reference(SHARED, option(U8)), ptr(1, 0));
            returned(on_inner(), &[arg], Ty::Bool, Val::Bool(name == "OptionIsSome"))
        }
        "OptionTake" => {
            let arg = (reference(MUT, option(U8)), ptr(1, 0));
            returned(on_inner(), &[arg], option(U8), some(Val::u8(2)))
        }
        "OptionExpect" => {
            let msg = (reference(SHARED, Ty::Str), slice_at(1, 0, 3));
            returned(on_inner(), &[(option(U8), some(Val::u8(7))), msg], U8, Val::u8(7))
        }
        "OptionFallback" => {
            let args = [(option(USIZE), Val::OptionVal(None))];
            returned(json!({"use_default": true}), &args, USIZE, Val::usize_val(0))
        }
        "OptionUnwrap" => returned(on_inner(), &[(option(U8), some(Val::u8(7)))], U8, Val::u8(7)),
        // The first byte in memory is 1, the tag of `Err`.
        "ResultIsOk" | "ResultIsErr" => {
            let arg = (reference(SHARED, result(190, U8, U8)), ptr(1, 0));
            returned(outcomes(), &[arg], Ty::Bool, Val::Bool(name == "ResultIsErr"))
        }
        "ResultUnwrap" => {
            let op = json!({ "ok_ty": U8, "err_ty": try_from_int_error() });
            returned(op, &[(try_from_result(&U8), variant(0, &[Val::u8(7)]))], U8, Val::u8(7))
        }
        "TryBranchResult" => {
            let op = json!({ "ok": U8, "err": U8 });
            let arg = (result(190, U8, U8), variant(1, &[Val::u8(9)]));
            let broken = variant(1, &[variant(1, &[Val::u8(9)])]);
            returned(op, &[arg], control_flow(193, result_residual()), broken)
        }
        "FromResidualResult" => {
            let op = json!({ "ok": U8, "err": U8 });
            let arg = (result_residual(), variant(1, &[Val::u8(9)]));
            returned(op, &[arg], result(190, U8, U8), variant(1, &[Val::u8(9)]))
        }
        "TryBranchOption" => {
            let arg = (option(U8), some(Val::u8(7)));
            let flow = control_flow(196, option_residual());
            returned(on_inner(), &[arg], flow, variant(0, &[Val::u8(7)]))
        }
        "FromResidualOption" => {
            returned(on_inner(), &[(option_residual(), variant(0, &[]))], option(U8), none())
        }
        // The heap.
        "VecNew" => {
            let empty = PtrVal { alloc_id: None, ..at(0, 1) };
            returned(elem(&[]), &[], vec_of(U8), Val::Vec { ptr: empty, cap: 0, len: 0 })
        }
        "VecWithCapacity" => {
            returned(elem(&[]), &[len(4)], vec_of(U8), Val::Vec { ptr: at(NEW, 0), cap: 4, len: 0 })
        }
        "OptionBorrow" => {
            let ty = tagged(
                234,
                24,
                3,
                &[word_struct(235, 3, &[]), word_struct(236, 3, &[(1, range(USIZE))])],
            );
            let input = (reference(SHARED, ty), ptr(NEW, 0));
            let op = json!({ "mutability": "shared", "inner": range(USIZE) });
            returned(op, &[input], option(reference(SHARED, range(USIZE))), some(ptr(NEW, 8)))
        }
        "OptionOrRange" => {
            let ty = option(reference(SHARED, range(USIZE)));
            let v = some(ptr(NEW, 0));
            returned(no_fields(), &[(ty.clone(), none()), (ty.clone(), v.clone())], ty, v)
        }
        "RangeIsEmpty" => {
            let input = (reference(SHARED, range(USIZE)), ptr(NEW, 0));
            returned(no_fields(), &[input], Ty::Bool, Val::Bool(false))
        }
        "RangeLen" | "RangeClone" => {
            let input = (reference(SHARED, range(USIZE)), ptr(NEW, 0));
            if name == "RangeLen" {
                returned(no_fields(), &[input], USIZE, Val::usize_val(3))
            } else {
                returned(no_fields(), &[input], range(USIZE), Val::range(3, 6))
            }
        }
        "SliceLastMut" => {
            let input = (reference(MUT, slice(range(USIZE))), slice_at(NEW, 0, 1));
            returned(no_fields(), &[input], option(reference(MUT, range(USIZE))), some(ptr(NEW, 0)))
        }
        "VecPop" => {
            let input = (reference(MUT, vec_of(range(USIZE))), ptr(NEW + 1, 0));
            let dst = tagged(
                231,
                24,
                3,
                &[word_struct(232, 3, &[]), word_struct(233, 3, &[(1, range(USIZE))])],
            );
            returned(no_fields(), &[input], dst, variant(1, &[Val::range(3, 6)]))
        }
        "OptionCloneVec" | "OptionVecAsDeref" => {
            let ty = option(vec_of(U8));
            let arg = (reference(SHARED, ty.clone()), ptr(NEW + 1, 0));
            if name == "OptionVecAsDeref" {
                returned(no_fields(), &[arg], option(bytes()), some(slice_at(NEW, 0, 2)))
            } else {
                writes(
                    no_fields(),
                    &[arg],
                    ty,
                    some(Val::Vec { ptr: at(NEW + 2, 0), cap: 2, len: 2 }),
                    NEW + 2,
                    &[51, 52],
                )
            }
        }
        "OptionMapToVec" => {
            let ty = option(bytes());
            let dst = option(vec_of(U8));
            let none = Val::OptionVal(None);
            let absent =
                returned(no_fields(), &[(ty.clone(), none.clone())], dst.clone(), none).unwrap();
            assert_eq!(absent.0, absent.1);
            writes(
                no_fields(),
                &[(ty, some(input().1))],
                dst,
                some(copied(5)),
                NEW,
                &[1, 2, 3, 4, 5],
            )
        }
        "SliceToVecBytes" => {
            writes(no_fields(), &[input()], vec_of(U8), copied(5), NEW, &[1, 2, 3, 4, 5])
        }
        "SliceToVecUsize" => {
            let arg = (reference(SHARED, slice(USIZE)), slice_at(1, 0, 1));
            writes(no_fields(), &[arg], vec_of(USIZE), copied(1), NEW, &[1, 2, 3, 4, 5, 6, 7, 8])
        }
        "VecLen" => returned(no_fields(), &[vec_ref(SHARED)], USIZE, Val::usize_val(3)),
        "VecPush" | "Vec::PushDrop" => {
            let args = [vec_ref(MUT), byte(9)];
            writes(no_fields(), &args, Ty::Unit, Val::Unit, 4, &[21, 22, 23, 9])
        }
        "VecResize" => {
            let args = [vec_ref(MUT), len(4), byte(9)];
            writes(no_fields(), &args, Ty::Unit, Val::Unit, 4, &[21, 22, 23, 9])
        }
        "VecExtendFromSlice" => {
            let args = [vec_ref(MUT), (bytes(), slice_at(1, 0, 1))];
            writes(no_fields(), &args, Ty::Unit, Val::Unit, 4, &[21, 22, 23, 1])
        }
        "VecReserve" => returned(no_fields(), &[vec_ref(MUT), len(1)], Ty::Unit, Val::Unit),
        "VecIndexRange" => returned(
            no_fields(),
            &[vec_ref(SHARED), (range(USIZE), Val::range(1, 3))],
            reference(SHARED, slice(U8)),
            slice_at(4, 1, 2),
        ),
        "VecIndex" | "VecIndexMut" => {
            let m = if name == "VecIndex" { SHARED } else { MUT };
            returned(no_fields(), &[vec_ref(m), len(2)], reference(m, U8), ptr(4, 2))
        }
        "VecDeref" | "VecDerefMut" => {
            let m = if name == "VecDeref" { SHARED } else { MUT };
            returned(no_fields(), &[vec_ref(m)], reference(m, slice(U8)), slice_at(4, 0, 3))
        }
        "Vec::IsEmpty" => returned(no_fields(), &[vec_ref(SHARED)], Ty::Bool, Val::Bool(false)),
        "Vec::Clear" => returned(no_fields(), &[vec_ref(MUT)], Ty::Unit, Val::Unit),
        "Vec::Truncate" => returned(no_fields(), &[vec_ref(MUT), len(1)], Ty::Unit, Val::Unit),
        "Vec::Pop" => returned(no_fields(), &[vec_ref(MUT)], option(U8), some(Val::u8(23))),
        "Vec::Insert" => {
            let args = [vec_ref(MUT), len(1), byte(9)];
            writes(no_fields(), &args, Ty::Unit, Val::Unit, 4, &[21, 9, 22, 23])
        }
        "Vec::Remove" | "Vec::SwapRemove" => {
            returned(no_fields(), &[vec_ref(MUT), len(0)], U8, Val::u8(21))
        }
        "Vec::ExtendVec" => Some(vec_ops::extend_vec_witness(on)),
        "Vec::IndexRange" => {
            let within = (range(USIZE), Val::range(1, 3));
            let op = json!({ "mutability": "shared" });
            returned(op, &[vec_ref(SHARED), within], bytes(), slice_at(4, 1, 2))
        }
        "Vec::FromElem" => {
            let want = Val::Vec { ptr: at(NEW, 0), cap: 2, len: 2 };
            let op = elem(&[("copies", json!(true)), ("zeroes", json!(true))]);
            returned(op, &[byte(9), len(2)], vec_of(U8), want)
        }
        "Vec::FromSlice" => {
            let want = Val::Vec { ptr: at(NEW, 0), cap: 5, len: 5 };
            returned(elem(&[("copies", json!(true))]), &[input()], vec_of(U8), want)
        }
        "Vec::MemTake" => returned(json!({ "ty": vec_of(U8) }), &[vec_ref(MUT)], vec_of(U8), VEC),
        "BtreeSet::New" => {
            let empty = PtrVal { alloc_id: None, ..at(0, 1) };
            let want = Val::Tuple(vec![Val::Vec { ptr: empty, cap: 0, len: 0 }]);
            returned(elem(&[]), &[], vec_ops::set_ty(), want)
        }
        "BtreeSet::Len" => {
            let set = (reference(SHARED, vec_ops::set_ty()), ptr(3, 0));
            returned(elem(&[]), &[set], USIZE, Val::usize_val(3))
        }
        "BtreeSet::Contains" => {
            let set = (reference(SHARED, vec_ops::set_ty()), ptr(3, 0));
            returned(elem(&[]), &[set, (u8_ref(), ptr(1, 0))], Ty::Bool, Val::Bool(false))
        }
        "BtreeSet::Insert" => {
            let set = (reference(MUT, vec_ops::set_ty()), ptr(3, 0));
            let args = [set, byte(9)];
            writes(elem(&[]), &args, Ty::Bool, Val::Bool(true), 4, &[9, 21, 22, 23])
        }
        "BoxFromVec" => {
            let want = Val::BoxPtr { ptr: at(NEW, 0), len: Some(3) };
            returned(no_fields(), &[(vec_of(U8), VEC)], boxed(slice(U8)), want)
        }
        "BoxDeref" | "BoxDerefMut" => {
            let m = if name == "BoxDeref" { SHARED } else { MUT };
            returned(no_fields(), &[box_ref(m)], reference(m, U8), ptr(6, 0))
        }
        "BoxClone" | "BoxNew" => {
            let want = Val::BoxPtr { ptr: at(NEW, 0), len: None };
            let (op, arg) = if name == "BoxNew" {
                (json!({ "pointee": U8 }), byte(7))
            } else {
                (no_fields(), box_ref(SHARED))
            };
            returned(op, &[arg], boxed(U8), want)
        }
        "PanicAbort" => {
            let message = (reference(SHARED, Ty::Str), slice_at(1, 0, 3));
            Some((run(no_fields(), &[message], &Ty::Never), Unwound))
        }
        _ => None,
    }
}

/// Read or write a whole array through the pointer to its first element, the
/// one shape in which references and raw pointers may mix.
fn array_read(on: Target, is_mut: bool) -> Got {
    let m = if is_mut { MUT } else { SHARED };
    let (arr, half) = (reference(m, array(U8, 2)), raw(m, U16));
    let temps = [raw(m, U8), reference(m, slice(U8)), arr.clone()];
    let mut locals = if is_mut { vec![Ty::Unit, arr, U16] } else { vec![U16, arr] };
    let first = locals.len();
    locals.push(half);
    locals.extend(temps);
    if is_mut {
        locals.push(U16);
    }
    let (elem_ptr, whole, reborrow) = (first + 1, first + 2, first + 3);
    let mutability = json!(m);
    let place = json!({ "local": 1, "projection": [{ "kind": "deref" }] });
    let borrow = [
        assign(reborrow, json!({ "kind": "ref", "mutability": mutability, "place": place })),
        assign(
            whole,
            json!({
                "kind": "cast", "cast_kind": "unsize", "operand": mv(reborrow),
                "ty": locals[whole],
            }),
        ),
    ];
    let as_ptr = if is_mut { "slice_as_mut_ptr" } else { "slice_as_ptr" };
    let cast = json!({ "kind": "ptr_cast", "mutability": mutability });
    let access = if is_mut {
        let value = first + 4;
        let write = json!({ "kind": "ptr_write_unaligned", "ty": U16 });
        block(&[assign(value, usage(cp(2)))], core_call(write, &[mv(first), mv(value)], 0, 3))
    } else {
        let read = json!({ "kind": "ptr_read_unaligned", "mutability": "shared", "ty": U16 });
        block(&[], core_call(read, &[mv(first)], 0, 3))
    };
    let blocks = [
        block(&borrow, core_call(json!({ "kind": as_ptr, "elem": U8 }), &[mv(whole)], elem_ptr, 1)),
        block(&[], core_call(cast, &[mv(elem_ptr)], first, 2)),
        access,
        block(&[], json!({ "kind": "ret" })),
    ];
    let mut args = vec![ptr(1, 0)];
    if is_mut {
        args.push(Val::u16(0x0a0b));
    }
    let program = program(&[body(args.len(), &locals, &blocks)]);
    let (got, mem) = on.run(program, &args, &on.memory()[..1]);
    let ok = if is_mut {
        let [x, y] = on.stored_u16(0x0a0b);
        got == Returned(Val::Unit) && mem == [alloc(1, MUT, &[x, y, 3, 4, 5, 6, 7, 8])]
    } else {
        got == Returned(Val::u16(on.read_u16([1, 2])))
    };
    if ok { Returned(Val::Bool(true)) } else { got }
}

/// `&1 != &2`, whose operands are references to references.
fn compare_nested_refs(on: Target) -> Got {
    let inner = reference(SHARED, U8);
    let outer = reference(SHARED, inner.clone());
    let locals = [Ty::Bool, inner.clone(), inner, outer.clone(), outer];
    let borrow = |dst, src| {
        let place = json!({ "local": src, "projection": [] });
        assign(dst, json!({ "kind": "ref", "mutability": "shared", "place": place }))
    };
    let op = json!({ "kind": "ref_int_partial_eq", "int_ty": U8, "is_ne": true });
    let blocks = [
        block(&[borrow(3, 1), borrow(4, 2)], core_call(op, &[mv(3), mv(4)], 0, 1)),
        block(&[], json!({ "kind": "ret" })),
    ];
    let program = program(&[body(2, &locals, &blocks)]);
    on.run(program, &[ptr(1, 0), ptr(1, 1)], &on.memory()[..1]).0
}

fn neon_witness(name: &str) -> Option<(Got, Got)> {
    let u64x2 = vector(IntWidth::I64, 2, 4);
    let kind = wire_name(name);
    let mem = [alloc(1, MUT, &[0; 16])];
    let zeros = Val::Array(vec![Val::u64(0); 2]);
    match name {
        "NeonLd1" => {
            let args = [(raw(SHARED, U64), ptr(1, 0))];
            let op = json!({ "kind": kind, "ty": u64x2 });
            Some((neon::neon_in(&mem, &op, &args, &u64x2).0, Returned(zeros)))
        }
        "NeonSt1" => {
            let args = [(raw(MUT, U64), ptr(1, 0)), (u64x2.clone(), zeros)];
            let op = json!({ "kind": kind, "ty": u64x2 });
            Some((neon::neon_in(&mem, &op, &args, &Ty::Unit).0, Returned(Val::Unit)))
        }
        _ => {
            let (op, args, (ret, want)) =
                neon::cases().into_iter().find(|(op, _, _)| op["kind"] == json!(kind))?;
            Some((neon::neon(&op, &args, &ret), Returned(want)))
        }
    }
}

fn x86_witness(on: Target, name: &str) -> Option<(Got, Got)> {
    let mem = [alloc(1, MUT, &[1, 2, 3, 4])];
    let elem = |mutability| (raw(mutability, int(IntWidth::I8, true)), ptr(1, 0));
    let vector = |first: &[u8]| {
        let mut out = [0; 64];
        out[..first.len()].copy_from_slice(first);
        x86_ops::bytes(&out)
    };
    // Elements 0 and 2.
    let k = x86_ops::mask(0b101);
    let kind = wire_name(name.strip_prefix("X86::")?);
    match &*kind {
        "mm512_maskz_loadu_epi8" => {
            let args = [k, elem(SHARED)];
            let got = call_for(on.name, &mem, &x86_ops::x86(&kind), &args, &x86_ops::ZMM).0;
            Some((got, Returned(vector(&[1, 0, 3]).1)))
        }
        "mm512_mask_storeu_epi8" => {
            let args = [elem(MUT), k, vector(&[7, 8, 9])];
            let (got, after) = call_for(on.name, &mem, &x86_ops::x86(&kind), &args, &Ty::Unit);
            assert_eq!(after, [alloc(1, MUT, &[7, 2, 9, 4])], "memory after `{name}`");
            Some((got, Returned(Val::Unit)))
        }
        _ => {
            let (op, args, (ret, want)) =
                x86_ops::cases().into_iter().find(|(op, _, _)| op["op"]["kind"] == json!(kind))?;
            Some((call_for(on.name, &[], &op, &args, &ret).0, Returned(want)))
        }
    }
}

/// Why the evaluator refuses the core operation `name`.
fn refusal(on: Target, name: &str) -> String {
    let op = op_json(
        name,
        json!({ "inner": U8, "elem": U8, "ty": U8, "use_default": false, "mutability": SHARED }),
    );
    let blocks = [block(&[], core_call(op, &[], 0, 1)), block(&[], json!({ "kind": "ret" }))];
    let program = on.load(program(&[body(0, &[Ty::Unit], &blocks)]));
    let config = EvalConfig::for_program(&program, None).unwrap();
    match eval_body_with_caller_mem(&program, 0, &[], CallerMemory::default(), 10, &config).outcome
    {
        Outcome::Fault(fault) if fault.kind == FaultKind::Unsupported => fault.reason.to_string(),
        other => panic!("`CoreCallOp::{name}` is listed as refused, but: {other:?}"),
    }
}

/// The targets on which the walk runs the core operation `name`.
fn targets_of(name: &str) -> &'static [&'static str] {
    match name {
        "IterChain"
        | "RangeKeyBound"
        | "ArcServiceRef"
        | "VecIntoIter"
        | "VecIntoIterNext"
        | "SliceMap"
        | "SliceTake"
        | "SliceTakeWhile"
        | "VecCollectOwned"
        | "VecIntoIterRev"
        | "VecIntoIterNextBack"
        | "DequeLen"
        | "DequeReserve"
        | "DequePushFront"
        | "DequeExtend"
        | "VecExtendMove"
        | "OptionMapToVec"
        | "OptionBorrow"
        | "RangeIsEmpty"
        | "RangeLen"
        | "RangeClone"
        | "SliceLastMut"
        | "SliceReverseWord"
        | "VecPop"
        | "OptionOrRange"
        | "OptionCloneVec"
        | "OptionVecAsDeref"
        | "SliceToVecUsize" => PTR64_TARGETS,
        _ if name.starts_with("X86") => X86_TARGETS,
        _ if name.starts_with("Neon") => NEON_TARGETS,
        _ if name.starts_with("BtreeSet::") => PTR64_TARGETS,
        _ => TARGETS,
    }
}

#[test]
fn every_target_of_the_capture_schema_has_a_machine_that_the_walk_uses() {
    let Some(schema) = schema() else { return };
    let machines: Vec<_> = TARGETS.iter().map(|name| machine(name)).collect();
    let targets = variants(&schema, "CaptureTarget");
    assert!(targets.iter().any(|(target, _)| *target == "Msp430NoneElf"), "{targets:?}");
    for (target, _) in targets {
        let (_, name) = schema.split_once(&format!("Self::{target} => \"")).unwrap();
        let name = name.split('"').next().unwrap();
        assert!(machines.contains(&machine(name)), "add {name} to `TARGETS`");
    }
}

#[test]
fn x86_operations_need_an_x86_program() {
    on_targets(&[BIG_ENDIAN, ARMV7], |on| {
        for name in ["X86Detect", "X86Set1Epi32", "X86::Bextr2U32"] {
            assert_eq!(op_witness(on, name).unwrap().0, Unsupported, "{name}");
        }
    });
}

#[test]
fn every_core_operation_of_the_capture_schema_runs() {
    let Some(schema) = schema() else { return };
    let ops = operations(&schema, "CoreCallOp");
    assert!(["SliceLen", "ResultUnwrap"].iter().all(|op| ops.iter().any(|o| o == op)), "{ops:?}");
    for name in &ops {
        on_targets(targets_of(name), |on| match (op_witness(on, name), not_in_profile_v2(name)) {
            (Some((got, want)), None) => assert_eq!(got, want, "`CoreCallOp::{name}`"),
            // The evaluator must not blame the arguments.
            (None, Some(reason)) => assert_eq!(refusal(on, name), reason, "`CoreCallOp::{name}`"),
            (Some(_), Some(reason)) => {
                panic!("`CoreCallOp::{name}` has a witness but is listed as: {reason}")
            }
            (None, None) => panic!(
                "capture emits `CoreCallOp::{name}`, for which there is no witness: add its rule \
                 to the evaluator and a run of it to `op_witness`"
            ),
        });
    }
}
