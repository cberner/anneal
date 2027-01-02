// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! References to packed structs and into payload enums, and the static checks
//! that refuse a body before it runs.

use super::*;

pub(super) fn ret() -> Value {
    json!({ "kind": "ret" })
}

pub(super) fn deref() -> Value {
    json!({ "kind": "deref" })
}

pub(super) fn downcast(variant: usize) -> Value {
    json!({ "kind": "downcast", "variant_idx": variant })
}

/// `&` or `&mut` of a place.
pub(super) fn borrow(mutability: &str, local: usize, projection: &[Value]) -> Value {
    let place = json!({ "local": local, "projection": projection });
    json!({ "kind": "ref", "mutability": mutability, "place": place })
}

/// `#[repr(C, packed)] struct P { a: u8, b: u64 }`. A `&P` is valid at any
/// address. The evaluator refuses only the under-aligned field itself, which
/// Lean reads.
#[test]
fn references_to_packed_structs_are_valid() {
    let packed = strukt(80, 9, 0, &[(0, U8), (1, U64)]);
    let by_ref = reference(SHARED, packed.clone());
    let mem = [alloc(1, SHARED, &[8, 1, 0, 0, 0, 0, 0, 0, 0, 0])];
    let one = |ret_ty: &Ty, value: Value, arg: Val| {
        let tys = [ret_ty.clone(), by_ref.clone()];
        run(body(1, &tys, &[block(&[assign(0, value)], ret())]), &[arg], &mem).0
    };
    for offset in [0, 1] {
        let want = Val::u8([8, 1][offset as usize]);
        let read = usage(copy_place(1, &[deref(), field(0, &U8)]));
        assert_eq!(one(&U8, read, ptr(1, offset)), Returned(want));
        assert_eq!(
            one(&by_ref, borrow("shared", 1, &[deref()]), ptr(1, offset)),
            Returned(ptr(1, offset))
        );
    }
    let read = usage(copy_place(1, &[deref(), field(1, &U64)]));
    assert_eq!(one(&U64, read, ptr(1, 0)), Unsupported);
    // One byte short.
    assert_eq!(one(&by_ref, usage(cp(1)), ptr(1, 2)), Undefined(Some(UbClass::EntryInvalidRefArg)));

    let slices = reference(SHARED, slice(packed));
    let same = body(1, &[slices.clone(), slices], &[block(&[assign(0, usage(cp(1)))], ret())]);
    assert_eq!(run(same, &[slice_at(1, 0, 0)], &mem).0, Returned(slice_at(1, 0, 0)));

    // The callee checks its argument again.
    let call = json!({
        "kind": "call", "callee": 1, "args": [cp(1)], "dst": 0, "target": 1, "unwind": "continue",
    });
    let caller = body(1, &[U8, by_ref.clone()], &[block(&[], call), block(&[], ret())]);
    let read = assign(0, usage(copy_place(1, &[deref(), field(0, &U8)])));
    let callee = body(1, &[U8, by_ref.clone()], &[block(&[read], ret())]);
    let got = run_program(&program(&[caller, callee]), &[ptr(1, 0)], &mem).0;
    assert_eq!(got, Returned(Val::u8(8)));
}

/// s390x aligns `u128` to 8 bytes, half its size, and stores its highest byte
/// first. Big-endian aarch64 aligns it to 16 bytes, so there the reference is
/// invalid.
#[test]
fn s390x_loads_u128_at_multiples_of_8() {
    let bytes: Vec<u8> = (0..32).collect();
    let load = |target: &str, offset: usize| {
        let wide = int(IntWidth::I128, false);
        let tys = [wide.clone(), reference(SHARED, wide)];
        let read = assign(0, usage(copy_place(1, &[deref()])));
        let mut program = program(&[body(1, &tys, &[block(&[read], ret())])]);
        program["target"] = json!(target);
        run_program(&program, &[ptr(1, offset as u64)], &[alloc(1, SHARED, &bytes)]).0
    };
    let s390x = "s390x-unknown-linux-gnu";
    for offset in [0, 8, 16] {
        let word = u128::from_be_bytes(bytes[offset..offset + 16].try_into().unwrap());
        assert_eq!(load(s390x, offset), Returned(Val::u128(word)));
    }
    let refused = Undefined(Some(UbClass::EntryInvalidRefArg));
    assert_eq!(load(s390x, 4), refused);
    assert_eq!(load(BIG_ENDIAN, 8), refused);
}

/// `enum E { A, B(bool, X) }` with `A` in the niche of the `bool`.
fn niche_enum(second: &[(u64, Ty)]) -> Ty {
    let mut fields = vec![(0, Ty::Bool)];
    fields.extend_from_slice(second);
    let variants = [strukt(82, 1, 0, &[]), strukt(83, 1, 0, &fields)];
    let mut wire = serde_json::to_value(tagged(81, 1, 0, &variants)).unwrap();
    wire["layout"]["encoding"] =
        json!({ "kind": "niche", "untagged": 1, "first": 0, "last": 0, "start": "2" });
    wire["layout"]["tag_valid_end"] = json!("2");
    ty(wire)
}

/// Lean has no layout for an enum whose untagged variant is uninhabited, so it
/// accepts no reference to one, whatever the bytes. The evaluator reports that
/// as unsupported, because a missing layout may also be its own limit.
#[test]
fn enums_with_an_uninhabited_untagged_variant_have_no_layout() {
    let entered = |shape: Ty, byte| {
        let tys = [Ty::Unit, reference(SHARED, shape)];
        run(body(1, &tys, &[block(&[], ret())]), &[ptr(1, 0)], &[alloc(1, SHARED, &[byte])]).0
    };
    assert_eq!(entered(niche_enum(&[]), 2), Returned(Val::Unit));
    assert_eq!(entered(niche_enum(&[]), 3), Undefined(Some(UbClass::EntryInvalidRefArg)));
    for byte in [0, 2, 3] {
        assert_eq!(entered(niche_enum(&[(1, Ty::Never)]), byte), Unsupported);
    }
}

/// `match r { Q::B(x) => .. }` on a reference to
/// `enum Q { A(u8), B(u64), C([Option<u32>; 2]) }`.
#[test]
fn payloads_are_read_and_borrowed_through_references() {
    let nested = array(option(U32), 2);
    let q = tagged(
        84,
        24,
        3,
        &[
            strukt(85, 24, 3, &[(1, U8)]),
            strukt(86, 24, 3, &[(8, U64)]),
            strukt(87, 24, 3, &[(4, nested.clone())]),
        ],
    );
    let memory = |tag: u8, mutability| {
        let mut bytes = [0; 24];
        (bytes[0], bytes[1], bytes[8]) = (tag, 5, 6);
        // `[None, Some(7)]` at offset 4.
        (bytes[4], bytes[12], bytes[16]) = if tag == 2 { (0, 1, 7) } else { (0, 0, 0) };
        [alloc(1, mutability, &bytes)]
    };
    let one = |tag, mutability: Mutability, ret_ty: &Ty, value: Value| {
        let tys = [ret_ty.clone(), reference(mutability, q.clone())];
        let blocks = [block(&[assign(0, value)], ret())];
        run(body(1, &tys, &blocks), &[ptr(1, 0)], &memory(tag, mutability)).0
    };
    let path = |variant, ty: &Ty| [deref(), downcast(variant), field(0, ty)];

    assert_eq!(one(0, SHARED, &U8, usage(copy_place(1, &path(0, &U8)))), Returned(Val::u8(5)));
    assert_eq!(one(1, SHARED, &U64, usage(copy_place(1, &path(1, &U64)))), Returned(Val::u64(6)));
    let borrowed =
        |tag, m, name: &str| one(tag, m, &reference(m, U64), borrow(name, 1, &path(1, &U64)));
    assert_eq!(borrowed(1, SHARED, "shared"), Returned(ptr(1, 8)));
    assert_eq!(borrowed(1, MUT, "mut"), Returned(ptr(1, 8)));

    // The enum holds another variant.
    assert_eq!(one(0, SHARED, &U64, usage(copy_place(1, &path(1, &U64)))), Unsupported);
    assert_eq!(borrowed(0, SHARED, "shared"), Unsupported);
    assert_eq!(borrowed(0, MUT, "mut"), Unsupported);

    // An `Option` in an array in the payload has a tag of its own.
    let some_at = |i: u64| {
        let elem = json!({
            "kind": "constant_index", "offset": i, "min_length": 2, "from_end": false,
        });
        let [a, b, c] = path(2, &nested);
        usage(copy_place(1, &[a, b, c, elem, downcast(1), field(0, &U32)]))
    };
    assert_eq!(one(2, SHARED, &U32, some_at(1)), Returned(Val::u32(7)));
    assert_eq!(one(2, SHARED, &U32, some_at(0)), Unsupported);
}

/// A write through `&mut` to the payload must not be able to change the
/// variant, so the borrow is refused where the payload overlaps the tag
/// unless each of its values selects the same variant.
#[test]
fn mutable_payload_borrows_keep_the_variant() {
    let q = niche_enum(&[]);
    let borrowed = |shape: &Ty, name: &str, m| {
        let place = [deref(), downcast(1), field(0, &Ty::Bool)];
        let tys = [reference(m, Ty::Bool), reference(m, shape.clone())];
        let blocks = [block(&[assign(0, borrow(name, 1, &place))], ret())];
        run(body(1, &tys, &blocks), &[ptr(1, 0)], &[alloc(1, m, &[1])]).0
    };
    // No `bool` is 2, the niche value that means `A`.
    assert_eq!(borrowed(&q, "mut", MUT), Returned(ptr(1, 0)));

    // With `A` encoded as 1, writing `true` would select it.
    let mut wire = serde_json::to_value(&q).unwrap();
    wire["layout"]["encoding"]["start"] = json!("1");
    assert_eq!(borrowed(&ty(wire), "mut", MUT), Unsupported);
}

/// An empty inner variant can use a niche that no payload uses. Include it
/// in the set of values that could be written through the returned borrow.
#[test]
fn nested_niche_borrows_preserve_both_tags() {
    let inner = niche_enum(&[]);
    let variants = [strukt(85, 1, 0, &[]), strukt(86, 1, 0, &[(0, inner.clone())])];
    let borrowed = |start: &str| {
        let mut wire = serde_json::to_value(tagged(84, 1, 0, &variants)).unwrap();
        wire["layout"]["encoding"] =
            json!({ "kind": "niche", "untagged": 1, "first": 0, "last": 0, "start": start });
        wire["layout"]["tag_valid_end"] = json!("3");
        let place = [deref(), downcast(1), field(0, &inner)];
        let tys = [reference(MUT, inner.clone()), reference(MUT, ty(wire))];
        let blocks = [block(&[assign(0, borrow("mut", 1, &place))], ret())];
        run(body(1, &tys, &blocks), &[ptr(1, 0)], &[alloc(1, MUT, &[1])]).0
    };
    assert_eq!(borrowed("3"), Returned(ptr(1, 0)));
    assert_eq!(borrowed("2"), Unsupported);
}

/// The payload of an `Option<bool>` is the byte that is `2` for `None`, and
/// that of an `Option<()>` comes after the tag. The payload of a `None` has no
/// verdict.
#[test]
fn small_option_payloads_have_a_place() {
    let payload = |ty: &Ty, byte: u8| {
        let place = [deref(), downcast(1), field(0, ty)];
        let tys = [reference(SHARED, ty.clone()), reference(SHARED, option(ty.clone()))];
        let blocks = [block(&[assign(0, borrow("shared", 1, &place))], ret())];
        run(body(1, &tys, &blocks), &[ptr(1, 0)], &[alloc(1, SHARED, &[byte])]).0
    };
    assert_eq!(payload(&Ty::Bool, 0), Returned(ptr(1, 0)));
    assert_eq!(payload(&Ty::Bool, 1), Returned(ptr(1, 0)));
    assert_eq!(payload(&Ty::Bool, 2), Unsupported);
    assert_eq!(payload(&Ty::Unit, 1), Returned(ptr(1, 1)));
    assert_eq!(payload(&Ty::Unit, 0), Unsupported);
}

/// Capture marks the slice iterators of the standard library. A crate's own
/// struct with the same fields is ordinary data, which a `&mut` may refer to.
#[test]
fn mutable_borrows_of_iterator_lookalikes_are_supported() {
    let bytes = reference(SHARED, slice(U8));
    let iter = iterator(strukt(88, 16, 3, &[(0, bytes.clone())]));
    let own = strukt(89, 16, 3, &[(0, bytes.clone())]);
    let own_mut = reference(MUT, own.clone());
    let iter_mut = reference(MUT, iter.clone());
    let item = option(reference(SHARED, U8));
    let advance = |extra: &[Ty]| {
        let mut tys =
            vec![item.clone(), bytes.clone(), iter.clone(), iter_mut.clone(), iter_mut.clone()];
        tys.extend_from_slice(extra);
        let reborrow = [assign(3, borrow("mut", 2, &[])), assign(4, borrow("mut", 3, &[deref()]))];
        let blocks = [
            block(&[], core_call(json!({ "kind": "slice_iter" }), &[mv(1)], 2, 1)),
            block(&reborrow, core_call(json!({ "kind": "slice_next" }), &[mv(4)], 0, 2)),
            block(&[], ret()),
        ];
        run(body(1, &tys, &blocks), &[slice_at(1, 0, 1)], &[alloc(1, SHARED, &[1])]).0
    };
    let first = Returned(some(ptr(1, 0)));
    assert_eq!(advance(&[]), first);
    assert_eq!(advance(std::slice::from_ref(&own)), first);
    for extra in [&own_mut, &tuple(&[own_mut.clone(), U8]), &option(own_mut.clone())] {
        assert_eq!(advance(std::slice::from_ref(extra)), first, "{extra:?}");
    }

    // An iterator, or a reference to one, may be a part of another value.
    let held = [
        &iter,
        &tuple(&[iter.clone(), U8]),
        &tuple(&[iter_mut.clone(), U8]),
        &option(iter_mut.clone()),
    ];
    for extra in held {
        assert_eq!(advance(std::slice::from_ref(extra)), first, "{extra:?}");
    }

    // A body without an iterator operation holds no iterator.
    let idle =
        |extra: &Ty| run(body(0, &[Ty::Unit, extra.clone()], &[block(&[], ret())]), &[], &[]).0;
    assert_eq!(idle(&own), Returned(Val::Unit));
    assert_eq!(idle(&tuple(&[own.clone(), U8])), Returned(Val::Unit));
    for extra in [&own_mut, &tuple(&[own_mut.clone(), U8]), &option(own_mut.clone())] {
        assert_eq!(idle(extra), Returned(Val::Unit), "{extra:?}");
    }
}

/// The pointer that carries the metadata of a slice reference may have no
/// other use, not even one without effect.
#[test]
fn a_metadata_pointer_has_no_other_use() {
    let len_of = |extra: &[Value]| {
        let fake = json!({
            "kind": "fake_address_of", "place": { "local": 1, "projection": [deref()] },
        });
        let len = json!({ "kind": "unary", "op": "ptr_metadata", "operand": cp(2) });
        let mut stmts = vec![assign(2, fake)];
        stmts.extend_from_slice(extra);
        stmts.push(assign(0, len));
        let tys = [USIZE, reference(SHARED, slice(U8)), raw(SHARED, slice(U8))];
        let mem = [alloc(1, SHARED, &[0; 3])];
        run(body(1, &tys, &[block(&stmts, ret())]), &[slice_at(1, 0, 3)], &mem).0
    };
    assert_eq!(len_of(&[]), Returned(Val::usize_val(3)));
    assert_eq!(
        len_of(&[json!({ "kind": "place_mention", "local": 1 })]),
        Returned(Val::usize_val(3))
    );
    assert_eq!(len_of(&[json!({ "kind": "place_mention", "local": 2 })]), Unsupported);
    let mention = json!({ "kind": "place_mention_place", "place": { "local": 2 } });
    assert_eq!(len_of(&[mention]), Unsupported);
}

/// `if cfg!(..) { avx2() }` with a constant `false` guards the call only when
/// the constant is assigned by a plain use, as in Lean.
#[test]
fn a_constant_false_guard_is_a_plain_use() {
    let guarded = |kind: &str| {
        let guard = assign(2, json!({ "kind": kind, "operand": constant(&Ty::Bool, 0) }));
        let switch = json!({
            "kind": "switch_int", "operand": cp(2), "targets": [["0", 2]], "otherwise": 1,
        });
        let call = json!({
            "kind": "call", "callee": 1, "args": [cp(1)], "dst": 0, "target": 3,
            "unwind": "continue",
        });
        let blocks = [
            block(&[guard], switch),
            block(&[], call),
            block(&[assign(0, usage(cp(1)))], json!({ "kind": "goto", "block": 3 })),
            block(&[], ret()),
        ];
        let mut callee = body(1, &[U64, U64], &[block(&[assign(0, usage(cp(1)))], ret())]);
        callee["target_feature"] = json!(["avx2"]);
        let bodies = [body(1, &[U64, U64, Ty::Bool], &blocks), callee];
        run_program(&program(&bodies), &[Val::u64(5)], &[]).0
    };
    assert_eq!(guarded("use"), Returned(Val::u64(5)));
    assert_eq!(guarded("use_retag"), Unsupported);
}

/// Admission walks both closure edges even if this run never enters
/// the block. The second mapper can itself call a restricted function.
#[test]
fn child_chain_checks_the_inserted_mapper_and_its_callees() {
    let check = |inserted: usize, restricted: Option<usize>| {
        let via = json!({
            "kind": "call_via", "callee": 1, "args": [], "dst": 0, "target": 0,
            "via": { "kind": "chain_next", "inserted": inserted }, "unwind": "continue",
        });
        let call = json!({
            "kind": "call", "callee": 3, "args": [], "dst": 0, "target": 1,
            "unwind": "continue",
        });
        let done = block(&[assign(0, usage(constant(&U64, 5)))], ret());
        let leaf = body(0, &[U64], std::slice::from_ref(&done));
        let mut bodies = [
            body(0, &[U64], &[done.clone(), block(&[], via)]),
            leaf.clone(),
            body(0, &[U64], &[block(&[], call), done]),
            leaf,
        ];
        if let Some(id) = restricted {
            bodies[id]["target_feature"] = json!(["avx2"]);
        }
        run_program(&program(&bodies), &[], &[]).0
    };
    assert_eq!(check(2, None), Returned(Val::u64(5)));
    assert_eq!(check(4, None), Unsupported);
    for id in 1..=3 {
        assert_eq!(check(2, Some(id)), Unsupported);
    }
}

fn admits(arity: usize, locals: &[Ty]) -> bool {
    let wire = program(&[body(arity, locals, &[block(&[], ret())])]);
    let program = CaptureInput::from_json_str(&wire.to_string()).unwrap().into_program();
    let config = EvalConfig::profile_v2(anneal_mir_eval::TargetEndian::Little);
    anneal_mir_eval::eval::validate_body_in_program(&program, &program.bodies[0], &config).is_ok()
}

/// Sharing a transaction for a query leaves its mutable root and free
/// queue loans in place. Both entry forms must validate the tracker.
#[test]
fn shared_transactions_keep_the_four_live_loans() {
    use anneal_mir_eval::{MemoryState, memory::refs_valid_in_mem};

    targets::on_each_target(|on| {
        let (txn, _, allocations) = schema_walk::transaction(on);
        let check = |access, allocations| {
            let mem = MemoryState::entry_memory_with_caller(&CallerMemory { allocations }).unwrap();
            refs_valid_in_mem(&mem, on.endian, &reference(access, txn.clone()), &ptr(7, 0))
        };
        for access in [SHARED, MUT] {
            if targets::words(1) != 8 {
                // The private Arc layout has two eight-byte counts.
                assert!(check(access, allocations.clone()).is_err());
                continue;
            }
            check(access, allocations.clone()).unwrap();
            // Without the root, allocator, queue, tracker or backing storage,
            // the model does not follow even an unused lease.
            for id in 1..=6 {
                let mut incomplete = allocations.clone();
                incomplete.retain(|a| a.alloc_id != id);
                assert_eq!(check(access, incomplete).unwrap_err().kind, FaultKind::Unsupported);
            }
        }
    });
}

#[test]
fn transactions_admit_shared_key_queries_only_under_the_declared_loans() {
    let allocator = ty(json!({
        "kind":"opaque_handle","id":100,"size":16,"align_log2":3,"field_offsets":[]
    }));
    let mut arc = strukt(101, 8, 3, &[(0, raw(SHARED, array(U8, 48)))]);
    let Ty::Struct(s) = &mut arc else { unreachable!() };
    s.lean_id = Some((6 << 32) + 102);
    let queue = Ty::Vec { elem: Box::new(USIZE) };
    let marker = strukt(103, 0, 0, &[(0, Ty::Unit)]);
    let txn = |tracker| {
        strukt(
            104,
            32,
            3,
            &[
                (0, reference(MUT, USIZE)),
                (8, reference(SHARED, allocator.clone())),
                (16, reference(MUT, queue.clone())),
                (24, reference(SHARED, tracker)),
                (32, Ty::Unit),
                (32, Ty::Unit),
                (32, marker.clone()),
            ],
        )
    };
    let key = reference(SHARED, slice(U8));
    let lookup = reference(SHARED, key.clone());
    let receiver = reference(MUT, txn(arc.clone()));
    assert!(admits(2, &[Ty::Unit, receiver.clone(), lookup.clone()]));

    // Only a private local can hold the counted range cursor.
    let ranges = reference(SHARED, slice(range(USIZE)));
    let counted = iterator(strukt(316, 24, 3, &[(0, ranges), (16, USIZE)]));
    let borrow = reference(MUT, counted.clone());
    assert!(admits(1, &[Ty::Unit, receiver.clone(), counted.clone(), borrow]));
    assert!(!admits(2, &[Ty::Unit, receiver.clone(), counted.clone()]));
    assert!(!admits(1, &[counted, receiver.clone()]));
    assert!(!admits(2, &[lookup.clone(), receiver.clone(), lookup.clone()]));
    assert!(!admits(2, &[Ty::Unit, receiver.clone(), reference(MUT, key)]));
    assert!(!admits(2, &[Ty::Unit, receiver, reference(SHARED, reference(SHARED, U64))]));
    let Ty::Struct(s) = &mut arc else { unreachable!() };
    s.lean_id = None;
    assert!(!admits(2, &[Ty::Unit, reference(MUT, txn(arc)), lookup]));
}

#[test]
fn reader_and_planner_locals_stay_in_their_signatures() {
    let bytes = reference(SHARED, slice(U8));
    let view = reference(SHARED, strukt(317, 24, 3, &[(0, bytes.clone()), (16, USIZE)]));
    assert!(admits(1, &[USIZE, view.clone()]));
    assert!(!admits(1, &[view.clone(), view.clone()]));
    // A different second field is ordinary reference data. It may be
    // borrowed as a parameter, but this borrow still cannot escape.
    let data = reference(SHARED, strukt(317, 24, 3, &[(0, bytes), (16, Ty::Bool)]));
    assert!(admits(1, &[USIZE, data.clone()]));
    assert!(!admits(1, &[data.clone(), data]));

    let mut pair = strukt(
        318,
        32,
        3,
        &[(0, reference(SHARED, slice(U8))), (16, reference(SHARED, slice(U8)))],
    );
    let Ty::Struct(s) = &mut pair else { unreachable!() };
    s.lean_id = Some((7 << 32) + 318);
    let env = strukt(319, 0, 0, &[]);
    let map = iterator(strukt(320, 16, 3, &[(0, reference(SHARED, slice(pair))), (16, env)]));
    let result = Ty::Vec { elem: Box::new(range(USIZE)) };
    let mut plan = [result, map, option(USIZE), option(USIZE), USIZE];
    assert!(admits(4, &plan));
    assert!(!admits(3, &plan));
    plan[3] = view;
    assert!(!admits(4, &plan));
}

/// The rows of `refute_step_v2_assign_moved`, a theorem of the Lean guards:
/// `rustc` copies a moved pointer to mention a place behind it, so there is no
/// verdict about the copy. A copy of anything else from a place without a value
/// is undefined behavior.
#[test]
fn a_copy_of_a_moved_pointer_has_no_verdict() {
    let held = reference(MUT, U8);
    let outer = reference(MUT, held.clone());
    let copied = |ty: &Ty, dst: &Ty, projs: &[Value]| {
        let stmts = [assign(2, usage(copy_place(1, projs))), assign(0, usage(constant(&U8, 7)))];
        let tys = [U8, ty.clone(), dst.clone()];
        run(body(0, &tys, &[block(&stmts, ret())]), &[], &[]).0
    };
    assert_eq!(copied(&held, &held, &[]), Unsupported);
    assert_eq!(copied(&outer, &held, &[deref()]), Unsupported);
    assert_eq!(copied(&tuple(&[held.clone(), U8]), &held, &[field(0, &held)]), Unsupported);
    assert_eq!(copied(&U8, &U8, &[]), Undefined(Some(UbClass::UninitLocalRead)));
}

/// A mention evaluates a place and reads nothing from it. So a place that only
/// cannot be read has no verdict, and an offset or a pointer that Rust does
/// check is undefined behavior.
#[test]
fn a_mention_is_undefined_only_if_its_place_is() {
    let index = |offset: u64| {
        json!({
            "kind": "constant_index", "offset": offset, "min_length": offset + 1, "from_end": false,
        })
    };
    let mention = |pointee: &Ty, proj: &[Value], args: &[Val], mem: &[Allocation]| {
        let mut projection = vec![deref()];
        projection.extend_from_slice(proj);
        let place = json!({ "local": 1, "projection": projection });
        let stmts = [
            json!({ "kind": "place_mention_place", "place": place }),
            assign(0, usage(constant(&U8, 7))),
        ];
        let tys = [U8, raw(SHARED, pointee.clone())];
        run(body(args.len(), &tys, &[block(&stmts, ret())]), args, mem).0
    };
    let returned = Returned(Val::u8(7));
    let out_of_bounds = Undefined(Some(UbClass::PtrOffsetOverflowOrOob));
    let mem = [alloc(1, SHARED, &[1, 3])];
    let null = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize });

    // No `bool` is 3.
    assert_eq!(mention(&Ty::Bool, &[], &[ptr(1, 0)], &mem), returned);
    assert_eq!(mention(&Ty::Bool, &[], &[ptr(1, 1)], &mem), Unsupported);
    assert_eq!(mention(&U8, &[], std::slice::from_ref(&null), &mem), Unsupported);
    assert_eq!(mention(&U8, &[], &[ptr(1, 2)], &mem), Unsupported);
    assert_eq!(mention(&U8, &[], &[ptr(2, 0)], &mem), Unsupported);
    // The pointer has no value, as after a move.
    assert_eq!(mention(&U8, &[], &[], &mem), Unsupported);

    // The third element starts where the allocation ends.
    let wide = array(U8, 4);
    for (offset, want) in [(1, &returned), (2, &Unsupported), (3, &out_of_bounds)] {
        assert_eq!(&mention(&wide, &[index(offset)], &[ptr(1, 0)], &mem), want, "{offset}");
        let of_slice = mention(&slice(U8), &[index(offset)], &[slice_at(1, 0, 4)], &mem);
        assert_eq!(&of_slice, want, "{offset} of a slice");
    }
    assert_eq!(mention(&wide, &[index(1)], std::slice::from_ref(&null), &mem), out_of_bounds);
    assert_eq!(mention(&wide, &[index(0)], &[null], &mem), Unsupported);
    let past_the_len = mention(&slice(U8), &[index(1)], &[slice_at(1, 0, 1)], &mem);
    assert_eq!(past_the_len, Undefined(Some(UbClass::OutOfBoundsMemoryAccess)));

    // A subslice moves the element.
    let rest = json!({ "kind": "subslice", "from": 1, "to": 0, "from_end": true });
    for (offset, want) in [(0, &returned), (1, &Unsupported), (2, &out_of_bounds)] {
        let projs = [rest.clone(), index(offset)];
        let got = mention(&slice(U8), &projs, &[slice_at(1, 0, 4)], &mem);
        assert_eq!(&got, want, "{offset} of a subslice");
    }
}
