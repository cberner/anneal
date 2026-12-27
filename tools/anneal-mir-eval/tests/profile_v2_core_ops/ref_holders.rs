// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! References to places that hold references: `&StructWithRef`, `&mut &T`, and
//! `Option<&T>` as a field.

use anneal_mir_eval::{
    MemoryState, TargetEndian, TargetLayout, decode_val, encode_val, layout_of_ty, ref_valid_in_mem,
};

use super::{
    references_and_admission::*,
    targets::{Target, on_each_target, word_struct, words},
    *,
};

/// Memory of a target. A word is as wide as its pointers.
impl Target {
    fn stored_word(self, val: u64, prov: Option<u64>) -> Vec<AllocByte> {
        let mut bytes = val.to_le_bytes()[..words(1) as usize].to_vec();
        if self.endian == TargetEndian::Big {
            bytes.reverse();
        }
        bytes.into_iter().map(|byte| AllocByte::Init { byte, prov }).collect()
    }

    fn word(self, val: u64) -> Vec<AllocByte> {
        self.stored_word(val, None)
    }

    /// A pointer to word `at.1` of allocation `at.0`.
    fn pointer(self, at: (u64, u64)) -> Vec<AllocByte> {
        self.stored_word(words(at.1), Some(at.0))
    }

    /// Run a body for this target.
    fn call(self, body: Value, args: &[Val], mem: &[Allocation]) -> (Got, Vec<Allocation>) {
        self.run(program_for(self.name, body), args, mem)
    }
}

fn uninit_word() -> Vec<AllocByte> {
    vec![AllocByte::Uninit; words(1) as usize]
}

fn memory(alloc_id: u64, mutability: Mutability, stored: &[Vec<AllocByte>]) -> Allocation {
    let align_log2 = TargetLayout::current().pointer_align_log2;
    Allocation { alloc_id, align_log2, mutability, bytes: stored.concat(), live: true }
}

/// A pointer to word `index` of allocation `id`.
fn word_ptr(id: u64, index: u64) -> Val {
    ptr(id, words(index))
}

/// `struct Cursor<'a> { data: Option<&'a [usize]>, at: usize }`.
fn cursor_ty() -> Ty {
    word_struct(120, 3, &[(0, option(reference(SHARED, slice(USIZE)))), (2, USIZE)])
}

const EXPIRED: Got = Undefined(Some(UbClass::EntryInvalidRefArg));

#[test]
fn an_option_of_a_reference_uses_the_null_niche() {
    on_each_target(|on| {
        let round_trip = |ty: &Ty, val: Val, want: Vec<AllocByte>| {
            let (size, align) = (want.len() as u64, TargetLayout::current().pointer_align_log2);
            assert_eq!(layout_of_ty(ty, true).map(|l| (l.size, l.align_log2)), Some((size, align)));
            assert_eq!(encode_val(on.endian, ty, &val, true).unwrap(), want);
            assert_eq!(decode_val(on.endian, ty, &want, true).unwrap(), Some(val));
        };
        let thin = option(reference(MUT, U64));
        let wide = option(reference(SHARED, slice(U64)));
        let slice_ref = some(slice_at(7, words(1), 2));
        round_trip(&thin, some(word_ptr(7, 1)), on.pointer((7, 1)));
        round_trip(&thin, none(), on.word(0));
        round_trip(&wide, slice_ref, [on.pointer((7, 1)), on.word(2)].concat());
        // `None` says nothing about the length.
        round_trip(&wide, none(), [on.word(0), uninit_word()].concat());
        let zeroed = [on.word(0), on.word(0)].concat();
        assert_eq!(decode_val(on.endian, &wide, &zeroed, true).unwrap(), Some(none()));

        // A null reference is the niche, so it is never the payload of `Some`.
        let null = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize });
        assert!(encode_val(on.endian, &thin, &some(null), true).is_err());
        let nested = option(reference(SHARED, reference(SHARED, U64)));
        assert_eq!(layout_of_ty(&nested, true), None);
    });
}

/// An `Option<&T>` may also be a payload enum. `unwrap` runs on either form.
/// The contract of `take` covers no references, for which the library's body
/// runs.
#[test]
fn an_option_of_a_reference_may_be_a_payload_enum() {
    let inner = reference(SHARED, U8);
    let some_ty = strukt(131, 16, 3, &[(8, inner.clone())]);
    let shape = tagged(130, 16, 3, &[strukt(132, 16, 3, &[]), some_ty]);
    let val = |variant, fields| Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields)) };
    let (some, none) = (val(1, vec![ptr(1, 0)]), val(0, vec![]));
    let op = |kind: &str| json!({ "kind": kind, "inner": inner });
    let mem = |val: &Val| {
        let bytes = encode_val(TargetEndian::Little, &shape, val, true).unwrap();
        [alloc(1, SHARED, &[7]), Allocation { align_log2: 3, bytes, ..alloc(2, MUT, &[]) }]
    };
    let unwrap = |val: &Val| {
        call_in(&mem(val), op("option_unwrap"), &[(shape.clone(), val.clone())], &inner)
    };
    assert_eq!(unwrap(&some).0, Returned(ptr(1, 0)));
    assert_eq!(unwrap(&none).0, Unwound);
    let args = [(reference(MUT, shape.clone()), ptr(2, 0))];
    assert_eq!(call_in(&mem(&some), op("option_take"), &args, &shape).0, Unsupported);
}

#[test]
fn a_method_reads_through_the_references_of_self() {
    on_each_target(|on| {
        let ty = cursor_ty();
        let own = reference(SHARED, ty.clone());
        let data_ty = reference(SHARED, slice(USIZE));
        let stored = memory(1, SHARED, &[on.word(5), on.word(6)]);
        let run_on = |fields: &[Vec<AllocByte>], tys: &[Ty], blocks: &[Value]| {
            let mem = [stored.clone(), memory(2, SHARED, fields)];
            on.call(body(1, tys, blocks), &[ptr(2, 0)], &mem).0
        };
        let some_data = [on.pointer((1, 0)), on.word(2), on.word(1)];
        let no_data = [on.word(0), uninit_word(), on.word(0)];

        // self.data.is_some()
        let data = option(data_ty.clone());
        let inner = serde_json::to_value(&data_ty).unwrap();
        let is_some = [
            block(
                &[assign(2, borrow("shared", 1, &[deref(), field(0, &data)]))],
                core_call(json!({ "kind": "option_is_some", "inner": inner }), &[cp(2)], 0, 1),
            ),
            block(&[], ret()),
        ];
        let tys = [Ty::Bool, own.clone(), reference(SHARED, data.clone())];
        assert_eq!(run_on(&some_data, &tys, &is_some), Returned(Val::Bool(true)));
        assert_eq!(run_on(&no_data, &tys, &is_some), Returned(Val::Bool(false)));

        // match self.data { Some(data) => data[1], .. }
        let payload = [deref(), field(0, &data), downcast(1), field(0, &data_ty)];
        let read = [block(
            &[
                assign(2, usage(copy_place(1, &payload))),
                assign(3, usage(constant(&USIZE, 1))),
                assign(0, usage(copy_place(2, &[deref(), json!({ "kind": "index", "local": 3 })]))),
            ],
            ret(),
        )];
        let tys = [USIZE, own.clone(), data_ty, USIZE];
        assert_eq!(run_on(&some_data, &tys, &read), Returned(Val::usize_val(6)));
        assert_eq!(run_on(&no_data, &tys, &read), Unsupported);

        // A valid `&self` holds a valid slice.
        let nothing = [block(&[], ret())];
        let tys = [Ty::Unit, own];
        let misaligned = on.stored_word(1, Some(1));
        for data in [on.pointer((1, 1)), misaligned, on.pointer((9, 0))] {
            let got = run_on(&[data.clone(), on.word(2), on.word(0)], &tys, &nothing);
            assert_eq!(got, EXPIRED, "{data:?}");
        }
        let uninit_len = [on.pointer((1, 0)), uninit_word(), on.word(0)];
        assert_eq!(run_on(&uninit_len, &tys, &nothing), EXPIRED);
    });
}

#[test]
fn a_mutable_reference_is_unique_with_everything_it_reaches() {
    on_each_target(|on| {
        let slot = reference(MUT, USIZE);
        let nothing = [block(&[], ret())];
        let two = |mutability| memory(1, mutability, &[on.word(5), on.word(6)]);
        let holder = |id, target| memory(id, MUT, &[on.pointer(target)]);
        let both = |tys: [Ty; 2], mem: &[Allocation], args: [Val; 2]| {
            let [a, b] = tys;
            on.call(body(2, &[Ty::Unit, a, b], &nothing), &args, mem).0
        };
        let nested = |outer| reference(outer, slot.clone());
        let mem = [two(MUT), holder(2, (1, 0)), holder(3, (1, 0)), holder(4, (1, 1))];

        // f(a: &mut &mut usize, b: &mut &mut usize)
        let tys = || [nested(MUT), nested(MUT)];
        assert_eq!(both(tys(), &mem, [ptr(2, 0), ptr(4, 0)]), Returned(Val::Unit));
        assert_eq!(both(tys(), &mem, [ptr(2, 0), ptr(3, 0)]), EXPIRED);
        // f(a: &mut &mut usize, b: &mut usize)
        let tys = || [nested(MUT), slot.clone()];
        assert_eq!(both(tys(), &mem, [ptr(2, 0), word_ptr(1, 1)]), Returned(Val::Unit));
        assert_eq!(both(tys(), &mem, [ptr(2, 0), ptr(1, 0)]), EXPIRED);
        // The check does not look into a cell, so no argument has a reference
        // in one.
        let cell = |inner| Ty::UnsafeCell { inner: Box::new(inner) };
        let tys = || [cell(nested(MUT)), USIZE];
        assert_eq!(both(tys(), &mem, [ptr(2, 0), Val::usize_val(0)]), Unsupported);
        let tys = || [cell(USIZE), USIZE];
        let words = [Val::usize_val(0), Val::usize_val(0)];
        assert_eq!(both(tys(), &mem, words), Returned(Val::Unit));
        // Behind a shared reference, the same `&mut usize` may be seen twice.
        assert_eq!(
            both([nested(SHARED), nested(SHARED)], &mem, [ptr(2, 0), ptr(3, 0)]),
            Returned(Val::Unit)
        );

        // The mutability of each reference is that of what it points to.
        let mem = [two(SHARED), holder(2, (1, 0)), holder(3, (1, 1))];
        let tys = || [nested(MUT), nested(MUT)];
        assert_eq!(both(tys(), &mem, [ptr(2, 0), ptr(3, 0)]), EXPIRED);
        let frozen = Allocation { mutability: SHARED, ..holder(2, (1, 0)) };
        let shared_slot = reference(MUT, reference(SHARED, USIZE));
        let one = |slot: Allocation| {
            let tys = [Ty::Unit, shared_slot.clone()];
            on.call(body(1, &tys, &nothing), &[ptr(2, 0)], &[two(SHARED), slot]).0
        };
        assert_eq!(one(holder(2, (1, 0))), Returned(Val::Unit));
        assert_eq!(one(frozen), EXPIRED);
    });
}

/// A call passes on a reference that was valid when it was made. Then a step
/// made the reference that is stored behind it dangle, which Miri does not
/// mind. The model has no verdict, except that an `&&[u8]` as the only argument
/// is as undefined as a new borrow would be.
#[test]
fn a_call_has_no_verdict_about_a_dangling_stored_reference() {
    on_each_target(|on| {
        // let r = &*slot; { let a = [7]; *slot = &a; } f(r, ..); *slot = old;
        let call = |elem: Ty, more: &[Ty]| {
            let part = reference(SHARED, slice(elem.clone()));
            let array = Ty::Array { elem: Box::new(elem.clone()), len: 1 };
            let own = reference(SHARED, array.clone());
            let outer = reference(SHARED, part.clone());
            let slot = reference(MUT, part.clone());
            let tys = [Ty::Unit, slot, outer.clone(), part.clone(), array, own, part.clone()];
            let repeat = json!({
                "kind": "repeat", "elem_ty": elem, "operand": constant(&elem, 7), "count": 1,
            });
            let unsize =
                json!({ "kind": "cast", "cast_kind": "unsize", "operand": cp(5), "ty": part });
            let store = |src| {
                json!({
                    "kind": "assign_place",
                    "place": { "local": 1, "projection": [deref()] },
                    "value": usage(cp(src)),
                })
            };
            let stmts = [
                assign(3, usage(copy_place(1, &[deref()]))),
                assign(2, borrow("shared", 1, &[deref()])),
                json!({ "kind": "storage_live", "local": 4 }),
                assign(4, repeat),
                assign(5, borrow("shared", 4, &[])),
                assign(6, unsize),
                store(6),
                json!({ "kind": "storage_dead", "local": 4 }),
            ];
            let args: Vec<_> = [cp(2)].into_iter().chain(more.iter().map(|_| cp(3))).collect();
            let call = json!({
                "kind": "call", "callee": 1, "args": args, "dst": 0, "target": 1,
                "unwind": "continue",
            });
            let caller = body(1, &tys, &[block(&stmts, call), block(&[store(3)], ret())]);
            let params: Vec<_> = [Ty::Unit, outer].iter().chain(more).cloned().collect();
            let callee = body(1 + more.len(), &params, &[block(&[], ret())]);
            let mem = [
                memory(1, SHARED, &[on.word(5)]),
                memory(2, MUT, &[on.pointer((1, 0)), on.word(1)]),
            ];
            on.run(program(&[caller, callee]), &[ptr(2, 0)], &mem).0
        };
        let bytes = reference(SHARED, slice(U8));
        assert!(matches!(call(U8, &[]), Undefined(_)));
        assert_eq!(call(U8, &[bytes]), Unsupported);
        assert_eq!(call(USIZE, &[]), Unsupported);
    });
}

/// Range::len can take a shared reference to a mutable range reference.
/// Both the slot and the range it points to must be initialized.
#[test]
fn a_forwarded_range_checks_the_slot_and_both_endpoints() {
    on_each_target(|on| {
        let mem = MemoryState::new(
            6,
            vec![
                memory(1, MUT, &[on.word(3), on.word(6)]),
                memory(2, SHARED, &[on.pointer((1, 0))]),
                memory(3, SHARED, &[uninit_word()]),
                memory(4, MUT, &[on.word(3), uninit_word()]),
                memory(5, SHARED, &[on.pointer((4, 0))]),
            ],
        );
        let slot = reference(MUT, range(USIZE));
        let check = |id| ref_valid_in_mem(&mem, on.endian, SHARED, &slot, &ptr(id, 0));
        assert_eq!(check(2), Ok(()));
        for id in [3, 5] {
            let err = check(id).unwrap_err();
            assert_eq!(err.kind, FaultKind::Undefined);
            assert_eq!(err.ub_class, Some(UbClass::RefPointeeUninitOrInvalid));
        }
    });
}

/// A reference that points to no place of its type is undefined behavior. If
/// only a reference that is stored there is not valid, Miri does not mind, so
/// the check is unsupported. So is a `&mut` to such a place in immutable
/// memory.
#[test]
fn the_check_of_a_reference_tells_its_own_fault_from_a_stored_one() {
    on_each_target(|on| {
        let slot = reference(MUT, USIZE);
        let place = strukt(211, words(1), TargetLayout::current().pointer_align_log2, &[(0, slot)]);
        let holder = |id, target| memory(id, MUT, &[on.pointer(target)]);
        let places = vec![
            memory(1, MUT, &[on.word(5)]),
            holder(2, (1, 0)),
            holder(3, (9, 0)),
            holder(4, (1, 1)),
            memory(5, SHARED, &[on.pointer((1, 0))]),
        ];
        let mem = MemoryState::new(10, places);
        let check = |mutability, at: Val| {
            let checked = ref_valid_in_mem(&mem, on.endian, mutability, &place, &at);
            checked.map_err(|fault| fault.kind)
        };
        for mutability in [SHARED, MUT] {
            assert_eq!(check(mutability, ptr(2, 0)), Ok(()));
            assert_eq!(check(mutability, ptr(9, 0)), Err(FaultKind::Undefined));
            assert_eq!(check(mutability, word_ptr(2, 1)), Err(FaultKind::Undefined));
            assert_eq!(check(mutability, ptr(3, 0)), Err(FaultKind::Unsupported));
            assert_eq!(check(mutability, ptr(4, 0)), Err(FaultKind::Unsupported));
        }
        assert_eq!(check(SHARED, ptr(5, 0)), Ok(()));
        assert_eq!(check(MUT, ptr(5, 0)), Err(FaultKind::Unsupported));
    });
}

/// The arguments of `fn f(iter: &mut Iter<'_, usize>, other: &usize)`, or of
/// `f` with `IterMut` or `&mut usize`, may not share an element that one of
/// them can write. `f` returns `iter.next()`, which counts the slice of the
/// iterator once.
#[test]
fn an_iterator_is_unique_with_its_slices() {
    on_each_target(|on| {
        let step = |outer, inner, other, index| {
            let iter = iterator(word_struct(121, 2, &[(0, reference(inner, slice(USIZE)))]));
            let item = option(reference(inner, USIZE));
            let tys = [item, reference(outer, iter), reference(other, USIZE)];
            let next = core_call(json!({ "kind": "slice_next" }), &[mv(1)], 0, 1);
            // The iterator has the first two of three elements left.
            let mem = [
                memory(1, MUT, &[on.word(5), on.word(6), on.word(7)]),
                memory(2, MUT, &[on.pointer((1, 0)), on.word(2)]),
            ];
            let blocks = [block(&[], next), block(&[], ret())];
            on.call(body(2, &tys, &blocks), &[ptr(2, 0), word_ptr(1, index)], &mem).0
        };
        let first = || Returned(some(ptr(1, 0)));
        assert_eq!(step(MUT, MUT, MUT, 2), first());
        assert_eq!(step(MUT, SHARED, SHARED, 1), first());
        for (inner, other) in [(MUT, MUT), (MUT, SHARED), (SHARED, MUT)] {
            assert_eq!(step(MUT, inner, other, 1), EXPIRED);
        }
        // Nothing is written through `&IterMut`, which has no `next`.
        assert_eq!(step(SHARED, MUT, SHARED, 1), Unsupported);
        assert_eq!(step(SHARED, MUT, MUT, 1), EXPIRED);
    });
}

/// The slice that the iterator of an argument has left is valid, even if the
/// function takes no step: `fn f(iter: &mut Iter<'_, usize>) {}`, or `f` with
/// `(&mut Iter<'_, usize>,)`, or an array of a struct with the field, for which
/// only this model follows the reference.
#[test]
fn the_slices_of_an_iterator_argument_are_valid() {
    on_each_target(|on| {
        let iter = iterator(word_struct(121, 2, &[(0, reference(SHARED, slice(USIZE)))]));
        let next = core_call(json!({ "kind": "slice_next" }), &[mv(3)], 2, 2);
        let call = |ty: &Ty, arg: Val, len| {
            let step = option(reference(SHARED, USIZE));
            let tys = [Ty::Unit, ty.clone(), step, reference(MUT, iter.clone())];
            // Block 1, which no run enters, makes `iter` a slice iterator.
            let blocks = [block(&[], ret()), block(&[], next.clone()), block(&[], ret())];
            let mem = [
                memory(1, MUT, &[on.word(5), on.word(6)]),
                memory(2, MUT, &[on.pointer((1, 0)), on.word(len)]),
            ];
            on.call(body(1, &tys, &blocks), &[arg], &mem).0
        };
        let direct = reference(MUT, iter.clone());
        let held = tuple(std::slice::from_ref(&direct));
        let elem = word_struct(122, 1, &[(0, direct.clone())]);
        for (ty, arg) in [
            (&direct, ptr(2, 0)),
            (&held, Val::Tuple(vec![ptr(2, 0)])),
            (&array(elem, 1), Val::Array(vec![Val::Tuple(vec![ptr(2, 0)])])),
        ] {
            assert_eq!(call(ty, arg.clone(), 2), Returned(Val::Unit), "{ty:?}");
            assert_eq!(call(ty, arg, 3), EXPIRED, "{ty:?}");
        }
    });
}

/// `if let Some(iter) = opt { iter.next() }` for an `&mut Option<Iter<'_, u8>>`
/// as `opt`, where a data pointer of zero stands for `None`. No slice has one,
/// so no write through `iter` makes `opt` a `None`.
#[test]
fn a_step_of_an_iterator_in_an_option_keeps_the_variant() {
    on_each_target(|on| {
        let layout = TargetLayout::current();
        let iter = iterator(word_struct(123, 2, &[(0, reference(SHARED, slice(U8)))]));
        let variants = [word_struct(125, 2, &[]), word_struct(126, 2, &[(0, iter.clone())])];
        let opt = tagged(124, words(2), layout.pointer_align_log2, &variants);
        let mut opt = serde_json::to_value(opt).unwrap();
        opt["layout"]["tag"] = json!({ "width": "isize", "signed": false });
        opt["layout"]["tag_valid_end"] = json!(layout.usize_max().to_string());
        opt["layout"]["encoding"] =
            json!({ "kind": "niche", "untagged": 1, "first": 0, "last": 0, "start": "0" });
        let item = option(reference(SHARED, U8));
        let tys = [item, reference(MUT, ty(opt)), reference(MUT, iter.clone())];
        let payload = borrow("mut", 1, &[deref(), downcast(1), field(0, &iter)]);
        let next = core_call(json!({ "kind": "slice_next" }), &[mv(2)], 0, 1);
        let blocks = [block(&[assign(2, payload)], next), block(&[], ret())];
        let state = [on.pointer((1, 0)), on.word(2)];
        let mem = [alloc(1, SHARED, &[5, 6]), memory(2, MUT, &state)];
        let got = on.call(body(1, &tys, &blocks), &[ptr(2, 0)], &mem).0;
        assert_eq!(got, Returned(some(ptr(1, 0))));
    });
}

/// `unwrap` moves a struct of an `&&usize` and a `&mut usize` out of an
/// `Option` that is a payload enum, which only this model has. If the stored
/// reference overlaps the `&mut`, no step has used it, so there is no verdict.
#[test]
fn a_struct_with_a_stored_reference_leaves_a_payload_enum() {
    on_each_target(|on| {
        let one = reference(SHARED, USIZE);
        let unique = reference(MUT, USIZE);
        let fields = [(0, reference(SHARED, one.clone())), (words(1), unique.clone())];
        let align = TargetLayout::current().pointer_align_log2;
        let both = strukt(143, words(2), align, &fields);
        let payload = strukt(141, words(3), align, &[(words(1), both.clone())]);
        let shape = tagged(140, words(3), align, &[strukt(142, words(3), align, &[]), payload]);
        // _1: &mut usize, _2: usize, _3: &usize, _4: &&usize, _5: the pair
        let nested = reference(SHARED, one.clone());
        let tys = [Ty::Unit, unique, USIZE, one, nested, both.clone(), shape, both];
        let run = |target: Value, other: Value| {
            let live = |local| json!({ "kind": "storage_live", "local": local });
            let pair = json!({
                "kind": "aggregate_struct", "ty": tys[5], "fields": [cp(4), other],
            });
            let wrapped = json!({
                "kind": "aggregate_adt_enum", "ty": tys[6], "variant_idx": 1, "fields": [cp(5)],
            });
            let statements = [
                live(2),
                assign(2, usage(constant(&USIZE, 7))),
                live(3),
                assign(3, target),
                assign(4, borrow("shared", 3, &[])),
                assign(5, pair),
                assign(6, wrapped),
            ];
            let unwrap = json!({ "kind": "option_unwrap", "inner": tys[5] });
            let blocks = [block(&statements, core_call(unwrap, &[cp(6)], 7, 1)), block(&[], ret())];
            on.call(body(1, &tys, &blocks), &[ptr(1, 0)], &[memory(1, MUT, &[on.word(5)])]).0
        };
        assert_eq!(run(borrow("shared", 2, &[]), cp(1)), Returned(Val::Unit));
        assert_eq!(run(borrow("shared", 1, &[deref()]), cp(1)), Unsupported);
    });
}

/// `fn put<'a>(slot: &mut Option<&'a usize>, val: &'a usize)`, which stores
/// `src`.
fn put(on: Target, src: &[Value]) -> (Got, Vec<Allocation>) {
    let payload = reference(SHARED, USIZE);
    let slot = reference(MUT, option(payload.clone()));
    let tys = [Ty::Unit, slot, payload.clone(), USIZE, payload];
    let blocks = [block(&[src, &[store_in(1, cp(4))]].concat(), ret())];
    let mem = [memory(1, SHARED, &[on.word(5)]), memory(2, MUT, &[on.word(0)])];
    on.call(body(2, &tys, &blocks), &[ptr(2, 0), ptr(1, 0)], &mem)
}

#[test]
fn a_stored_reference_must_outlive_the_call() {
    on_each_target(|on| {
        let (got, mem) = put(on, &[assign(4, usage(cp(2)))]);
        assert_eq!(got, Returned(Val::Unit));
        assert_eq!(mem[1], memory(2, MUT, &[on.pointer((1, 0))]));

        // A local of the call is gone when the caller reads the slot.
        let local = [
            json!({ "kind": "storage_live", "local": 3 }),
            assign(3, usage(constant(&USIZE, 7))),
            assign(4, borrow("shared", 3, &[])),
        ];
        assert_eq!(put(on, &local).0, Unsupported);
        let dead = json!({ "kind": "storage_dead", "local": 3 });
        assert_eq!(put(on, &[&local[..], &[dead]].concat()).0, Unsupported);
    });
}

/// `slot`, a local of type `&mut Option<&usize>`, gets a reference to what
/// `src` points to.
fn store_in(slot: usize, src: Value) -> Value {
    json!({
        "kind": "assign_place",
        "place": { "local": slot, "projection": [deref()] },
        "value": {
            "kind": "aggregate_option",
            "variant_idx": 1,
            "inner_ty": reference(SHARED, USIZE),
            "payload": src,
        },
    })
}

/// The caller's memory may keep no reference to one of its own buffers that the
/// call freed: `v` dropped on the way out of a function with the parameters
/// `v: Box<usize>, slot: &mut Option<&'a usize>, other: &'a usize`.
#[test]
fn a_stored_reference_may_not_point_into_a_buffer_that_the_call_frees() {
    let shared = reference(SHARED, USIZE);
    let slot = reference(MUT, option(shared.clone()));
    let tys = [Ty::Unit, schema_walk::boxed(USIZE), slot, shared.clone(), shared.clone()];
    // `&*v`
    let contents =
        json!({ "kind": "cast", "cast_kind": "box_as_ref", "operand": cp(1), "ty": shared });
    let drop_box = json!({
        "kind": "drop", "place": { "local": 1, "projection": [] },
        "target": 1, "unwind": "continue",
    });
    let panic = json!({
        "kind": "assert", "cond": constant(&Ty::Bool, 0), "expected": true,
        "msg": { "kind": "bounds_check" }, "target": 1,
        "unwind": { "kind": "cleanup", "block": 2 },
    });
    let mut cleanup = block(&[], drop_box.clone());
    cleanup["terminator"]["target"] = json!(3);
    let mut resume = block(&[], json!({ "kind": "unwind_resume" }));
    for block in [&mut cleanup, &mut resume] {
        block["cleanup"] = json!(true);
    }
    on_each_target(|on| {
        let own = Val::BoxPtr { ptr: at(1, 0), len: None };
        let run_on = |stored: usize, last: &Value, found: (u64, u64)| {
            let first =
                block(&[assign(4, contents.clone()), store_in(2, cp(stored))], last.clone());
            let blocks = [first, block(&[], ret()), cleanup.clone(), resume.clone()];
            let args = [own.clone(), ptr(2, 0), ptr(3, 0)];
            let mem = [
                memory(1, MUT, &[on.word(5)]),
                memory(2, MUT, &[on.word(0)]),
                memory(3, SHARED, &[on.word(6)]),
                // Memory that no argument reaches.
                memory(4, MUT, &[on.pointer(found)]),
            ];
            on.call(body(3, &tys, &blocks), &args, &mem).0
        };
        // `*slot = Some(&*v)` dangles once `v` is dropped, and only then.
        let keeps_box = json!({ "kind": "goto", "block": 1 });
        assert_eq!(run_on(4, &keeps_box, (3, 0)), Returned(Val::Unit));
        assert_eq!(run_on(4, &drop_box, (3, 0)), Unsupported);
        assert_eq!(run_on(4, &panic, (3, 0)), Unsupported);
        // Another reference is fine, as is a pointer that the call found.
        for found in [(3, 0), (1, 0)] {
            assert_eq!(run_on(3, &drop_box, found), Returned(Val::Unit));
            assert_eq!(run_on(3, &panic, found), Unwound);
        }
    });
}

/// `fn put(slot: &mut Rest)` with `struct Rest<'a> { rest: &'a [usize] }`,
/// which has the fields of a slice iterator, stores a slice of its own local.
#[test]
fn a_struct_like_an_iterator_keeps_no_expired_reference() {
    on_each_target(|on| {
        let part = reference(SHARED, slice(USIZE));
        let rest = word_struct(121, 2, &[(0, part.clone())]);
        let one = Ty::Array { elem: Box::new(USIZE), len: 1 };
        let own = reference(SHARED, one.clone());
        let tys = [Ty::Unit, reference(MUT, rest), one, own, part.clone()];
        let repeat = json!({
            "kind": "repeat", "elem_ty": USIZE, "operand": constant(&USIZE, 7), "count": 1,
        });
        let unsize = json!({ "kind": "cast", "cast_kind": "unsize", "operand": cp(3), "ty": part });
        let store = json!({
            "kind": "assign_place",
            "place": { "local": 1, "projection": [deref(), field(0, &part)] },
            "value": usage(cp(4)),
        });
        let stmts =
            [assign(2, repeat), assign(3, borrow("shared", 2, &[])), assign(4, unsize), store];
        let mem =
            [memory(1, SHARED, &[on.word(5)]), memory(2, MUT, &[on.pointer((1, 0)), on.word(1)])];
        let got = on.call(body(1, &tys, &[block(&stmts, ret())]), &[ptr(2, 0)], &mem).0;
        assert_eq!(got, Unsupported);
    });
}
