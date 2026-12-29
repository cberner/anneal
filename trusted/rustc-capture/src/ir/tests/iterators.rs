// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The private state of iterators (`super::iterators`). Each refused use is
//! fine for an ordinary struct with the same fields.
//! No source is quoted here. The module under test quotes what it models.

use std::collections::BTreeSet;

use super::*;
use crate::ir::iterators::{IteratorOp, check_statement, check_terminator};

fn reference(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn mutable(pointee: Ty) -> Ty {
    reference(Mutability::Mut, pointee)
}

fn slice(mutability: Mutability) -> Ty {
    reference(mutability, Ty::Slice { elem: Box::new(u8_ty()) })
}

fn vec_of(elem: Ty) -> Ty {
    Ty::Vec { elem: Box::new(elem) }
}

fn option(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}

/// A struct that capture made for the state of an iterator.
fn state(id: u32, size: usize, offsets: Vec<usize>, fields: Vec<Ty>) -> Ty {
    let Ty::Struct(sty) = raw_struct(id, size, offsets, fields) else { unreachable!() };
    Ty::Struct(StructTy { synthetic: Some("anneal:iterator:test".into()), ..sty })
}

fn slice_iter(mutability: Mutability) -> Ty {
    state(71, 16, vec![0], vec![slice(mutability)])
}

fn array_of(item: Ty, len: usize) -> Ty {
    Ty::Array { elem: Box::new(item), len }
}

/// The items take at most eight bytes.
fn array_iter(item: Ty, len: usize) -> Ty {
    let fields = vec![usize_ty(), usize_ty(), array_of(item, len)];
    state(78, 24, vec![0, 8, 16], fields)
}

fn vec_iter(item: Ty) -> Ty {
    let slot = raw_struct(72, 1, vec![], vec![]);
    let marker = Ty::Array { elem: Box::new(item), len: 0 };
    state(73, 32, vec![0, 24, 32], vec![vec_of(slot), usize_ty(), marker])
}

fn drain(item: Ty) -> Ty {
    let fields = vec![mutable(vec_of(item)), usize_ty(), usize_ty(), usize_ty()];
    state(74, 32, vec![0, 8, 16, 24], fields)
}

/// The first use in `statements` or `terminator` that shows how local 1, of
/// type `ty`, is represented. Local 2 is a `&[u8]` and local 3 a `usize`.
fn check(ty: Ty, statements: Vec<Statement>, terminator: Terminator) -> Result<(), String> {
    let local_tys = [Ty::Unit, ty, slice(Mutability::Shared), usize_ty()];
    let block = Block { statements, terminator, cleanup: false };
    block.statements.iter().try_for_each(|stmt| check_statement(&local_tys, stmt))?;
    check_terminator(&local_tys, &block)
}

/// Asserts that `uses` of a `ty` made from the state of a slice iterator are
/// refused with `needle`, but not those of one made from an ordinary struct.
fn refused(needle: &str, uses: impl Fn(&Ty) -> (Ty, Vec<Statement>, Terminator)) {
    let (ty, statements, terminator) = uses(&slice_iter(Mutability::Shared));
    let err = check(ty, statements, terminator).unwrap_err();
    assert!(err.contains(needle), "{needle}: {err}");
    let ordinary = raw_struct(75, 16, vec![0], vec![slice(Mutability::Shared)]);
    let (ty, statements, terminator) = uses(&ordinary);
    assert_eq!(check(ty, statements, terminator), Ok(()), "{needle}");
}

fn field(index: usize, ty: Ty) -> PlaceElem {
    PlaceElem::Field { index, ty }
}

fn assign(value: Rvalue) -> Statement {
    Statement::Assign { local: 3, value }
}

const COPY: fn(u32) -> Operand = |local| Operand::Copy { local };
const MOVE: fn(u32) -> Operand = |local| Operand::Move { local };

#[test]
fn iterator_state_stays_opaque_in_places() {
    let inside = || field(0, slice(Mutability::Shared));
    let needle = "access to the private state of an iterator";
    refused(needle, |ty| {
        let mention = Statement::PlaceMentionPlace { place: place(1, vec![inside()]) };
        (ty.clone(), vec![mention], Terminator::Ret)
    });
    refused(needle, |ty| {
        let outer = raw_struct(76, 24, vec![0, 16], vec![ty.clone(), u8_ty()]);
        let inner = place(1, vec![field(0, ty.clone()), inside()]);
        (outer, vec![Statement::PlaceMentionPlace { place: inner }], Terminator::Ret)
    });
    refused(needle, |ty| {
        let inner = place(1, vec![PlaceElem::Deref, inside()]);
        (mutable(ty.clone()), vec![Statement::PlaceMentionPlace { place: inner }], Terminator::Ret)
    });
    refused(needle, |ty| {
        let value = Rvalue::Use { operand: COPY(2), with_retag: false };
        let stmt = Statement::AssignPlace { place: place(1, vec![inside()]), value };
        (ty.clone(), vec![stmt], Terminator::Ret)
    });
    refused(needle, |ty| {
        let drop = Terminator::Drop {
            place: place(1, vec![inside()]),
            target: 0,
            unwind: UnwindAction::Continue,
        };
        (ty.clone(), vec![], drop)
    });
}

/// A field of a union with the state would show its bytes, or make a state from
/// other bytes.
#[test]
fn a_union_with_iterator_state_stays_whole() {
    let union = |ty: &Ty| {
        Ty::Union(UnionTy {
            layout: StructLayout { id: 77, size: 16, align_log2: 3, field_offsets: vec![0, 0] },
            fields: vec![slice(Mutability::Shared), ty.clone()],
            synthetic: None,
            instance_def: None,
        })
    };
    let needle = "access to a union that holds the private state of an iterator";
    refused(needle, |ty| {
        let bytes = field(0, slice(Mutability::Shared));
        let operand = Operand::CopyPlace { place: place(1, vec![bytes]) };
        let value = Rvalue::Use { operand, with_retag: false };
        (union(ty), vec![assign(value)], Terminator::Ret)
    });
    refused(needle, |ty| {
        let mention = Statement::PlaceMentionPlace { place: place(1, vec![field(1, ty.clone())]) };
        (union(ty), vec![mention], Terminator::Ret)
    });
    refused(needle, |ty| {
        let value = Rvalue::Use { operand: COPY(2), with_retag: false };
        let bytes = field(0, slice(Mutability::Shared));
        let stmt = Statement::AssignPlace { place: place(1, vec![PlaceElem::Deref, bytes]), value };
        (mutable(union(ty)), vec![stmt], Terminator::Ret)
    });
    refused("the bytes of", |ty| {
        let value = Rvalue::AggregateUnion { union_ty: union(ty), field_idx: 0, val: COPY(2) };
        (union(ty), vec![Statement::Assign { local: 1, value }], Terminator::Ret)
    });
    let whole = union(&slice_iter(Mutability::Shared));
    let value = Rvalue::Use { operand: MOVE(1), with_retag: false };
    let moved = vec![Statement::Assign { local: 1, value }];
    assert_eq!(check(whole, moved, Terminator::Ret), Ok(()));
}

/// The state of an `array::IntoIter` is plain data, which a raw pointer to the
/// field next to it in a struct could reach.
#[test]
fn a_body_with_iterator_state_has_no_raw_pointer() {
    let raw = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(usize_ty()) };
    let beside = |iter| raw_struct(76, 32, vec![0, 24], vec![iter, usize_ty()]);
    let mixed = [Ty::Unit, beside(array_iter(u8_ty(), 8)), raw.clone()];
    let err = validate_local_tys(&mixed).unwrap_err();
    assert!(err.contains("a raw-pointer local and the private state of an iterator"), "{err}");
    let fields = vec![usize_ty(), usize_ty(), array_of(u8_ty(), 8)];
    let ordinary = raw_struct(78, 24, vec![0, 8, 16], fields);
    assert_eq!(validate_local_tys(&[Ty::Unit, beside(ordinary), raw]), Ok(()));
}

#[test]
fn iterator_state_is_neither_built_nor_read_as_bytes() {
    refused("an iterator built from its private state", |ty| {
        let value = Rvalue::AggregateStruct { ty: ty.clone(), fields: vec![COPY(2)] };
        (ty.clone(), vec![Statement::Assign { local: 1, value }], Terminator::Ret)
    });
    for from_state in [true, false] {
        refused("the bytes of", |ty| {
            let (local, target) =
                if from_state { (1, slice(Mutability::Shared)) } else { (2, ty.clone()) };
            let value =
                Rvalue::Cast { cast_kind: CastKind::Transmute, operand: MOVE(local), ty: target };
            (ty.clone(), vec![assign(value)], Terminator::Ret)
        });
    }
    refused("the bytes of", |ty| {
        let value = Rvalue::AddressOf { mutability: Mutability::Mut, place: place(1, vec![]) };
        (ty.clone(), vec![assign(value)], Terminator::Ret)
    });
    refused("the bytes of", |ty| {
        let union_ty = slice(Mutability::Shared);
        let value = Rvalue::AggregateUnion { union_ty, field_idx: 0, val: MOVE(1) };
        (ty.clone(), vec![assign(value)], Terminator::Ret)
    });
    refused("the bytes of", |ty| {
        let value = Rvalue::AggregateRawPtr {
            pointee_ty: ty.clone(),
            mutability: Mutability::Mut,
            data_ptr: COPY(3),
            meta: COPY(3),
        };
        (ty.clone(), vec![assign(value)], Terminator::Ret)
    });
    refused("an untyped copy of", |ty| {
        let copy = Statement::IntrinsicCopyNonoverlapping {
            elem: ty.clone(),
            src: COPY(3),
            dst: COPY(3),
            count: COPY(3),
        };
        (ty.clone(), vec![copy], Terminator::Ret)
    });
}

#[test]
fn only_the_contracts_of_an_iterator_take_its_state() {
    let call = |op, local, dst| Terminator::CoreCall {
        op,
        args: vec![COPY(local)],
        dst: place(dst, vec![]),
        target: Some(0),
        unwind: UnwindAction::Unreachable,
    };
    refused("VecLen on a value of type", |ty| {
        (mutable(ty.clone()), vec![], call(CoreCallOp::VecLen, 1, 3))
    });
    // Neither may the result hold one.
    refused("VecLen on a value of type", |ty| (ty.clone(), vec![], call(CoreCallOp::VecLen, 3, 1)));
    let cursor = mutable(slice_iter(Mutability::Shared));
    assert_eq!(check(cursor, vec![], call(CoreCallOp::SliceNext, 1, 3)), Ok(()));
}

/// Whole bodies go through the checks above.
#[test]
fn a_body_keeps_iterator_state_opaque() {
    let iter = slice_iter(Mutability::Shared);
    let locals = vec![Ty::Unit, iter, slice(Mutability::Shared)];
    let inside = || place(1, vec![field(0, slice(Mutability::Shared))]);
    let mention = Statement::PlaceMentionPlace { place: inside() };
    let err = single_block_body(1, locals.clone(), vec![mention], Terminator::Ret, "mention");
    assert!(err.unwrap_err().contains("access to the private state of an iterator"));
    let drop = Terminator::Drop { place: inside(), target: 1, unwind: UnwindAction::Continue };
    let err = single_block_body(1, locals.clone(), vec![], drop, "drop");
    assert!(err.unwrap_err().contains("access to the private state of an iterator"));
    single_block_body(1, locals, vec![], Terminator::Ret, "whole").unwrap();
}

/// Only the mapper returns a guard. The reader can consume it before
/// returning any owned result. Neither may export references.
#[test]
fn cached_reader_can_return_a_scalar_after_using_the_lease() {
    let shared = |ty| reference(Mutability::Shared, ty);
    let bytes = slice(Mutability::Shared);
    let handle = Ty::opaque_handle(81, 8, 3).unwrap();
    let none = raw_struct(82, 16, vec![], vec![]);
    let some = raw_struct(83, 16, vec![8], vec![handle.clone()]);
    let slot = AdtEnumTy::try_new(
        84,
        true,
        16,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I64, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![none, some],
    )
    .unwrap();
    let fields = vec![handle.clone(), handle.clone(), Ty::AdtEnum(Box::new(slot))];
    let reader = shared(raw_struct(85, 32, vec![0, 8, 16], fields));
    let lease = shared(handle);
    let view = shared(raw_struct(86, 16, vec![0], vec![bytes.clone()]));
    let mapper = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "lease".into(),
            16,
            3,
            vec![0, 8],
            vec![view, lease.clone()],
        )
        .unwrap(),
    );
    assert!(mapper.is_lease_mapper());
    let lookup = |ret| {
        let locals = vec![ret, reader.clone(), lease.clone(), bytes.clone(), mapper.clone()];
        single_block_body(3, locals, vec![], Terminator::Unreachable, "lookup")
    };
    lookup(Ty::Bool).unwrap();
    assert!(lookup(lease.clone()).is_err());
    let bad = vec![Ty::Bool, mapper, usize_ty()];
    let err = single_block_body(2, bad, vec![], Terminator::Unreachable, "map").unwrap_err();
    assert!(err.contains("invalid lease mapper"), "{err}");
}

/// The checks of arguments and results do not cover just the items that are
/// left in an iterator that owns them.
#[test]
fn an_owning_iterator_stays_out_of_signatures() {
    let handle = Ty::opaque_handle(81, 4, 2).unwrap();
    let item = raw_struct(82, 16, vec![0, 8], vec![handle, usize_ty()]);
    let frames = state(83, 32, vec![0], vec![vec_of(item)]);
    for iter in [array_iter(u8_ty(), 4), vec_iter(u8_ty()), drain(u8_ty()), frames] {
        for ty in [iter.clone(), mutable(iter.clone()), option(mutable(iter))] {
            for (idx, mode) in [(0, AliasingMode::NoAliasingV2), (1, AliasingMode::NoAliasingV2)] {
                let err = Body::check_signature_local(idx, 1, &ty, mode).unwrap_err();
                assert!(err.contains("holds an iterator that owns its items"), "{ty:?}: {err}");
            }
        }
    }
    let iter = slice_iter(Mutability::Mut);
    assert_eq!(Body::check_signature_local(1, 1, &iter, AliasingMode::NoAliasingV2), Ok(()));
}

/// Neither a mapper nor a bare path iterator can cross a function
/// boundary. Locals may hold them until collection.
#[test]
fn path_iterators_require_a_complete_buffer() {
    let handle = Ty::opaque_handle(81, 4, 2).unwrap();
    let item = raw_struct(82, 16, vec![0, 8], vec![handle, usize_ty()]);
    let plain = state(83, 32, vec![0], vec![vec_of(item.clone())]);
    let mapped = state(84, 32, vec![0, 24], vec![vec_of(item), Ty::FnDef { id: 7 }]);
    for iter in [plain, mapped] {
        for mode in [AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3] {
            let make = |count, tys| {
                Body::try_new_with_mode(
                    count,
                    false,
                    tys,
                    vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
                    "path".into(),
                    BTreeSet::new(),
                    AbiKind::Rust,
                    mode,
                )
            };
            let reason = if mode == AliasingMode::TreeBorrowsV3 {
                "a path iterator cannot cross"
            } else {
                "holds an iterator that owns"
            };
            let locals = vec![Ty::Unit, iter.clone()];
            make(0, locals.clone()).unwrap();
            for tys in [locals, vec![iter.clone(), Ty::Unit]] {
                let body = make(1, tys.clone());
                let err = body.unwrap_err();
                assert!(err.contains(reason), "{mode:?}: {err}");
                let stub = Body::try_new_external_stub_with_mode(1, false, tys, "f".into(), mode);
                let err = stub.unwrap_err();
                let needle = if mode == AliasingMode::TreeBorrowsV3 {
                    reason
                } else {
                    "which an external function may not take"
                };
                assert!(err.contains(needle), "{mode:?}: {err}");
            }
        }
    }
}

/// A substitute callee can have the same signature as the mapper. Check
/// the association that capture retained on the type of the owning map.
#[test]
fn path_collection_checks_the_mapper_against_the_source_type() {
    let handle = Ty::opaque_handle(81, 4, 2).unwrap();
    let frame = raw_struct(82, 16, vec![0, 8], vec![handle, usize_ty()]);
    let map = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            Ty::frame_map_key(7, "crate::first"),
            32,
            3,
            vec![0, 24],
            vec![vec_of(frame.clone()), Ty::FnDef { id: 7 }],
        )
        .unwrap(),
    );
    assert_eq!(map.path_input(7, "crate::first"), Some(&frame));
    assert_eq!(map.path_input(7, "crate::second"), None);
    assert_eq!(map.path_input(8, "crate::first"), None);
}

/// A receiver temporary with this layout belongs to the ordinary table
/// rule. Only a shared status reference can enter the cursor-specific case.
#[test]
fn a_six_local_table_method_can_reborrow_its_receiver() {
    let handle = Ty::opaque_handle(91, 8, 3).unwrap();
    let ptr =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(array_of(u8_ty(), 24)) };
    let arc = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            format!("{}91", Ty::SERVICE_ARC_KEY),
            8,
            3,
            vec![0],
            vec![ptr],
        )
        .unwrap(),
    );
    let table = raw_struct(
        92,
        64,
        vec![0, 8, 16, 24, 32, 56, 64, 64],
        vec![
            handle.clone(),
            handle,
            usize_ty(),
            arc.clone(),
            vec_of(u8_ty()),
            arc,
            Ty::Unit,
            Ty::Unit,
        ],
    );
    for i in [2, 4] {
        for atomic in [false, true] {
            let Ty::Struct(mut altered) = table.clone() else { unreachable!() };
            let inner = Box::new(if i == 2 { usize_ty() } else { u8_ty() });
            let bad = if atomic { Ty::Atomic { inner } } else { Ty::UnsafeCell { inner } };
            assert!(bad.is_supported_v2_data());
            altered.fields[i] = if i == 2 { bad } else { vec_of(bad) };
            assert!(!Ty::Struct(altered).is_table());
        }
    }
    let first = mutable(table);
    assert!(first.is_table_ref());
    let method = |temp| {
        let locals = vec![Ty::Unit, first.clone(), usize_ty(), Ty::Unit, Ty::Bool, temp];
        single_block_body(2, locals, vec![], Terminator::Ret, "table")
    };
    method(first.clone()).unwrap();
    method(reference(Mutability::Shared, usize_ty())).unwrap();
}

/// Tree Borrows can step a mutable path zip. The nominal item types
/// and the four offsets must agree with the private state in isPathZip.
#[test]
fn a_path_zip_requires_matching_shared_views_and_offsets() {
    let _scope = AliasingMode::TreeBorrowsV3.enter();
    let path = |id| {
        let handle = Ty::opaque_handle(id, 4, 2).unwrap();
        raw_struct(82, 16, vec![0, 8], vec![handle, usize_ty()])
    };
    let view = |id, m| reference(m, Ty::Slice { elem: Box::new(path(id)) });
    let zip = |b, last| {
        state(
            83,
            48,
            vec![0, 16, 32, last],
            vec![view(81, Mutability::Shared), b, usize_ty(), usize_ty()],
        )
    };
    let correct = zip(view(81, Mutability::Shared), 40);
    assert_eq!(correct.path_zip_element(), Some(&path(81)));
    assert!(mutable(correct.clone()).is_supported_tb_local());
    assert!(!reference(Mutability::Shared, correct.clone()).is_supported_tb_local());

    let item = reference(Mutability::Shared, path(81));
    let fields = vec![item.clone(), item];
    let compact = option(Ty::Tuple { fields: fields.clone() });
    let record = raw_struct(84, 16, vec![0, 8], fields);
    let tagged = AdtEnumTy::try_new(
        85,
        true,
        24,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I64, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![raw_struct(86, 24, vec![], vec![]), raw_struct(87, 24, vec![8], vec![record])],
    )
    .unwrap();
    let tagged = Ty::AdtEnum(Box::new(tagged));
    for mode in [AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3] {
        let args = [mutable(correct.clone())];
        let valid = |dst| slice_iterator_signature(mode, &CoreCallOp::SliceNext, &args, dst);
        assert!(valid(&compact));
        assert!(!valid(&tagged));
    }
    for wrong in [
        zip(view(82, Mutability::Shared), 40),
        zip(view(81, Mutability::Mut), 40),
        zip(view(81, Mutability::Shared), 32),
    ] {
        assert_eq!(wrong.path_zip_element(), None);
        assert!(!mutable(wrong).is_supported_tb_local());
    }
}

/// An argument could have any count or width, also one that the library never
/// makes. A result has one that it did make.
#[test]
fn an_iterator_with_a_number_is_no_parameter() {
    let bytes = || slice(Mutability::Shared);
    let check = |tys: [Ty; 2]| {
        let body = single_block_body(1, tys.to_vec(), vec![], Terminator::Unreachable, "takes");
        body.unwrap().check_iterator_parameters()
    };
    let enumerate = || state(79, 24, vec![0, 16], vec![bytes(), usize_ty()]);
    let chunks = state(80, 40, vec![0, 16, 24], vec![bytes(), usize_ty(), Ty::Unit]);
    let numbered = state(81, 48, vec![0, 16, 24], vec![bytes(), usize_ty(), usize_ty()]);
    for iter in [enumerate(), chunks, numbered] {
        for ty in [iter.clone(), mutable(iter.clone()), option(mutable(iter))] {
            let err = check([Ty::Unit, ty.clone()]).unwrap_err();
            assert!(err.contains("holds an `Enumerate` or a `ChunksExact`"), "{ty:?}: {err}");
        }
    }
    let zip = state(82, 32, vec![0, 16], vec![bytes(), bytes()]);
    let ordinary = raw_struct(75, 24, vec![0, 16], vec![bytes(), usize_ty()]);
    for tys in [[enumerate(), Ty::Unit], [Ty::Unit, zip], [Ty::Unit, ordinary]] {
        assert_eq!(check(tys.clone()), Ok(()), "{tys:?}");
    }
    // The same for one that the library's own methods run on.
    let iter = range_enumerate(true);
    for ty in [iter.clone(), mutable(iter.clone()), raw_struct(76, 24, vec![0], vec![iter])] {
        let err = check([Ty::Unit, ty.clone()]).unwrap_err();
        assert!(err.contains("holds an `Enumerate` or a `ChunksExact`"), "{ty:?}: {err}");
    }
    assert_eq!(check([Ty::Unit, range_enumerate(false)]), Ok(()));
    assert_eq!(check([range_enumerate(true), Ty::Unit]), Ok(()));
}

/// `Enumerate<Range<usize>>`, or an ordinary struct with its fields.
fn range_enumerate(marked: bool) -> Ty {
    let fields = vec![range_usize(), usize_ty()];
    let Ty::Struct(sty) = raw_struct(83, 24, vec![0, 16], fields) else { unreachable!() };
    let synthetic = marked.then(|| format!("{}test", Ty::ENUMERATE_KEY));
    Ty::Struct(StructTy { synthetic, ..sty })
}

/// The library reads and changes the fields of an `Enumerate`, and starts to
/// count at 0. Nothing else makes one, or gets to its bytes.
#[test]
fn an_enumerate_counts_from_zero() {
    let marked = range_enumerate(true);
    let run = |ty: &Ty, dst, value| {
        let stmts = vec![Statement::Assign { local: dst, value }];
        check(ty.clone(), stmts, Terminator::Ret)
    };
    let build = |ty: &Ty, count| {
        let iter = Operand::CopyPlace { place: place(1, vec![field(0, range_usize())]) };
        run(ty, 1, Rvalue::AggregateStruct { ty: ty.clone(), fields: vec![iter, count] })
    };
    let usize_const = |bits| Operand::Constant { ty: usize_ty(), lit: ConstLit::Scalar { bits } };
    assert_eq!(build(&marked, usize_const(0)), Ok(()));
    for count in [usize_const(1), COPY(3)] {
        let err = build(&marked, count.clone()).unwrap_err();
        assert_eq!(err, "an `Enumerate` built with another count than 0");
        assert_eq!(build(&range_enumerate(false), count), Ok(()));
    }
    let count = Operand::CopyPlace { place: place(1, vec![field(1, usize_ty())]) };
    assert_eq!(run(&marked, 3, Rvalue::Use { operand: count, with_retag: false }), Ok(()));

    let transmute = |operand, ty| Rvalue::Cast { cast_kind: CastKind::Transmute, operand, ty };
    let address = Rvalue::AddressOf { mutability: Mutability::Mut, place: place(1, vec![]) };
    for (ty, ok) in [(marked, false), (range_enumerate(false), true)] {
        for value in [transmute(MOVE(1), usize_ty()), transmute(COPY(3), ty.clone())] {
            assert_eq!(run(&ty, 3, value.clone()).is_ok(), ok, "{value:?}");
        }
        assert_eq!(run(&ty, 3, address.clone()).is_ok(), ok);
        let raw = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(usize_ty()) };
        assert_eq!(validate_local_tys(&[Ty::Unit, ty, raw]).is_ok(), ok);
    }
}

fn range_usize() -> Ty {
    Ty::Range { elem: Box::new(usize_ty()) }
}

/// A constant can have a type that no local has.
#[test]
fn a_body_has_no_constant_with_iterator_state() {
    let errors = |ty: &Ty, is_passed: bool, mode| {
        let arg = Operand::Constant { ty: ty.clone(), lit: ConstLit::ZeroSized };
        let (statements, terminator) = if is_passed {
            let call = Terminator::Call {
                callee: 0,
                args: vec![arg],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Unreachable,
            };
            (vec![], call)
        } else {
            let cast_kind = CastKind::Transmute;
            let value = Rvalue::Cast { cast_kind, operand: arg, ty: Ty::Unit };
            (vec![Statement::Assign { local: 0, value }], Terminator::Ret)
        };
        let blocks = [(statements, terminator), (vec![], Terminator::Ret)]
            .map(|(statements, terminator)| Block { statements, terminator, cleanup: false });
        let errors = Body::operation_errors(0, &[Ty::Unit], &blocks, mode);
        errors.into_iter().map(|(_, _, error)| error).collect::<String>()
    };
    let needle = "a constant that holds the private state of an iterator";
    let iter = slice_iter(Mutability::Shared);
    // The other two modes refuse the value of such a constant.
    let (pointer, sized) = (
        "constants of compound/pointer type",
        "ZeroSized constant requires a zero-sized struct type",
    );
    for (ty, other) in
        [(option(mutable(iter.clone())), pointer), (array_iter(u8_ty(), 4), sized), (iter, sized)]
    {
        for is_passed in [true, false] {
            assert_eq!(errors(&ty, is_passed, AliasingMode::NoAliasingV2), needle);
        }
        for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
            let error = errors(&ty, true, mode);
            assert!(error.starts_with(other), "{error}");
        }
    }
    let ordinary = raw_struct(75, 0, vec![], vec![]);
    assert_eq!(errors(&ordinary, true, AliasingMode::NoAliasingV2), "");
}

/// A `Drain` has a `Drop` impl, although none of its fields has drop glue. The
/// items of an array iterator are plain data.
#[test]
fn a_drain_needs_a_drop() {
    for ty in [drain(u8_ty()), option(drain(u8_ty())), vec_iter(u8_ty())] {
        assert!(ty.needs_drop_v2(), "{ty:?}");
    }
    for ty in [mutable(drain(u8_ty())), array_iter(u8_ty(), 4), slice_iter(Mutability::Mut)] {
        assert!(!ty.needs_drop_v2(), "{ty:?}");
    }
}

/// An external function has no body that leaves the state of an iterator to the
/// contracts.
#[test]
fn an_external_function_has_no_iterator_in_its_signature() {
    let stub = |ty: &Ty, mode| {
        let tys = [vec![ty.clone(), Ty::Unit], vec![Ty::Unit, ty.clone()]];
        tys.map(|tys| Body::try_new_external_stub_with_mode(1, false, tys, "f".into(), mode))
    };
    let iter = slice_iter(Mutability::Mut);
    for ty in [iter.clone(), mutable(iter), vec_iter(u8_ty())] {
        for body in stub(&ty, AliasingMode::NoAliasingV2) {
            let err = body.unwrap_err();
            assert!(err.contains("which an external function may not take"), "{ty:?}: {err}");
        }
    }
    let ordinary = raw_struct(75, 16, vec![0], vec![slice(Mutability::Shared)]);
    assert!(stub(&ordinary, AliasingMode::NoAliasingV2).iter().all(Result::is_ok));
}

/// The sequential model alone iterates over elements that are no scalars.
#[test]
fn only_the_sequential_model_iterates_over_structs() {
    let iterate = |mode, elem: Ty| {
        let slice = reference(Mutability::Shared, Ty::Slice { elem: Box::new(elem) });
        let call = Terminator::CoreCall {
            op: CoreCallOp::SliceIter,
            args: vec![COPY(1)],
            dst: place(2, vec![]),
            target: Some(1),
            unwind: UnwindAction::Unreachable,
        };
        let block = |terminator| Block { statements: vec![], terminator, cleanup: false };
        let body = Body::try_new_with_mode(
            1,
            false,
            vec![Ty::Unit, slice.clone(), state(71, 16, vec![0], vec![slice])],
            vec![block(call), block(Terminator::Ret)],
            "test::iterate".into(),
            BTreeSet::new(),
            AbiKind::Rust,
            mode,
        );
        body.map(drop)
    };
    let pair = || raw_struct(84, 8, vec![0], vec![usize_ty()]);
    assert_eq!(iterate(AliasingMode::NoAliasingV2, pair()), Ok(()));
    let err = iterate(AliasingMode::ConcurrentV2, pair()).unwrap_err();
    assert!(err.contains("invalid CoreCall SliceIter"), "{err}");
    assert_eq!(iterate(AliasingMode::ConcurrentV2, u8_ty()), Ok(()));
}

/// The iterator, the item, and the `Vec` that an operation mentions agree.
#[test]
fn iterator_operations_have_one_signature() {
    use IteratorOp::*;
    let (shared, mutability) = (Mutability::Shared, Mutability::Mut);
    let hint = raw_struct(77, 24, vec![0, 8], vec![usize_ty(), option(usize_ty())]);
    let usize_range = || Ty::Range { elem: Box::new(usize_ty()) };
    let ordinary = || raw_struct(75, 16, vec![0], vec![slice(shared)]);
    let width = Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false });
    let slots = reference(shared, Ty::Slice { elem: Box::new(usize_ty()) });
    let windows = state(83, 24, vec![0, 16], vec![slots, width]);
    let item = |m| option(reference(m, u8_ty()));
    for (op, args, dst) in [
        (SizeHint, vec![reference(shared, slice_iter(shared))], hint.clone()),
        (SizeHint, vec![reference(shared, array_iter(u8_ty(), 4))], hint.clone()),
        (SizeHint, vec![reference(shared, drain(u8_ty()))], hint.clone()),
        (SliceNextBack, vec![mutable(slice_iter(shared))], item(shared)),
        (SliceNth, vec![mutable(slice_iter(mutability)), usize_ty()], item(mutability)),
        (ArrayIntoIter, vec![array_of(u8_ty(), 4)], array_iter(u8_ty(), 4)),
        (ArrayNext, vec![mutable(array_iter(u8_ty(), 4))], option(u8_ty())),
        (VecIntoIter, vec![vec_of(u8_ty())], vec_iter(u8_ty())),
        (VecNext, vec![mutable(vec_iter(u8_ty()))], option(u8_ty())),
        (VecDrain, vec![mutable(vec_of(u8_ty())), usize_range()], drain(u8_ty())),
        (DrainNext, vec![mutable(drain(u8_ty()))], option(u8_ty())),
        (DrainDrop, vec![mutable(drain(u8_ty()))], Ty::Unit),
    ] {
        assert!(op.signature(&args, &dst), "{op:?}: {args:?} -> {dst:?}");
    }
    for (op, args, dst) in [
        // An ordinary struct is no iterator.
        (SizeHint, vec![reference(shared, ordinary())], hint.clone()),
        // A `Windows` has other items than the elements of its slice.
        (SizeHint, vec![reference(shared, windows)], hint.clone()),
        (SliceNextBack, vec![mutable(ordinary())], item(shared)),
        // The receiver is borrowed as the method does.
        (SizeHint, vec![mutable(slice_iter(shared))], hint),
        (SliceNextBack, vec![reference(shared, slice_iter(shared))], item(shared)),
        // A shared slice yields no mutable reference.
        (SliceNextBack, vec![mutable(slice_iter(shared))], item(mutability)),
        (SliceNth, vec![mutable(slice_iter(shared)), usize_ty()], item(mutability)),
        (SliceNth, vec![mutable(slice_iter(shared))], item(shared)),
        // Items keep the type of the elements, and the iterator their number.
        (ArrayIntoIter, vec![array_of(u8_ty(), 2)], array_iter(u32_ty(), 2)),
        (ArrayIntoIter, vec![array_of(u8_ty(), 4)], array_iter(u8_ty(), 3)),
        (ArrayNext, vec![mutable(array_iter(u8_ty(), 4))], option(u32_ty())),
        (ArrayNext, vec![mutable(vec_iter(u8_ty()))], option(u8_ty())),
        (VecNext, vec![mutable(array_iter(u8_ty(), 0))], option(u8_ty())),
        (VecIntoIter, vec![vec_of(u8_ty())], vec_iter(u32_ty())),
        (VecNext, vec![mutable(vec_iter(u8_ty()))], option(u32_ty())),
        (VecNext, vec![mutable(drain(u8_ty()))], option(u8_ty())),
        (VecDrain, vec![mutable(vec_of(u8_ty())), usize_range()], drain(u32_ty())),
        (DrainNext, vec![mutable(drain(u8_ty()))], option(u32_ty())),
        (DrainNext, vec![mutable(vec_iter(u8_ty()))], option(u8_ty())),
        (DrainDrop, vec![mutable(vec_iter(u8_ty()))], Ty::Unit),
    ] {
        assert!(!op.signature(&args, &dst), "{op:?}: {args:?} -> {dst:?}");
    }
}
