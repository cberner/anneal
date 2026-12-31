// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared rustc driver for cursor projections. The crate root
//! supplies a closed mapping from resolved methods to Lean constructors.
//! The caller pins the entire output, including local types and targets.

use super::{
    INSTANCES, LAYOUTS, METHODS, MODULE, MUTABLE, PRELUDE, ROOTS, method, primitive, root,
};
extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_target;

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::Size;
use rustc_hir::def::DefKind;
use rustc_middle::{
    mir::{
        self,
        interpret::{AllocRange, GlobalAlloc, Scalar},
    },
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};

// The Lean input representation uses field and variant indices of these
// types. Reject any change to the names, order or discriminants. Check
// no_std StorageError in particular, since std adds a variant before
// PreviousIo.
fn check_layout<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>, checked: &mut BTreeSet<String>) {
    let ty::Adt(adt, _) = *ty.peel_refs().kind() else { return };
    let path = tcx.def_path_str(adt.did());
    if checked.contains(&path) {
        return;
    }
    let (variants, names): (bool, &[&str]) = match path.as_str() {
        "table::Table" => (false, &["name", "transaction", "tree"]),
        "table::CursorMut" => (false, &["inner", "transaction", "errored", "closed"]),
        "error::CursorError" => (true, &["UnorderedKey", "Storage"]),
        "tree_store::btree_cursor::CursorTree" => (
            false,
            &[
                "root",
                "page_allocator",
                "allocated",
                "master_free_list",
                "freed",
                "_key_type",
                "_value_type",
            ],
        ),
        "tree_store::btree_cursor::CursorMut" => (
            false,
            &[
                "root",
                "page_allocator",
                "freed",
                "allocated",
                "state",
                "_key_type",
                "_value_type",
                "_lifetime",
            ],
        ),
        "tree_store::btree_cursor::BtreeCursorMut" => (false, &["tree", "state", "pending_reseek"]),
        "tree_store::btree_cursor::CursorState" => (
            false,
            &[
                "position",
                "removed_indexes",
                "detached_guards",
                "poisoned",
                "leaf_run_rewrite",
                "insert_run",
            ],
        ),
        "tree_store::btree_cursor::CursorPosition" => (false, &["path", "leaf"]),
        "tree_store::btree_cursor::RunDirection" => (true, &["Ascending", "Descending"]),
        "tree_store::btree_cursor::InsertRun" => {
            (false, &["direction", "opening_next_key", "previous_key", "entries", "inserted_pairs"])
        }
        "tree_store::btree::Btree" => (
            false,
            &[
                "mem",
                "transaction_guard",
                "cached_root",
                "root",
                "hint",
                "_key_type",
                "_value_type",
            ],
        ),
        "tree_store::btree_base::BtreeHeader" => (false, &["root", "checksum", "length"]),
        "tree_store::btree_cursor::Branch" => (false, &["page", "child_index"]),
        "tree_store::btree_cursor::Leaf" => (false, &["page", "position", "len"]),
        "tree_store::btree_cursor::Cursor" => (
            false,
            &["root", "path", "leaf", "manager", "hint", "errored", "_key_type", "_value_type"],
        ),
        "tree_store::btree_cursor_range::BtreeCursorRange" => (
            false,
            &["root", "lower_bound", "upper_bound", "manager", "hint", "front", "back", "errored"],
        ),
        "tree_store::page_store::base::PageNumber" => {
            (false, &["region", "page_index", "page_order"])
        }
        "tree_store::page_store::base::PageImpl" => (false, &["mem", "page_number"]),
        "tree_store::btree_iters::EntryGuard" => {
            (false, &["page", "key_range", "value_range", "_key_type", "_value_type"])
        }
        "core::ops::Range" => (false, &["start", "end"]),
        "core::ops::Bound" => (true, &["Included", "Excluded", "Unbounded"]),
        "core::option::Option" => (true, &["None", "Some"]),
        "core::result::Result" => (true, &["Ok", "Err"]),
        "core::ops::ControlFlow" => (true, &["Continue", "Break"]),
        "core::cmp::Ordering" => (true, &["Less", "Equal", "Greater"]),
        "tree_store::btree_cursor_range::Slot" => (true, &["Uninitialized", "Active", "Exhausted"]),
        "tree_store::btree_cursor_range::Side" => (true, &["Front", "Back"]),
        "tree_store::btree_cursor::Direction" => (true, &["Next", "Previous"]),
        "tree_store::btree_cursor::Position" => (true, &["Start", "End", "Before", "After"]),
        "error::StorageError" => (
            true,
            &[
                "Corrupted",
                "ValueTooLarge",
                "Backend",
                "Unsupported",
                "PreviousIo",
                "DatabaseClosed",
                "LockPoisoned",
            ],
        ),
        _ => return,
    };
    if variants {
        assert!(adt.is_enum());
        assert_eq!(adt.variants().len(), names.len());
        for (i, variant) in adt.variants().iter_enumerated() {
            assert_eq!(variant.name.as_str(), names[i.as_usize()], "{path}");
            let bits = if path == "core::cmp::Ordering" {
                [255, 0, 1][i.as_usize()]
            } else {
                u128::from(i.as_u32())
            };
            assert_eq!(adt.discriminant_for_variant(tcx, i).val, bits, "{path}");
        }
    } else {
        assert!(adt.is_struct());
        let fields = &adt.non_enum_variant().fields;
        assert_eq!(fields.len(), names.len());
        for (f, name) in fields.iter().zip(names) {
            assert_eq!(f.name.as_str(), *name, "{path}");
        }
    }
    checked.insert(path);
}

fn list(xs: impl Iterator<Item = String>) -> String {
    format!("[{}]", xs.collect::<Vec<_>>().join(", "))
}

// No source text can become an identifier or expression in the witness.
fn literal(s: &str) -> String {
    assert!(s.bytes().all(|b| b == b' ' || (b.is_ascii_graphic() && !matches!(b, b'"' | b'\\'))));
    format!("\"{s}\"")
}

fn place(p: mir::Place<'_>) -> String {
    let parts = list(p.projection.iter().map(|elem| match elem {
        mir::ProjectionElem::Deref => ".deref".into(),
        mir::ProjectionElem::Field(f, _) => format!(".field {}", f.as_u32()),
        mir::ProjectionElem::Downcast(_, v) => format!(".variant {}", v.as_u32()),
        mir::ProjectionElem::Index(i) => format!(".index {}", i.as_u32()),
        _ => panic!("unknown projection {p:?}"),
    }));
    format!("⟨{}, {parts}⟩", p.local.as_u32())
}

fn arg<'tcx>(tcx: TyCtxt<'tcx>, op: &mir::Operand<'tcx>) -> String {
    let env = TypingEnv::fully_monomorphized();
    match op {
        mir::Operand::Copy(p) => format!(".copy {}", place(*p)),
        mir::Operand::Move(p) => format!(".move {}", place(*p)),
        mir::Operand::Constant(c) if c.const_.ty().is_unit() => ".unit".into(),
        mir::Operand::Constant(c) => match *c.const_.ty().kind() {
            ty::Bool | ty::Uint(ty::UintTy::Usize | ty::UintTy::U64) => {
                assert!(MUTABLE || c.const_.ty() != tcx.types.u64);
                let n = c.const_.try_eval_scalar_int(tcx, env).unwrap();
                format!(".bits {}", n.to_bits_unchecked())
            }
            ty::Ref(_, t, _) if t.is_str() => ".text".into(),
            ty::FnDef(id, args) => match tcx.def_path_str_with_args(id, args).as_str() {
                "alloc::vec::Vec::<u8>::as_slice" => ".asSlice".into(),
                "core::option::Option::<tree_store::btree_cursor::Leaf>::Some" => ".someFn".into(),
                "tree_store::btree_cursor::Branch::into_parts" if MUTABLE => ".parts".into(),
                f => panic!("unexpected function operand {f}"),
            },
            ty::Ref(_, t, _)
                if matches!(
                    t.to_string().as_str(),
                    "core::cmp::Ordering" | "tree_store::btree_cursor::RunDirection"
                ) =>
            {
                // Read the discriminant of the actual promoted value,
                // including the sign bit of Ordering::Less.
                let mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) =
                    c.const_.eval(tcx, env, c.span).unwrap()
                else {
                    panic!("expected promoted ordering")
                };
                let (prov, start) = ptr.prov_and_relative_offset();
                let GlobalAlloc::Memory(alloc) = tcx.global_alloc(prov.alloc_id()) else {
                    panic!("expected ordering in memory")
                };
                let range = AllocRange { start, size: Size::from_bytes(1) };
                let Scalar::Int(x) = alloc.inner().read_scalar(&tcx, range, false).unwrap() else {
                    panic!("expected scalar ordering")
                };
                if t.to_string() == "core::cmp::Ordering" {
                    format!(".ordering {}", x.to_bits_unchecked())
                } else {
                    assert!(MUTABLE && x.to_bits_unchecked() <= 1);
                    format!(".direction {}", x.to_bits_unchecked())
                }
            }
            t => panic!("unexpected constant {t:?}"),
        },
        _ => panic!("unexpected operand {op:?}"),
    }
}

fn expression<'tcx>(
    tcx: TyCtxt<'tcx>,
    rv: &mir::Rvalue<'tcx>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> String {
    use mir::Rvalue::*;
    match rv {
        Use(op, retag) => format!(".use ({}) {}", arg(tcx, op), retag.yes()),
        Ref(_, kind, p) => {
            let mutable = match kind {
                mir::BorrowKind::Shared => false,
                mir::BorrowKind::Mut { .. } => true,
                _ => panic!("unexpected borrow {kind:?}"),
            };
            format!(".borrow {} {mutable}", place(*p))
        }
        Cast(mir::CastKind::Transmute, mir::Operand::Copy(p), dst) if MUTABLE => {
            // rustc lowers dereferencing a Box<InsertRun> through Unique
            // and NonNull. Preserve the base place and both field indices.
            assert_eq!(dst.to_string(), "*const tree_store::btree_cursor::InsertRun");
            let [mir::ProjectionElem::Field(f, inner), mir::ProjectionElem::Field(g, ptr)] =
                &p.projection[..]
            else {
                panic!("unexpected box path")
            };
            assert_eq!((f.as_u32(), g.as_u32()), (0, 0));
            assert_eq!(inner.to_string(), "core::ptr::Unique<tree_store::btree_cursor::InsertRun>");
            assert_eq!(ptr.to_string(), "core::ptr::NonNull<tree_store::btree_cursor::InsertRun>");
            format!(".boxPtr {}", place(*p))
        }
        Discriminant(p) => format!(".discr {}", place(*p)),
        UnaryOp(mir::UnOp::PtrMetadata, op) => format!(".len ({})", arg(tcx, op)),
        BinaryOp(op, pair) => {
            let kind = match op {
                mir::BinOp::AddWithOverflow => "add",
                mir::BinOp::SubWithOverflow => "sub",
                mir::BinOp::Lt => "lt",
                mir::BinOp::Gt => "gt",
                mir::BinOp::Ge => "ge",
                mir::BinOp::Eq => "eq",
                mir::BinOp::Ne => "ne",
                _ => panic!("unexpected comparison or arithmetic {op:?}"),
            };
            format!(".binary .{kind} ({}) ({})", arg(tcx, &pair.0), arg(tcx, &pair.1))
        }
        Aggregate(kind, fields) => {
            let args = list(fields.iter().map(|op| arg(tcx, op)));
            let tag = match &**kind {
                mir::AggregateKind::Tuple => "none".to_owned(),
                mir::AggregateKind::Closure(id, ga) => {
                    let name = method(&tcx.def_path_str(*id)).unwrap();
                    pending.push(ty::Instance::new_raw(*id, ga));
                    return format!(".closure .{name} {args}");
                }
                mir::AggregateKind::Adt(id, v, _, _, None) => {
                    let adt = tcx.adt_def(*id);
                    let path = tcx.def_path_str(*id);
                    match path.as_str() {
                        "core::option::Option"
                        | "core::result::Result"
                        | "core::ops::Bound"
                        | "tree_store::btree_cursor_range::Slot"
                        | "tree_store::btree_cursor_range::Side"
                        | "tree_store::btree_cursor::Direction"
                        | "tree_store::btree_cursor::Position"
                        | "error::CursorError"
                        | "tree_store::btree_cursor::RunDirection"
                        | "tree_store::page_store::base::PageHint"
                        | "error::StorageError"
                        | "core::panicking::AssertKind" => {
                            assert!(adt.is_enum());
                            let discr = adt.discriminant_for_variant(tcx, *v);
                            assert_eq!(discr.val, u128::from(v.as_u32()));
                            format!("(some {})", v.as_u32())
                        }
                        "core::marker::PhantomData"
                        | "core::ops::Range"
                        | "tree_store::btree_iters::EntryGuard"
                        | "tree_store::btree_cursor::Branch"
                        | "tree_store::btree_cursor::Leaf"
                        | "table::CursorMut"
                        | "tree_store::btree_cursor::CursorPosition"
                        | "tree_store::btree_cursor::InsertRun"
                        | "tree_store::btree_cursor::Cursor"
                        | "tree_store::btree_cursor_range::BtreeCursorRange" => {
                            assert!(adt.is_struct());
                            "none".into()
                        }
                        _ => panic!("unexpected aggregate {path}"),
                    }
                }
                _ => panic!("unexpected aggregate {kind:?}"),
            };
            format!(".aggregate {tag} {args}")
        }
        _ => panic!("unexpected rvalue {rv:?}"),
    }
}

fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    stmt: &mir::Statement<'tcx>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> String {
    match &stmt.kind {
        mir::StatementKind::Assign(pair) => {
            format!(".assign {} ({})", place(pair.0), expression(tcx, &pair.1, pending))
        }
        mir::StatementKind::StorageLive(i) => format!(".live {}", i.as_u32()),
        mir::StatementKind::StorageDead(i) => format!(".dead {}", i.as_u32()),
        mir::StatementKind::PlaceMention(p) => format!(".mention {}", place(**p)),
        _ => panic!("unexpected statement {stmt:?}"),
    }
}

// The value semantics use the mathematical result only on the non-overflow
// path. Require checked operations on unsigned 64-bit values and test each
// flag in the same block, before any use of the payload.
fn check_operands<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    block: &mir::BasicBlockData<'tcx>,
) {
    for (i, statement) in block.statements.iter().enumerate() {
        let mir::StatementKind::Assign(pair) = &statement.kind else { continue };
        if let mir::Rvalue::Use(mir::Operand::Copy(p), retag) = &pair.1
            && MUTABLE
            && !retag.yes()
            && matches!(&p.projection[..], [mir::ProjectionElem::Deref])
        {
            // The edit projection preserves this borrow through the copy
            // so a later write through the raw pointer reaches the box.
            let ty = p.ty(&body.local_decls, tcx).ty;
            assert_eq!(
                ty.boxed_ty().expect("run box").to_string(),
                "tree_store::btree_cursor::InsertRun"
            );
        }
        let mir::Rvalue::BinaryOp(op, args) = &pair.1 else { continue };
        if !matches!(op, mir::BinOp::AddWithOverflow | mir::BinOp::SubWithOverflow) {
            continue;
        }
        let ty = args.0.ty(&body.local_decls, tcx);
        assert!(ty == tcx.types.usize || (MUTABLE && ty == tcx.types.u64));
        assert_eq!(args.1.ty(&body.local_decls, tcx), ty);
        let tail = &block.statements[i + 1..];
        if !tail.is_empty() {
            // Recreate the diagnostic operand for the u64 count update.
            // Neither the box copy nor its pointer uses the addition.
            assert!(MUTABLE && ty == tcx.types.u64);
            assert_eq!(tail.len(), 2);
            let mir::StatementKind::Assign(a) = &tail[0].kind else { panic!("box copy") };
            let mir::StatementKind::Assign(b) = &tail[1].kind else { panic!("box cast") };
            let mir::Rvalue::Use(mir::Operand::Copy(src), _) = a.1 else { panic!("not copy") };
            let mir::Rvalue::Cast(mir::CastKind::Transmute, mir::Operand::Copy(tmp), _) = b.1
            else {
                panic!("not cast")
            };
            assert!(matches!(&src.projection[..], [mir::ProjectionElem::Deref]));
            assert_ne!(src.local, pair.0.local);
            assert_eq!(Some(tmp.local), a.0.as_local());
            assert_ne!(tmp.local, pair.0.local);
            assert!(b.0.as_local().is_some() && b.0.local != pair.0.local);
        }
        let mir::TerminatorKind::Assert { cond: mir::Operand::Move(flag), expected: false, .. } =
            &block.terminator().kind
        else {
            panic!("missing overflow assertion")
        };
        assert_eq!(Some(flag.local), pair.0.as_local());
        assert!(matches!(
            &flag.projection[..],
            [mir::ProjectionElem::Field(f, ty)] if f.as_u32() == 1 && ty.is_bool()
        ));
    }
}

fn blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    key: &str,
    value: &str,
    role: &'static str,
    width_sites: &mut BTreeSet<(&'static str, u32)>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> (String, String) {
    use mir::TerminatorKind::*;
    let mut targets = Vec::new();
    let mut code = Vec::new();
    for (pc, block) in body.basic_blocks.iter_enumerated() {
        assert!(!block.is_cleanup);
        check_operands(tcx, body, block);
        let stmts = list(block.statements.iter().map(|s| statement(tcx, s, pending)));
        let exit = match &block.terminator().kind {
            Goto { target } => format!(".jump {}", target.as_u32()),
            Return => ".done".into(),
            Unreachable => ".dead".into(),
            Drop {
                place: p,
                target,
                unwind: mir::UnwindAction::Unreachable,
                drop: None,
                async_fut: None,
                replace,
            } => format!(".drop {} {replace} {}", place(*p), target.as_u32()),
            SwitchInt { discr, targets } => {
                let arms = list(targets.iter().map(|(n, p)| format!("({n}, {})", p.as_u32())));
                format!(".switch ({}) {arms} {}", arg(tcx, discr), targets.otherwise().as_u32())
            }
            Assert { cond, expected, msg, target, unwind: mir::UnwindAction::Unreachable } => {
                assert!(matches!(
                    &**msg,
                    mir::AssertMessage::Overflow(mir::BinOp::Add | mir::BinOp::Sub, ..)
                        | mir::AssertMessage::BoundsCheck { .. }
                ));
                format!(".check ({}) {expected} {}", arg(tcx, cond), target.as_u32())
            }
            Call {
                func,
                args,
                destination,
                target,
                unwind: mir::UnwindAction::Unreachable,
                ..
            } => {
                assert!(matches!(func, mir::Operand::Constant(_)));
                let ty::FnDef(id, ga) = *func.ty(&body.local_decls, tcx).kind() else {
                    panic!("indirect call")
                };
                let inst = ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, ga)
                    .unwrap()
                    .unwrap();
                assert!(matches!(inst.def, ty::InstanceKind::Item(_)), "{inst:?}");
                let path = tcx.def_path_str(inst.def_id());
                let name = tcx.def_path_str_with_args(inst.def_id(), inst.args);
                let site = if tcx.def_path_str(id) == "core::ops::FnOnce::call_once" && MUTABLE {
                    assert!(matches!(tcx.def_kind(inst.def_id()), DefKind::Closure));
                    pending.push(inst);
                    ".apply".into()
                } else if let Some(role) = method(&path) {
                    pending.push(inst);
                    format!("(.invoke .{role})")
                } else if key != value && name == format!("<{value} as types::Value>::fixed_width")
                {
                    width_sites.insert((role, pc.as_u32()));
                    ".width".to_owned()
                } else {
                    format!(".{}", primitive(&path, &name, key))
                };
                targets.push(format!("({}, {})", pc.as_u32(), literal(&name)));
                let args = list(args.iter().map(|a| arg(tcx, &a.node)));
                if let Some(next) = target {
                    format!(
                        ".call {site} {args} {} {}",
                        destination.as_local().unwrap().as_u32(),
                        next.as_u32()
                    )
                } else {
                    assert_eq!(site, ".abort");
                    format!(".abort {args}")
                }
            }
            other => panic!("unexpected terminator {other:?}"),
        };
        code.push(format!("⟨{stmts}, {exit}⟩"));
    }
    (format!("[{}]", code.join(",\n   ")), list(targets.into_iter()))
}

#[derive(Default)]
struct Driver {
    bodies: BTreeMap<&'static str, (usize, String)>,
    definitions: String,
    value_widths: BTreeSet<(&'static str, u32)>,
}

impl Driver {
    fn visit<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        suffix: &str,
        ty: ty::Ty<'tcx>,
        key: &str,
        val: ty::Ty<'tcx>,
    ) {
        let value = val.to_string();
        let mut widths = BTreeSet::new();
        let env = TypingEnv::fully_monomorphized();
        let mut pending = Vec::new();
        for d in tcx.hir_crate_items(()).definitions() {
            if tcx.def_kind(d) != DefKind::AssocFn {
                continue;
            }
            let id = d.to_def_id();
            let path = tcx.def_path_str(id);
            let peek = super::PEEKS.contains(&path.as_str());
            if !peek && !root(&path) {
                continue;
            }
            let args = ty::GenericArgs::for_item(tcx, id, |param, _| match param.kind {
                ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
                // CursorMut's argument-position impl Borrow uses the same
                // type for both parameters of each u64 or slice instance.
                ty::GenericParamDefKind::Type { synthetic: true, .. } if MUTABLE => ty.into(),
                ty::GenericParamDefKind::Type { .. } => match param.name.as_str() {
                    "K" => ty.into(),
                    "V" => val.into(),
                    name => panic!("unexpected type parameter {name}"),
                },
                _ => panic!("unexpected parameter"),
            });
            let inst = ty::Instance::try_resolve(tcx, env, id, args).unwrap().unwrap();
            assert_eq!(inst.def_id(), id);
            // Keep the native range closure's indices stable. The public
            // cursor's peek methods have no corresponding range slot.
            if peek {
                pending.insert(0, inst);
            } else {
                pending.push(inst);
            }
        }
        assert_eq!(pending.len(), ROOTS);
        let mut seen = BTreeMap::new();
        let mut roles = BTreeSet::new();
        let mut checked = BTreeSet::new();
        let mut ids = Vec::new();
        while let Some(inst) = pending.pop() {
            let id = inst.def_id();
            let name = tcx.def_path_str_with_args(id, inst.args);
            if let Some(previous) = seen.insert(name.clone(), inst) {
                assert_eq!(previous, inst, "ambiguous instance {name}");
                continue;
            }
            assert!(matches!(inst.def, ty::InstanceKind::Item(_)));
            let role = method(&tcx.def_path_str(id)).unwrap();
            roles.insert(role);
            let mir = tcx.mir_drops_elaborated_and_const_checked(id.expect_local()).borrow();
            assert!(mir.phase == mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup));
            assert!(mir.injection_phase.is_none() && mir.tainted_by_errors.is_none());
            assert!(mir.coroutine.is_none() && mir.spread_arg.is_none());
            assert!(mir.local_decls.len() < 1000);
            let body = inst
                .try_instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    env,
                    ty::EarlyBinder::bind(mir.clone()),
                )
                .unwrap();
            // Descent takes &mut F, but the resolved fetch bodies read
            // through &F. The close proof observes the by-value receiver
            // in slot 1 through its implicit drop.
            if role == "fetch" {
                let receiver = body.local_decls[mir::Local::from_u32(1)].ty;
                let ty::Ref(_, closure, mir::Mutability::Not) = *receiver.kind() else {
                    panic!("expected shared fetch receiver for {name}");
                };
                assert!(matches!(closure.kind(), ty::Closure(def, _) if *def == id));
            } else if MUTABLE && role == "close" {
                let receiver = body.local_decls[mir::Local::from_u32(1)].ty;
                let ty::Adt(cursor, _) = *receiver.kind() else {
                    panic!("expected consuming close for {name}");
                };
                assert_eq!(tcx.def_path_str(cursor.did()), "table::CursorMut");
            }
            let types = list(body.local_decls.iter().map(|t| {
                let ty = t.ty;
                assert!(!ty.has_non_region_param() && !ty.has_non_region_infer());
                assert!(!ty.references_error() && !ty.has_escaping_bound_vars());
                check_layout(tcx, ty, &mut checked);
                literal(&ty.to_string())
            }));
            let mut local = BTreeSet::new();
            let (code, targets) = blocks(tcx, &body, key, &value, role, &mut local, &mut pending);
            if ty != val {
                // Check every closure specialization separately. Taking
                // the union alone could mask a call using K instead of V.
                let expected = match role {
                    "descend" => Some((role, 8)),
                    "entry" => Some((role, 2)),
                    _ => None,
                };
                assert_eq!(local, expected.into_iter().collect(), "widths for {name}");
                widths.extend(local);
            }
            let count = body.arg_count;
            if let Some((prev_count, prev_code)) = self.bodies.get(role) {
                assert_eq!(*prev_count, count);
                assert_eq!(prev_code, &code, "different value or control operands for {name}");
            } else {
                self.bodies.insert(role, (count, code));
            }
            let identity = literal(&name);
            let entry = format!("{suffix}{}", ids.len());
            self.definitions.push_str(&format!(
                "def {entry} : Instance :=\n  ⟨{identity}, .{role}, {count}, {types}, {targets}, {role}Code⟩\n\n"
            ));
            ids.push(entry);
        }
        assert_eq!(checked.len(), LAYOUTS, "checked layouts {checked:?}");
        if ty != val {
            assert!(!widths.is_empty());
            if self.value_widths.is_empty() {
                self.value_widths = widths;
            } else {
                assert_eq!(self.value_widths, widths);
            }
        }
        assert_eq!(ids.len(), INSTANCES);
        assert_eq!(roles.len(), METHODS);
        self.definitions
            .push_str(&format!("def {suffix} : List Instance := {}\n\n", list(ids.into_iter())));
    }
}

impl rustc_driver::Callbacks for Driver {
    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        assert!(tcx.dcx().has_errors().is_none());
        assert!(matches!(
            &tcx.sess.opts.target_triple,
            rustc_target::spec::TargetTuple::TargetTuple(t) if t == "x86_64-unknown-linux-gnu"
        ));
        assert_eq!(tcx.data_layout.pointer_size().bits(), 64);
        assert_eq!(tcx.sess.panic_strategy(), rustc_target::spec::PanicStrategy::Abort);
        assert!(tcx.sess.overflow_checks() && !tcx.sess.opts.debug_assertions);
        assert!(tcx.sess.opts.unstable_opts.mir_preserve_ub && !tcx.sess.ub_checks());
        assert_eq!(tcx.sess.mir_opt_level(), 0);
        assert_eq!(tcx.sess.opts.optimize, rustc_session::config::OptLevel::No);
        self.visit(tcx, "words", tcx.types.u64, "u64", tcx.types.u64);
        let bytes =
            ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty::Ty::new_slice(tcx, tcx.types.u8));
        self.visit(tcx, "slices", bytes, "&[u8]", bytes);
        if !MUTABLE {
            // Distinguish K::fixed_width from V::fixed_width by resolving
            // the same sites with distinct key and value types. A value
            // subtree stores units; the outer tree stores dynamic groups.
            let collection = tcx
                .hir_crate_items(())
                .definitions()
                .find(|&d| {
                    tcx.def_kind(d) == DefKind::Struct
                        && tcx.def_path_str(d.to_def_id())
                            == "tree_store::multimap_btree::DynamicCollection"
                })
                .unwrap();
            for (kind, ty, key) in [("Words", tcx.types.u64, "u64"), ("Slices", bytes, "&[u8]")] {
                let group =
                    ty::Ty::new_adt(tcx, tcx.adt_def(collection), tcx.mk_args(&[ty.into()]));
                let value = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, group);
                self.visit(tcx, &format!("member{kind}"), ty, key, tcx.types.unit);
                self.visit(tcx, &format!("group{kind}"), ty, key, value);
            }
        }
        assert!(tcx.dcx().has_errors().is_none());
        rustc_driver::Compilation::Stop
    }
}

pub(super) fn run() {
    let mut driver = Driver::default();
    rustc_driver::run_compiler(&std::env::args().collect::<Vec<_>>(), &mut driver);
    assert_eq!(driver.bodies.len(), METHODS);
    println!("prelude\nimport {PRELUDE}\n\nnamespace {MODULE}.Mir\n");
    for (role, (_, code)) in &driver.bodies {
        println!("def {role}Code : List Block :=\n  {code}\n");
    }
    println!("def code : Method → List Block");
    for role in driver.bodies.keys() {
        println!("  | .{role} => {role}Code");
    }
    println!("\ndef arity : Method → Nat");
    for (role, (count, _)) in &driver.bodies {
        println!("  | .{role} => {count}");
    }
    if !MUTABLE {
        println!("\ndef valueWidth : Method → Nat → Bool");
        for (role, pc) in driver.value_widths {
            println!("  | .{role}, {pc} => true");
        }
        println!("  | _, _ => false");
    }
    println!("\n{}end {MODULE}.Mir", driver.definitions);
}
