// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Export the value operands of redb's relocation methods for RelocStep.
//! RelocProgram checks the projected values and control flow against
//! both native captures. This driver also projects the bodies of three
//! allocator services. The choice of inputs and the contracts for the
//! external operations remain part of the specification review.
//!
//! Run from the same digest-checked source tree as the layout request at
//! cberner/redb c64caaa41b960e0daa5bb3e06e91f88387c39dda. Use
//! nightly-2026-05-31 (f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1) with
//! rustc-dev and the sysroot library directory on the dynamic library path.
//!
//! rustc --edition 2024 -L native="$sysroot/lib" "$R/reloc_mir.rs" \
//!   -o "$out/project"
//! "$out/project" src/lib.rs --crate-name=redb --crate-type=lib \
//!   --edition=2024 --sysroot="$sysroot" --target=x86_64-unknown-linux-gnu \
//!   -Cpanic=abort --emit=metadata,obj -Copt-level=0 -Cdebug-assertions=no \
//!   -Coverflow-checks=yes -Zmir-preserve-ub -Zmir-opt-level=0 \
//!   -Zallow-features= --out-dir="$out" \
//!   >"$out/RelocInput.lean"

#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;

use std::collections::BTreeMap;

use rustc_abi::Size;
use rustc_hir::def::DefKind;
use rustc_middle::{
    mir::{
        self,
        interpret::{AllocRange, GlobalAlloc, Scalar},
    },
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv, adjustment::PointerCoercion},
};

// Keep list literals small enough for the pinned specification parser.
fn joined(xs: &[String], sep: &str) -> String {
    match xs {
        [] => "[]".into(),
        _ => xs
            .chunks(24)
            .map(|chunk| format!("[{}]", chunk.join(sep)))
            .collect::<Vec<_>>()
            .join(" ++\n   "),
    }
}

fn list(xs: impl Iterator<Item = String>) -> String {
    joined(&xs.collect::<Vec<_>>(), ", ")
}

// Only fixed constructor names and numbers enter the syntax. Refuse
// quotes, escapes, controls and non-ASCII before emitting string data.
fn literal(s: &str) -> String {
    assert!(s.bytes().all(|b| (b' '..=b'~').contains(&b) && !matches!(b, b'\\' | b'"')));
    format!("\"{s}\"")
}

fn place(p: mir::Place<'_>) -> String {
    use mir::ProjectionElem::*;
    let parts = list(p.projection.iter().map(|part| match part {
        Deref => ".deref".into(),
        Field(f, _) => format!(".field {}", f.as_u32()),
        Downcast(_, v) => format!(".variant {}", v.as_u32()),
        Index(i) => format!(".index {}", i.as_u32()),
        _ => panic!("unexpected place {p:?}"),
    }));
    format!("⟨{}, {parts}⟩", p.local.as_u32())
}

// The tag assertion in BranchMutator::new compares with a promoted &u8.
// Read the initialized byte at the actual constant pointer.
fn promoted<'tcx>(tcx: TyCtxt<'tcx>, c: &mir::ConstOperand<'tcx>) -> u8 {
    let v = c.const_.eval(tcx, TypingEnv::fully_monomorphized(), c.span).unwrap();
    let mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) = v else { panic!("expected pointer") };
    let (prov, offset) = ptr.prov_and_relative_offset();
    let GlobalAlloc::Memory(a) = tcx.global_alloc(prov.alloc_id()) else {
        panic!("expected memory")
    };
    let a = a.inner();
    assert_eq!(a.mutability, mir::Mutability::Not);
    let start = usize::try_from(offset.bytes()).unwrap();
    assert!(start < a.len() && a.init_mask().get(offset));
    let range = AllocRange { start: offset, size: Size::from_bytes(1) };
    assert!(a.provenance().range_empty(range, &tcx));
    a.inspect_with_uninit_and_ptr_outside_interpreter(start..start + 1)[0]
}

fn arg<'tcx>(tcx: TyCtxt<'tcx>, op: &mir::Operand<'tcx>) -> String {
    match op {
        mir::Operand::Copy(p) => format!(".copy {}", place(*p)),
        mir::Operand::Move(p) => format!(".move {}", place(*p)),
        mir::Operand::Constant(c) if c.const_.ty().is_unit() => ".unit".into(),
        mir::Operand::Constant(c) => match c.const_.ty().kind() {
            ty::Bool | ty::Uint(ty::UintTy::U64 | ty::UintTy::U128 | ty::UintTy::Usize) => {
                let n =
                    c.const_.try_eval_scalar_int(tcx, TypingEnv::fully_monomorphized()).unwrap();
                format!(".bits {}", n.to_bits_unchecked())
            }
            ty::Ref(_, ty, mir::Mutability::Not) if *ty == tcx.types.u8 => {
                format!(".byteRef {}", promoted(tcx, c))
            }
            _ => panic!("unexpected constant {c:?}"),
        },
        _ => panic!("unexpected operand {op:?}"),
    }
}

fn expr<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, rv: &mir::Rvalue<'tcx>) -> String {
    use mir::Rvalue::*;
    let operand = |op: &mir::Operand<'tcx>| arg(tcx, op);
    match rv {
        Use(x, retag) => format!(".use ({}) {}", operand(x), retag.yes()),
        Ref(_, kind, p) => {
            let mutable = match kind {
                mir::BorrowKind::Shared => false,
                mir::BorrowKind::Mut { .. } => true,
                _ => panic!("unexpected borrow {kind:?}"),
            };
            format!(".borrow {} {mutable}", place(*p))
        }
        RawPtr(mir::RawPtrKind::FakeForPtrMetadata, p) => format!(".metadataPtr {}", place(*p)),
        UnaryOp(mir::UnOp::PtrMetadata, x) => format!(".len ({})", operand(x)),
        Cast(mir::CastKind::IntToInt, x, dst) => {
            assert_eq!(x.ty(&body.local_decls, tcx), tcx.types.u16);
            assert_eq!(*dst, tcx.types.usize);
            format!(".widen ({})", operand(x))
        }
        Cast(mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _), x, dst) => {
            let src = x.ty(&body.local_decls, tcx);
            assert!(matches!(src.to_string().as_str(), "&[u8; 16]" | "&[u8; 8]"));
            assert_eq!(dst.to_string(), "&[u8]");
            format!(".unsize ({})", operand(x))
        }
        Discriminant(p) => format!(".variant {}", place(*p)),
        BinaryOp(op, pair) => {
            let kind = match op {
                mir::BinOp::AddWithOverflow => "add",
                mir::BinOp::MulWithOverflow => "mul",
                mir::BinOp::Eq => "eq",
                mir::BinOp::Lt => "lt",
                mir::BinOp::Le => "le",
                mir::BinOp::Ge => "ge",
                _ => panic!("unexpected binary op {op:?}"),
            };
            let ty = if kind == "eq" { tcx.types.u8 } else { tcx.types.usize };
            assert_eq!(pair.0.ty(&body.local_decls, tcx), ty);
            assert_eq!(pair.1.ty(&body.local_decls, tcx), ty);
            format!(".binary .{kind} ({}) ({})", operand(&pair.0), operand(&pair.1))
        }
        Aggregate(kind, fields) => {
            let shape = match &**kind {
                mir::AggregateKind::Tuple => ".tuple".into(),
                mir::AggregateKind::Adt(id, v, _, _, None) => {
                    let adt = tcx.adt_def(*id);
                    let path = tcx.def_path_str(*id);
                    match path.as_str() {
                        "core::option::Option"
                        | "core::result::Result"
                        | "tree_store::page_store::base::PageHint"
                        | "core::panicking::AssertKind" => {
                            assert!(adt.is_enum());
                            assert_eq!(
                                adt.discriminant_for_variant(tcx, *v).val,
                                u128::from(v.as_u32())
                            );
                            format!("(.tagged {})", v.as_u32())
                        }
                        "tree_store::btree::UntypedBtreeMut"
                        | "tree_store::btree_base::BtreeHeader"
                        | "tree_store::btree_base::BranchAccessor"
                        | "tree_store::btree_base::BranchMutator"
                        | "core::ops::Range" => {
                            assert!(adt.is_struct());
                            ".record".into()
                        }
                        _ => panic!("unexpected aggregate {path}"),
                    }
                }
                _ => panic!("unexpected aggregate {kind:?}"),
            };
            format!(".fields {shape} {}", list(fields.iter().map(operand)))
        }
        _ => panic!("unexpected expression {rv:?}"),
    }
}

// Key the projection by the resolved callee, including type arguments.
// The compiler names remain available alongside the closed operation set.
fn site(name: &str, key: &str) -> &'static str {
    let n = "tree_store::page_store::base::PageNumber";
    let list = format!("alloc::vec::Vec<{n}>");
    let queue = format!("sync::spin::Mutex<{list}>");
    let arc = format!("alloc::sync::Arc<{queue}>");
    let guard = format!("sync::spin::MutexGuard<'_, {list}>");
    let page = "tree_store::page_store::base::PageImpl";
    let writer = "tree_store::page_store::base::PageMut<'_>";
    let accessor = format!("tree_store::btree_base::BranchAccessor::<'_, {page}>::");
    if let Some(method) = name.strip_prefix(&accessor) {
        return match method {
            "new" => "openReader",
            "num_keys" => "readCount",
            "count_children" => "childCount",
            "child_page" => "childPage",
            _ => panic!("unexpected accessor {name}"),
        };
    }
    for result in [page, writer, "bool", &format!("core::option::Option<({n}, u128)>")] {
        let ty = format!("core::result::Result<{result}, error::StorageError>");
        if name == format!("<{ty} as core::ops::Try>::branch") {
            return "branch";
        }
        let residual = "core::result::Result<core::convert::Infallible, error::StorageError>";
        if name == format!("<{ty} as core::ops::FromResidual<{residual}>>::from_residual") {
            return "residual";
        }
    }
    let allocator = "tree_store::page_store::page_manager::PageAllocator";
    let mem = "tree_store::page_store::page_manager::TransactionalMemory";
    let set = "tree_store::page_store::page_manager::UncommittedPages";
    match name {
        "tree_store::btree::UntypedBtreeMut::new" => "newTree",
        "tree_store::btree::UntypedBtreeMut::get_root" => "getRoot",
        "tree_store::btree::UntypedBtreeMut::relocate" => "untyped",
        "tree_store::btree::UntypedBtreeMut::relocate_helper" => "helper",
        "tree_store::btree_base::BtreeHeader::new" => "header",
        "tree_store::btree_base::BranchMutator::<'_>::new" => "openWriter",
        "tree_store::btree_base::BranchMutator::<'_>::num_keys" => "writeCount",
        "tree_store::btree_base::BranchMutator::<'_>::write_child_page" => "writeChild",
        "tree_store::page_store::base::PageTracker::ignore" => "ignoreTracker",
        "tree_store::page_store::base::PageNumber::serialized_size" => "pageSize",
        "tree_store::page_store::base::PageNumber::to_le_bytes" => "encode",
        "tree_store::page_store::base::PageNumber::from_le_bytes" => "decode",
        "<core::ops::Range<usize> as core::iter::IntoIterator>::into_iter" => "iter",
        "core::iter::range::<impl core::iter::Iterator for core::ops::Range<usize>>::next" => {
            "next"
        }
        "core::mem::size_of::<u64>" => "wordSize",
        "core::mem::size_of::<u128>" => "sumSize",
        "core::num::<impl u16>::from_le_bytes" => "read16",
        "core::num::<impl u128>::to_le_bytes" => "write128",
        "core::slice::<impl [u8]>::copy_from_slice" => "copySlice",
        "core::slice::index::<impl core::ops::Index<core::ops::Range<usize>> for [u8]>::index" => {
            "index"
        }
        "core::slice::index::<impl core::ops::IndexMut<core::ops::Range<usize>> for [u8]>::index_mut" => {
            "indexMut"
        }
        "<&[u8] as core::convert::TryInto<[u8; 2]>>::try_into" => "array2",
        "<&[u8] as core::convert::TryInto<[u8; 8]>>::try_into" => "array8",
        "core::result::Result::<[u8; 2], core::array::TryFromSliceError>::unwrap" => "unwrap2",
        "core::result::Result::<[u8; 8], core::array::TryFromSliceError>::unwrap" => "unwrap8",
        _ if name == format!("tree_store::btree::BtreeMut::<{key}, {key}>::get_root") => {
            "typedRoot"
        }
        _ if name == format!("<{key} as types::Value>::fixed_width") => "width",
        _ if name == format!("<{allocator} as core::clone::Clone>::clone") => "cloneAllocator",
        _ if name == format!("<{arc} as core::clone::Clone>::clone") => "cloneQueue",
        _ if name == format!("<alloc::sync::Arc<{mem}> as core::ops::Deref>::deref") => {
            "derefMemory"
        }
        _ if name == format!("<alloc::sync::Arc<{set}> as core::ops::Deref>::deref") => "derefSet",
        _ if name == format!("{mem}::get_page") => "txPage",
        _ if name == format!("{mem}::get_page_mut::<'_>") => "txMut",
        _ if name == format!("{mem}::free") => "txFree",
        _ if name == format!("{set}::remove") => "remove",
        _ if name == format!("{allocator}::get_page") => "getPage",
        _ if name == format!("{allocator}::get_page_mut::<'_>") => "getMut",
        _ if name == format!("{allocator}::free_if_uncommitted") => "free",
        _ if name == format!("<{page} as tree_store::page_store::base::Page>::memory") => "memory",
        "tree_store::page_store::base::PageMut::<'_>::memory_mut" => "memoryMut",
        _ if name
            == format!("<{writer} as tree_store::page_store::base::Page>::get_page_number") =>
        {
            "number"
        }
        _ if name == format!("alloc::collections::BTreeMap::<{n}, {n}>::get::<{n}>") => "lookup",
        _ if name == format!("<{arc} as core::ops::Deref>::deref") => "lockRef",
        _ if name == format!("sync::spin::Mutex::<{list}>::lock") => "lock",
        _ if name
            == format!(
                "core::result::Result::<{guard}, sync::spin::PoisonError<{guard}>>::unwrap"
            ) =>
        {
            "unlockResult"
        }
        _ if name == format!("<{guard} as core::ops::DerefMut>::deref_mut") => "listRef",
        _ if name == format!("alloc::vec::Vec::<{n}>::push") => "push",
        _ if name == format!("core::option::Option::<{n}>::unwrap") => "unwrapPage",
        _ => panic!("unknown callee {name}"),
    }
}

fn blocks<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, key: &str) -> (String, String) {
    use mir::{StatementKind as S, TerminatorKind::*};
    let mut names = Vec::new();
    let mut code = Vec::new();
    for (pc, block) in body.basic_blocks.iter_enumerated() {
        assert!(!block.is_cleanup);
        let stmts = list(block.statements.iter().map(|s| match &s.kind {
            S::Assign(a) => format!(".bind {} ({})", place(a.0), expr(tcx, body, &a.1)),
            S::StorageLive(i) => format!(".live {}", i.as_u32()),
            S::StorageDead(i) => format!(".dead {}", i.as_u32()),
            S::PlaceMention(p) => format!(".mention {}", place(**p)),
            _ => panic!("unexpected statement {s:?}"),
        }));
        let exit = match &block.terminator().kind {
            Goto { target } => format!(".jump {}", target.as_u32()),
            Return => ".return_".into(),
            Unreachable => ".unreachable_".into(),
            SwitchInt { discr, targets } => {
                let arms = list(targets.iter().map(|(k, i)| format!("({k}, {})", i.as_u32())));
                format!(".switch ({}) {arms} {}", arg(tcx, discr), targets.otherwise().as_u32())
            }
            Assert { cond, expected, msg, target, unwind: mir::UnwindAction::Unreachable } => {
                assert!(matches!(
                    &**msg,
                    mir::AssertMessage::Overflow(mir::BinOp::Add | mir::BinOp::Mul, ..)
                        | mir::AssertMessage::BoundsCheck { .. }
                ));
                format!(".check ({}) {expected} {}", arg(tcx, cond), target.as_u32())
            }
            Drop {
                place: p,
                target,
                unwind: mir::UnwindAction::Unreachable,
                drop: None,
                async_fut: None,
                replace: false,
            } => format!(".drop {} {}", place(*p), target.as_u32()),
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
                let env = TypingEnv::fully_monomorphized();
                let callee = ty::Instance::try_resolve(tcx, env, id, ga).unwrap().unwrap();
                assert!(matches!(callee.def, ty::InstanceKind::Item(_)));
                let name = tcx.def_path_str_with_args(callee.def_id(), callee.args);
                names.push(format!("({}, {})", pc.as_u32(), literal(&name)));
                if let Some(next) = target {
                    let f = site(&name, key);
                    let xs = list(args.iter().map(|x| arg(tcx, &x.node)));
                    let dst = destination.as_local().unwrap().as_u32();
                    format!(".call .{f} {xs} {dst} {}", next.as_u32())
                } else {
                    // The interpreter has no successful step for a panic.
                    assert!(matches!(
                        name.as_str(),
                        "core::panicking::panic" | "core::panicking::assert_failed::<u8, u8>"
                    ));
                    ".halted".into()
                }
            }
            other => panic!("unexpected terminator {other:?}"),
        };
        code.push(format!("⟨{stmts}, {exit}⟩"));
    }
    (joined(&code, ",\n   "), list(names.into_iter()))
}

#[derive(Default)]
struct Driver {
    input: BTreeMap<&'static str, String>,
}

impl rustc_driver::Callbacks for Driver {
    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        assert!(tcx.dcx().has_errors().is_none());
        let env = TypingEnv::fully_monomorphized();
        let bytes =
            ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty::Ty::new_slice(tcx, tcx.types.u8));
        let page = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| {
                tcx.def_kind(*d) == DefKind::Struct
                    && tcx.def_path_str(d.to_def_id()) == "tree_store::page_store::base::PageImpl"
            })
            .unwrap();
        let page_ty = ty::Ty::new_adt(tcx, tcx.adt_def(page), ty::GenericArgs::empty());

        for d in tcx.hir_crate_items(()).definitions() {
            if tcx.def_kind(d) != DefKind::AssocFn {
                continue;
            }
            let id = d.to_def_id();
            let path = tcx.def_path_str(id);
            let (base, arity) = match path.as_str() {
                "<u64 as types::Value>::fixed_width" => ("widthWord", 0),
                "<&[u8] as types::Value>::fixed_width" => ("widthBytes", 0),
                "tree_store::page_store::page_manager::PageAllocator::get_page" => ("getPage", 3),
                "tree_store::page_store::page_manager::PageAllocator::get_page_mut" => {
                    ("getMut", 2)
                }
                "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted" => {
                    ("freePage", 3)
                }
                "tree_store::btree::BtreeMut::<K, V>::relocate" => ("typed", 2),
                "tree_store::btree::BtreeMut::<K, V>::get_root" => ("typedRoot", 1),
                "tree_store::btree::UntypedBtreeMut::new" => ("newTree", 5),
                "tree_store::btree::UntypedBtreeMut::get_root" => ("getRoot", 1),
                "tree_store::btree::UntypedBtreeMut::relocate" => ("untyped", 2),
                "tree_store::btree::UntypedBtreeMut::relocate_helper" => ("helper", 3),
                "tree_store::btree_base::BtreeHeader::new" => ("header", 3),
                "tree_store::btree_base::BranchAccessor::<'b, T>::new" => ("openReader", 2),
                "tree_store::btree_base::BranchAccessor::<'b, T>::num_keys" => ("readCount", 1),
                "tree_store::btree_base::BranchAccessor::<'b, T>::count_children" => {
                    ("childCount", 1)
                }
                "tree_store::btree_base::BranchAccessor::<'b, T>::child_page" => ("childPage", 2),
                "tree_store::btree_base::BranchMutator::<'b>::new" => ("openWriter", 1),
                "tree_store::btree_base::BranchMutator::<'b>::num_keys" => ("writeCount", 1),
                "tree_store::btree_base::BranchMutator::<'b>::write_child_page" => {
                    ("writeChild", 4)
                }
                _ => continue,
            };
            let body = tcx.mir_drops_elaborated_and_const_checked(d).borrow();
            assert!(body.phase == mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup));
            assert!(body.injection_phase.is_none() && body.tainted_by_errors.is_none());
            assert_eq!(body.arg_count, arity);
            assert!(body.local_decls.len() < 1000);
            assert!(body.coroutine.is_none() && body.spread_arg.is_none());

            let typed = matches!(base, "typed" | "typedRoot");
            let keys = [("Word", "u64", tcx.types.u64), ("Bytes", "&[u8]", bytes)];
            let other = [("", "", page_ty)];
            let variants = if typed { keys.as_slice() } else { other.as_slice() };
            let mut shared = None;
            let mut methods = String::new();
            for &(suffix, key, ty) in variants {
                let args = ty::GenericArgs::for_item(tcx, id, |param, _| match param.kind {
                    ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
                    ty::GenericParamDefKind::Type { .. }
                        if typed || path.contains("BranchAccessor") =>
                    {
                        ty.into()
                    }
                    _ => panic!("unexpected parameter of {path}"),
                });
                let inst = ty::Instance::try_resolve(tcx, env, id, args).unwrap().unwrap();
                assert_eq!(inst.def_id(), id);
                assert!(matches!(inst.def, ty::InstanceKind::Item(_)));
                let b = inst
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        env,
                        ty::EarlyBinder::bind(body.clone()),
                    )
                    .unwrap();
                let identity = literal(&tcx.def_path_str_with_args(id, inst.args));
                let decls = list(b.local_decls.iter().map(|local| {
                    let t = local.ty;
                    assert!(!t.has_non_region_param() && !t.has_non_region_infer());
                    assert!(!t.references_error() && !t.has_escaping_bound_vars());
                    literal(&t.to_string())
                }));
                let (code, calls) = blocks(tcx, &b, key);
                if let Some(first) = &shared {
                    assert_eq!(first, &code, "different operands or control flow for {path}");
                } else {
                    shared = Some(code);
                }
                methods.push_str(&format!(
                    "def {base}{suffix} : Instance :=\n  \
                     ⟨{identity}, {decls}, {calls}, {arity}, {base}Code⟩\n\n"
                ));
            }
            let source =
                format!("def {base}Code : List Block :=\n  {}\n\n{methods}", shared.unwrap());
            assert!(self.input.insert(base, source).is_none());
        }
        assert!(tcx.dcx().has_errors().is_none());
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    let mut driver = Driver::default();
    rustc_driver::run_compiler(&std::env::args().collect::<Vec<_>>(), &mut driver);
    assert_eq!(driver.input.len(), 19);
    println!("prelude\nimport RelocCode\n\nnamespace Reloc.Input\n");
    for body in driver.input.values() {
        print!("{body}");
    }
    println!("end Reloc.Input");
}
