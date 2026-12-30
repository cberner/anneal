// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A test-only observer of the marker, branch and value flow of controllers.
//! Retain every block, call, normal edge, assertion and destructor. Follow
//! assignments and fields, identifying references with their referents. This
//! loses aliasing, moves, storage liveness, retags, types and borrow effects.
//! MirView.Matches checks this erasure on every controller. MirView.Frame
//! states the remaining local service and frame conditions. Neither proof
//! establishes Rust safety or admits a new body into a trusted Program.

use std::fmt::Write;

use rustc_middle::{
    mir::{self, AggregateKind, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind},
    ty::{self, TyCtxt},
};

fn quoted(s: &str) -> String {
    assert!(s.bytes().all(|b| b == b' ' || b.is_ascii_graphic()));
    format!("{s:?}")
}

fn list(xs: impl Iterator<Item = String>) -> String {
    format!("[{}]", xs.collect::<Vec<_>>().join(", "))
}

fn place(p: mir::Place<'_>) -> String {
    let mut fields = Vec::new();
    for e in p.projection {
        match e {
            ProjectionElem::Deref | ProjectionElem::Downcast(..) => {}
            ProjectionElem::Field(f, _) => fields.push(format!(".field {}", f.as_u32())),
            ProjectionElem::Index(i) => fields.push(format!(".index {}", i.as_u32())),
            // Packer::pack matches the final singleton child by slice
            // pattern. Admit just the forward index in this pattern.
            ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false } => {
                fields.push(".first".into());
            }
            _ => panic!("unmodeled projection {e:?}"),
        }
    }
    format!("⟨{}, {}⟩", p.local.as_u32(), list(fields.into_iter()))
}

fn operand(arg: &Operand<'_>) -> String {
    match arg {
        Operand::Move(p) | Operand::Copy(p) => format!(".read {}", place(*p)),
        Operand::Constant(c) => {
            if let mir::Const::Val(val, _) = c.const_
                && let Some(n) = val.try_to_scalar_int()
            {
                return format!(".lit {}", n.to_bits(n.size()));
            }
            format!(".name {}", quoted(&format!("{}", c.const_)))
        }
        _ => panic!("unmodeled operand {arg:?}"),
    }
}

fn rhs(tcx: TyCtxt<'_>, r: &Rvalue<'_>) -> String {
    match r {
        Rvalue::Use(op, _) => format!(".use ({})", operand(op)),
        Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) => {
            format!(".mutRef {}", place(*p))
        }
        Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) => {
            format!(".use (.read {})", place(*p))
        }
        Rvalue::RawPtr(kind, p) => {
            format!(".op {} [.read {}]", quoted(&format!("RawPtr({kind:?})")), place(*p))
        }
        Rvalue::Cast(kind, arg, _) => {
            format!(".op {} [{}]", quoted(&format!("Cast({kind:?})")), operand(arg))
        }
        Rvalue::Discriminant(p) => format!(".tag {}", place(*p)),
        Rvalue::Repeat(arg, count) => {
            format!(".op {} [{}]", quoted(&format!("Repeat({count})")), operand(arg))
        }
        Rvalue::BinaryOp(op, args) => {
            format!(".op \"{op:?}\" [{}, {}]", operand(&args.0), operand(&args.1))
        }
        Rvalue::UnaryOp(op, arg) => format!(".op \"{op:?}\" [{}]", operand(arg)),
        Rvalue::Aggregate(agg, args) => {
            let name = match &**agg {
                AggregateKind::Tuple => "tuple".to_string(),
                AggregateKind::Array(_) => "array".to_string(),
                AggregateKind::Adt(id, v, ..) => {
                    tcx.def_path_str(tcx.adt_def(*id).variant(*v).def_id)
                }
                AggregateKind::Closure(id, _) => tcx.def_path_str(*id),
                _ => panic!("unmodeled aggregate {agg:?}"),
            };
            format!(".op {} {}", quoted(&name), list(args.iter().map(operand)))
        }
        _ => panic!("unmodeled rvalue {r:?}"),
    }
}

fn edge(tcx: TyCtxt<'_>, t: &TerminatorKind<'_>) -> String {
    match t {
        TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            unwind: mir::UnwindAction::Unreachable,
            ..
        } => {
            let Operand::Constant(c) = func else { panic!("indirect call {func:?}") };
            let ty::FnDef(id, _) = *c.const_.ty().kind() else { panic!("call {func:?}") };
            assert!(destination.projection.is_empty());
            let target = target.map_or("none".into(), |bb| format!("(some {})", bb.as_u32()));
            format!(
                ".call {} {} {} {target}",
                quoted(&tcx.def_path_str(id)),
                list(args.iter().map(|a| operand(&a.node))),
                destination.local.as_u32()
            )
        }
        TerminatorKind::Assert {
            cond,
            expected,
            target,
            unwind: mir::UnwindAction::Unreachable,
            ..
        } => format!(".check ({}) {expected} {}", operand(cond), target.as_u32()),
        TerminatorKind::Drop {
            place: p, target, unwind: mir::UnwindAction::Unreachable, ..
        } => format!(".drop {} {}", place(*p), target.as_u32()),
        TerminatorKind::SwitchInt { discr, targets } => {
            let arms = list(targets.iter().map(|(n, bb)| format!("({n}, {})", bb.as_u32())));
            format!(".switch ({}) {arms} {}", operand(discr), targets.otherwise().as_u32())
        }
        TerminatorKind::Goto { target } => format!(".jump {}", target.as_u32()),
        TerminatorKind::Return => ".done".to_string(),
        TerminatorKind::Unreachable => ".unreachable".to_string(),
        _ => panic!("unmodeled terminator {t:?}"),
    }
}

// Discriminants drive both the setter and the two dispatch switches.
// Use the enum of the actual argument, including for derived equality.
pub fn tags<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>, name: &str) -> String {
    let ty::Adt(adt, _) = ty.peel_refs().kind() else { panic!("expected enum {ty:?}") };
    assert!(adt.is_enum());
    let data = list(adt.discriminants(tcx).map(|(idx, value)| {
        let variant = adt.variant(idx);
        assert!(variant.fields.is_empty());
        format!("({}, {})", quoted(&tcx.def_path_str(variant.def_id)), value.val)
    }));
    format!("def {name}Tags : List (String × Nat) := {data}\n\n")
}

pub fn emit(tcx: TyCtxt<'_>, body: &mir::Body<'_>, name: &str, path: &str) -> String {
    assert_eq!(body.phase, mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup));
    assert!(name.bytes().all(|b| b.is_ascii_alphanumeric()));
    let mut blocks = Vec::new();
    for b in body.basic_blocks.iter() {
        assert!(!b.is_cleanup);
        let statements = b.statements.iter().filter_map(|s| match &s.kind {
            StatementKind::Assign(a) => {
                let op = if a.0.projection.is_empty() {
                    format!(".bind {}", a.0.local.as_u32())
                } else {
                    format!(".store {}", place(a.0))
                };
                Some(format!("{op} ({})", rhs(tcx, &a.1)))
            }
            StatementKind::StorageDead(_)
            | StatementKind::StorageLive(_)
            | StatementKind::PlaceMention(_) => None,
            other => panic!("unmodeled statement {other:?}"),
        });
        blocks.push(format!("  ⟨{}, {}⟩", list(statements), edge(tcx, &b.terminator().kind)));
    }
    // Flow.fetch indexes 16 blocks at a time. Give groups their own
    // declarations for large bodies such as insert_helper to stay within
    // Lean's default elaboration limits.
    let mut out = String::new();
    let groups = blocks.chunks(16).enumerate().map(|(i, group)| {
        let text = format!("[\n{}]", group.join(",\n"));
        if blocks.len() <= 192 {
            return text;
        }
        let label = format!("{name}_blocks_{i}");
        writeln!(out, "def {label} : List Block := {text}\n").unwrap();
        label
    });
    let table = list(groups);
    writeln!(out, "def {name} : Body := ⟨{}, {}, {table}⟩\n", quoted(path), body.arg_count)
        .unwrap();
    out
}
