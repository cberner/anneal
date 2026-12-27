// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Diagnostics for failed capture. Retry each MIR site independently. No
//! translated value or synthetic placeholder from this pass can enter the
//! program, the callee queues, or any verification artifact.

use std::collections::BTreeMap;

use rustc_middle::{
    mir::{self, MirPhase, RuntimePhase, visit::Visitor},
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::Span;
use serde::Serialize;

use super::{
    FnPtrCollector, RawTerminator, UnwindMode,
    closures::ClosureTemps,
    compute_panic_format_erasure, drops,
    expand::{Expansion, expand_library_calls},
    mentioned_locals, promote_box_as_ref, statement_with_fn_ptrs, terminator, with_aliasing_mode,
};
use crate::ir;

#[derive(Debug, Serialize)]
struct Site {
    site: String,
    location: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    callee: Option<String>,
    reason: String,
}

#[derive(Debug, Default, Serialize)]
pub(crate) struct Report {
    by_item: BTreeMap<String, Vec<Site>>,
    by_reason: BTreeMap<String, usize>,
}

// SourceInfo carries "The source span for the AST pertaining to this MIR
// entity." Point at the invocation in user code for macro expansions.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L832-L846
fn location(tcx: TyCtxt<'_>, span: Span) -> Option<String> {
    let span = span.source_callsite();
    (!span.is_dummy()).then(|| tcx.sess.source_map().span_to_diagnostic_string(span))
}

impl Report {
    /// Keep the original refusal for item-level checks (e.g. unsupported
    /// ABIs) and cross-site checks that need a fully translated body. A
    /// refusal already explained by a site must count only once.
    pub(crate) fn complete(&mut self, tcx: TyCtxt<'_>, items: &[ir::Unsupported]) {
        let defs: BTreeMap<_, _> =
            tcx.iter_local_def_id().map(|def| (def.local_def_index.as_u32(), def)).collect();
        for item in items {
            let sites = self.by_item.entry(item.path.clone()).or_default();
            if sites.iter().any(|s| {
                s.reason == item.reason || format!("{}: {}", s.site, s.reason) == item.reason
            }) {
                continue;
            }
            sites.push(Site {
                site: "item".into(),
                // Failed instantiations and non-local vtable entries use 0 as
                // a sentinel. The crate root is unrelated to these refusals.
                location: if item.def_id == 0 {
                    None
                } else {
                    defs.get(&item.def_id).and_then(|def| location(tcx, tcx.def_span(*def)))
                },
                callee: None,
                reason: item.reason.clone(),
            });
        }
        for site in self.by_item.values_mut().flatten() {
            // Fragment validation names the local in the error itself.
            // Keep its number in the site, so the same refused type in
            // different local slots contributes to a single reason.
            if site.site.starts_with("local ") {
                site.reason = site.reason.replacen(&site.site, "local", 1);
            }
            if site.reason.starts_with("unsupported slice iterator use of ") {
                site.reason = "unsupported slice iterator use".into();
            }
            *self.by_reason.entry(site.reason.clone()).or_default() += 1;
        }
    }

    pub(crate) fn probe<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        path: &str,
        body: &mir::Body<'tcx>,
        env: TypingEnv<'tcx>,
        mode: ir::AliasingMode,
    ) {
        if body.phase != MirPhase::Runtime(RuntimePhase::PostCleanup)
            || body.injection_phase.is_some()
            || body.tainted_by_errors.is_some()
            || body.coroutine.is_some()
            || body.spread_arg.is_some()
        {
            return;
        }
        let sites = self.by_item.entry(path.to_owned()).or_default();
        with_aliasing_mode(mode, || {
            let expansion = expand_library_calls(tcx, env, body);
            probe_sites(tcx, &expansion, env, mode, sites);
        });
    }
}

/// The validated cleanup blocks of a Rust-ABI `body`, for [`unwind_mode`].
fn cleanup_blocks(body: &mir::Body<'_>, abort: bool) -> Result<Vec<bool>, String> {
    if abort {
        drops::validate_dead_cleanup_blocks(&body.basic_blocks)
    } else {
        drops::validate_unwind_cleanup_blocks(&body.basic_blocks)
    }
}

fn unwind_mode(cleanup: &Result<Vec<bool>, String>, abort: bool) -> UnwindMode<'_> {
    match cleanup {
        Ok(blocks) if abort => UnwindMode::EraseDeadCleanup(blocks),
        Ok(blocks) => UnwindMode::LiveCleanup(blocks),
        Err(_) => UnwindMode::RefuseCleanup,
    }
}

/// The blocks of `body` that extraction would capture as a block that faults,
/// had it not refused `body` for another reason. There is no captured body
/// here, so this may only choose between diagnostics
/// ([`super::ExtractedBody::faulting_blocks`] serves for the rest).
pub(crate) fn predicted_faulting_blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Vec<bool> {
    let abort = !tcx.sess.panic_strategy().unwinds();
    let cleanup = cleanup_blocks(body, abort);
    match compute_panic_format_erasure(tcx, env, body, unwind_mode(&cleanup, abort)) {
        Ok(erasure) => super::faulting::blocks(
            body,
            |block| erasure.erased_blocks[block],
            |block| {
                erasure.abort_terminators[block].is_some()
                    || erasure.panic_sequences[block].is_some()
            },
        ),
        Err(_) => Vec::new(),
    }
}

fn probe_sites<'tcx>(
    tcx: TyCtxt<'tcx>,
    expansion: &Expansion<'_, 'tcx>,
    env: TypingEnv<'tcx>,
    mode: ir::AliasingMode,
    sites: &mut Vec<Site>,
) {
    let body = &*expansion.body;
    // Mirror the cleanup and formatting exclusions of body_inner_in_mode.
    // A failed setup remains an item refusal. In that case no erasure is
    // justified, so still check the independent sites in the original MIR.
    let abort = !tcx.sess.panic_strategy().unwinds();
    let cleanup = cleanup_blocks(body, abort);
    let unwind = unwind_mode(&cleanup, abort);
    let erasure = compute_panic_format_erasure(tcx, env, body, unwind).ok();
    let mentioned = erasure.as_ref().map(|e| mentioned_locals(body, e));
    // Preserve indices for IR checks, even after a local refusal. No
    // operation depending on a missing type may use the padding value.
    let mut local_tys = vec![ir::Ty::Unit; body.local_decls.len()];
    let mut missing = vec![false; body.local_decls.len()];
    // Check the receiver before the result. A borrowed Bound result
    // needs the first parameter's exact type, even in a site report.
    let mut locals = body.local_decls.iter_enumerated();
    let result = locals.next();
    let first = locals.next();
    for (local, decl) in first.into_iter().chain(result).chain(locals) {
        let idx = local.as_usize();
        if erasure.as_ref().is_some_and(|e| e.never_locals[idx]) {
            local_tys[idx] = ir::Ty::Never;
            continue;
        }
        if erasure.as_ref().is_some_and(|e| e.erased_locals[idx]) {
            continue;
        }
        let used = mentioned.as_ref().is_none_or(|m| m[idx]);
        let check = super::local_decl_ty(tcx, decl.ty, idx, body, used).and_then(|t| {
            check_fragment(t.clone(), idx, body.arg_count, mode, local_tys.get(1))?;
            Ok(t)
        });
        match check {
            Ok(t) => local_tys[idx] = t,
            Err(reason) => {
                missing[idx] = true;
                let library = library_site(tcx, expansion, expansion.local_origin(local), &reason);
                sites.push(library.unwrap_or_else(|| Site {
                    site: format!("local {local:?}"),
                    location: location(tcx, decl.source_info.span),
                    callee: None,
                    reason,
                }));
            }
        }
    }
    for (loc, reason) in super::calls::iter_use_errors(tcx, env, body, &local_tys) {
        let block = &body.basic_blocks[loc.block];
        if let Some(stmt) = block.statements.get(loc.statement_index) {
            sites.push(stmt_site(tcx, expansion, loc.block, loc.statement_index, stmt, reason));
        } else if let Some(term) = &block.terminator {
            sites.push(term_site(tcx, expansion, loc.block, term, reason));
        }
    }
    let mut blocks = Vec::with_capacity(body.basic_blocks.len());
    let mut extra_blocks = Vec::new();
    let mut origins = Vec::new();
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        let cleanup = block.is_cleanup && !abort;
        let unsupported = RawTerminator::Resolved(ir::Terminator::Unsupported);
        if erasure.as_ref().is_some_and(|e| e.erased_blocks[bb.as_usize()]) {
            blocks.push((Vec::new(), unsupported, cleanup));
            continue;
        }
        let mut statements = vec![ir::Statement::Nop; block.statements.len()];
        for (index, stmt) in block.statements.iter().enumerate() {
            if erasure.as_ref().is_some_and(|e| e.is_erased_storage_stmt(&stmt.kind)) {
                continue;
            }
            let mut refs =
                FnPtrCollector { instances: &mut Vec::new(), fn_ptr_refs: &mut Vec::new() };
            let mut uses = MissingLocal { missing: &missing, found: false };
            uses.visit_statement(stmt, mir::Location { block: bb, statement_index: index });
            match statement_with_fn_ptrs(tcx, env, &body.local_decls, &stmt.kind, Some(&mut refs)) {
                Ok(op) if !uses.found => statements[index] = op,
                Ok(_) => {}
                Err(reason) => sites.push(stmt_site(tcx, expansion, bb, index, stmt, reason)),
            }
        }
        let mut lowered = unsupported;
        if let Some(term) = &block.terminator {
            let mut uses = MissingLocal { missing: &missing, found: false };
            uses.visit_terminator(
                term,
                mir::Location { block: bb, statement_index: statements.len() },
            );
            // Only commit synthetic locals and blocks to scratch state
            // when the entire site translated successfully.
            let mut temps =
                ClosureTemps::new(local_tys.len(), body.basic_blocks.len() + extra_blocks.len());
            match terminator(
                tcx,
                env,
                body,
                bb,
                cleanup,
                &term.kind,
                &mut Vec::new(),
                &mut Vec::new(),
                unwind,
                &mut temps,
            ) {
                Ok(op) if !uses.found => {
                    lowered = op;
                    statements.extend(temps.take_prelude());
                    let (extra_tys, _, appended) = temps.into_parts();
                    local_tys.extend(extra_tys);
                    origins.extend(std::iter::repeat_n(bb, appended.len()));
                    extra_blocks.extend(appended);
                }
                Ok(_) => {}
                Err(reason) => sites.push(term_site(tcx, expansion, bb, term, reason)),
            }
        }
        blocks.push((statements, lowered, cleanup));
    }
    blocks.extend(extra_blocks);
    promote_box_as_ref(body.arg_count, &mut local_tys, &mut blocks);
    let blocks: Vec<_> = blocks
        .into_iter()
        .map(|(statements, term, cleanup)| ir::Block {
            statements,
            terminator: diagnostic_terminator(term),
            cleanup,
        })
        .collect();
    for (bb, index, reason) in ir::Body::operation_errors(body.arg_count, &local_tys, &blocks, mode)
    {
        // Extra blocks and prelude statements came from the original
        // terminator. Attribute their failures to that same call site.
        let (bb, index) = if bb < body.basic_blocks.len() {
            (mir::BasicBlock::from_usize(bb), index)
        } else {
            (origins[bb - body.basic_blocks.len()], None)
        };
        let block = &body.basic_blocks[bb];
        if let Some(index) = index.filter(|i| *i < block.statements.len()) {
            sites.push(stmt_site(tcx, expansion, bb, index, &block.statements[index], reason));
        } else if let Some(term) = &block.terminator {
            sites.push(term_site(tcx, expansion, bb, term, reason));
        }
    }
}

// Like mentioned_locals, use the MIR visitor to include projection indices
// and destinations, as well as direct operands.
struct MissingLocal<'a> {
    missing: &'a [bool],
    found: bool,
}

impl<'tcx> Visitor<'tcx> for MissingLocal<'_> {
    fn visit_local(&mut self, local: mir::Local, _: mir::visit::PlaceContext, _: mir::Location) {
        self.found |= self.missing[local.as_usize()];
    }
}

fn stmt_site<'tcx>(
    tcx: TyCtxt<'tcx>,
    expansion: &Expansion<'_, 'tcx>,
    bb: mir::BasicBlock,
    index: usize,
    stmt: &mir::Statement<'tcx>,
    reason: String,
) -> Site {
    if let Some(site) = library_site(tcx, expansion, expansion.origin(bb), &reason) {
        return site;
    }
    Site {
        site: format!("{bb:?} statement {index}"),
        location: location(tcx, stmt.source_info.span),
        callee: None,
        reason,
    }
}

fn term_site<'tcx>(
    tcx: TyCtxt<'tcx>,
    expansion: &Expansion<'_, 'tcx>,
    bb: mir::BasicBlock,
    term: &mir::Terminator<'tcx>,
    reason: String,
) -> Site {
    let reason = expansion.with_reason(bb, reason);
    if let Some(site) = library_site(tcx, expansion, expansion.origin(bb), &reason) {
        return site;
    }
    let callee = match &term.kind {
        mir::TerminatorKind::Call { func, .. } => match *func.ty(&*expansion.body, tcx).kind() {
            ty::FnDef(id, _) => Some(tcx.def_path_str(id)),
            _ => None,
        },
        _ => None,
    };
    Site {
        site: format!("{bb:?} terminator"),
        location: location(tcx, term.source_info.span),
        callee,
        reason,
    }
}

// A refusal inside a library body belongs to the call that runs it, which is
// the only part of it that the crate can change.
fn library_site<'tcx>(
    tcx: TyCtxt<'tcx>,
    expansion: &Expansion<'_, 'tcx>,
    origin: Option<(mir::BasicBlock, String)>,
    reason: &str,
) -> Option<Site> {
    let (call, path) = origin?;
    let span = expansion.body.basic_blocks[call].terminator.as_ref()?.source_info.span;
    Some(Site {
        site: format!("{call:?} terminator"),
        location: location(tcx, span),
        callee: path.split(" -> ").next().map(str::to_owned),
        reason: format!("in library function `{path}`: {reason}"),
    })
}

// Operation checks inspect argument and destination types, never callee
// body indices. Use the same dummy index as the single-body resolution
// check in body_inner_in_mode. These blocks cannot enter the program.
fn diagnostic_terminator(term: RawTerminator) -> ir::Terminator {
    match term {
        RawTerminator::Resolved(term) => term,
        RawTerminator::LocalCall { args, dst, target, unwind, .. }
        | RawTerminator::SnapshotCall { args, dst, target, unwind, .. }
        | RawTerminator::InstanceCall { args, dst, target, unwind, .. } => {
            ir::Terminator::Call { callee: 0, args, dst, target, unwind }
        }
        RawTerminator::LocalCallNe { args, dst, target, unwind, .. } => {
            ir::Terminator::CallNe { eq_callee: 0, args, dst, target, unwind }
        }
        RawTerminator::LocalChainNext { args, dst, target, unwind, .. } => {
            ir::Terminator::CallVia {
                via: ir::CallVia::ChainNext { inserted: 1 },
                callee: 0,
                args,
                dst,
                target,
                unwind,
            }
        }
        RawTerminator::LocalCallVia { via, args, dst, target, unwind, .. } => {
            ir::Terminator::CallVia { via, callee: 0, args, dst, target, unwind }
        }
    }
}

// A non-argument *const P temporary can be promoted to a shared Box
// dereference. Apply the same preliminary type check as capture.
fn check_fragment(
    t: ir::Ty,
    idx: usize,
    arg_count: usize,
    mode: ir::AliasingMode,
    first: Option<&ir::Ty>,
) -> Result<(), String> {
    let view = match t {
        ir::Ty::RawPtr { mutability: ir::Mutability::Shared, pointee }
            if idx > arg_count && !matches!(*pointee, ir::Ty::Vec { .. } | ir::Ty::Box { .. }) =>
        {
            ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
        }
        other => other,
    };
    let result = match mode {
        ir::AliasingMode::TreeBorrowsV3 => {
            ir::validate_local_tb_fragment(std::slice::from_ref(&view))
        }
        _ => ir::validate_local_ty_fragment(std::slice::from_ref(&view), mode),
    };
    result.map_err(|msg| msg.replacen("local _0 ", &format!("local _{idx} "), 1))?;
    if idx <= arg_count {
        ir::Body::check_input_local(idx, arg_count, &view, mode, first)?;
    }
    Ok(())
}
