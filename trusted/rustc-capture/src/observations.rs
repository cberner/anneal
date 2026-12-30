// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bind auxiliary specification inputs to typed Runtime(PostCleanup) MIR.
//!
//! The producer and verifier use the same encoding. The verifier recomputes
//! it from the selected unit's compiler session and the host's digest
//! of the declared source inventory, including inactive source files. These
//! observations never enter Program or count toward coverage. Even when an
//! observed body is also selected, it still goes through ordinary capture,
//! admission and verification, including the UB-freedom obligation.
//!
//! This is a wire format. Only a digest leaves capture. The specification
//! supplies the Lean datatypes and interpretation, subject to the usual
//! specification audit. No text from an observed crate becomes a command.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

use rustc_hir::{def::DefKind, def_id::LocalDefId};
use rustc_middle::{
    mir::{
        self, AggregateKind, AssertKind, Operand, ProjectionElem, Rvalue, StatementKind,
        TerminatorKind,
    },
    ty::{self, TyCtxt},
};
use serde::{Deserialize, Serialize};

use crate::identity::sha256_bytes;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Item {
    pub label: String,
    pub path: String,
    /// Instantiate at a direct call from this caller. For a closure,
    /// use the call to its enclosing method and the closure aggregate
    /// in that instantiated method.
    pub caller: Option<String>,
    /// Optional generic wrapper on the path from caller to target.
    /// Instantiate its unique direct call first, then follow its MIR.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
    /// An explicit basic block disambiguates repeated direct calls.
    /// Without a block exactly one call must match.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call_block: Option<u32>,
    pub promoted: Option<u32>,
}

// A label names the result in Lean. Identify the observed site by its
// path, caller, optional wrapper, promotion and choice of call block.
type Route = (String, Option<String>, Option<String>, Option<u32>);

#[derive(Default)]
struct Bindings {
    blocks: BTreeMap<Route, BTreeSet<Option<u32>>>,
}

impl Bindings {
    fn insert(&mut self, item: &Item) -> bool {
        let route = (item.path.clone(), item.caller.clone(), item.via.clone(), item.promoted);
        let blocks = self.blocks.entry(route).or_default();
        // Omitting a block requires a unique call. Any explicit selection
        // on that route would have to name the same site. Multiple sites
        // must all name distinct blocks, in either insertion order.
        if !blocks.is_empty() && (item.call_block.is_none() || blocks.contains(&None)) {
            return false;
        }
        blocks.insert(item.call_block)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Check {
    module: String,
    sources: String,
    items: Vec<Item>,
    sha256: String,
}

fn quoted(text: &str) -> Result<String> {
    // Lean accepts the two escapes used by str's Debug on printable
    // ASCII. Reject everything else, including line and bidi controls.
    if text.bytes().all(|b| (b' '..=b'~').contains(&b)) {
        Ok(format!("{text:?}"))
    } else {
        Err("unsupported character in MIR observation".into())
    }
}

fn list(items: impl Iterator<Item = Result<String>>) -> Result<String> {
    Ok(format!("[{}]", items.collect::<Result<Vec<_>>>()?.join(", ")))
}

struct Encoder<'tcx>(TyCtxt<'tcx>);

impl<'tcx> Encoder<'tcx> {
    // "We don't have region information, so we erase all free regions."
    // Keep the item type, including FnDef's generic arguments. This tag
    // suffices to detect a change of instantiation in a pinned observation.
    // It is never a type-equality witness or an input to MIR lowering.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L132-L145
    fn tag(&self, ty: ty::Ty<'tcx>) -> u128 {
        self.0.type_id_hash(ty).as_u128()
    }

    // "Field(FieldIdx, T)" and "Downcast(Option<Symbol>, VariantIdx)".
    // The latter's name is diagnostic. The variant index is semantic.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1192-L1290
    fn place(&self, p: mir::Place<'tcx>) -> Result<String> {
        let fields = list(p.projection.iter().map(|f| {
            Ok(match f {
                ProjectionElem::Deref => ".deref".to_owned(),
                ProjectionElem::Downcast(_, n) => format!(".variant {}", n.as_u32()),
                ProjectionElem::Field(i, ty) => format!(".field {} {}", i.as_u32(), self.tag(ty)),
                ProjectionElem::Index(i) => format!(".index {}", i.as_u32()),
                ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false } => {
                    ".first".to_owned()
                }
                _ => return Err("unsupported MIR observation projection".into()),
            })
        }))?;
        Ok(format!("⟨{}, {fields}⟩", p.local.as_u32()))
    }

    // "Copy(Place<'tcx>)" and "Move(Place<'tcx>)" differ even on the
    // same place. Keep the operand kind at every use, including assertions.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1303-L1350
    fn input(&self, a: &Operand<'tcx>) -> Result<String> {
        Ok(match a {
            Operand::Copy(p) => format!(".copy {}", self.place(*p)?),
            Operand::Move(p) => format!(".move {}", self.place(*p)?),
            Operand::Constant(c) => {
                let ty = self.tag(c.const_.ty());
                if let mir::Const::Val(value, _) = c.const_
                    && let Some(n) = value.try_to_scalar_int()
                {
                    format!(".scalar {ty} {}", n.to_bits(n.size()))
                } else {
                    format!(".constant {ty} {}", quoted(&c.const_.to_string())?)
                }
            }
            _ => return Err("unsupported MIR observation operand".into()),
        })
    }

    // "Use(Operand<'tcx>, WithRetag)" and
    // "Ref(Region<'tcx>, BorrowKind, Place<'tcx>)". Record retagging
    // even when a specification later projects both uses to one origin.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1486
    fn expr(&self, r: &Rvalue<'tcx>, body: &mir::Body<'tcx>) -> Result<String> {
        let tcx = self.0;
        Ok(match r {
            Rvalue::Use(a, tag) => format!(".use ({}) {}", self.input(a)?, tag.yes()),
            Rvalue::Ref(_, kind, p) => format!(
                ".borrow {} {} {}",
                quoted(&format!("{kind:?}"))?,
                matches!(kind, mir::BorrowKind::Mut { .. }),
                self.place(*p)?
            ),
            Rvalue::CopyForDeref(p) => format!(".copyForDeref {}", self.place(*p)?),
            Rvalue::RawPtr(k, p) => {
                format!(".rawPtr {} {}", quoted(&format!("{k:?}"))?, self.place(*p)?)
            }
            Rvalue::Cast(k, a, ty) => format!(
                ".cast {} ({}) {}",
                quoted(&format!("{k:?}"))?,
                self.input(a)?,
                self.tag(*ty)
            ),
            Rvalue::Repeat(a, n) => {
                format!(".repeatArray ({}) {}", self.input(a)?, quoted(&n.to_string())?)
            }
            Rvalue::Discriminant(p) => format!(".tag {}", self.place(*p)?),
            Rvalue::BinaryOp(op, args) => format!(
                ".binary {} ({}) ({})",
                quoted(&format!("{op:?}"))?,
                self.input(&args.0)?,
                self.input(&args.1)?
            ),
            Rvalue::UnaryOp(op, a) => {
                format!(".unary {} ({})", quoted(&format!("{op:?}"))?, self.input(a)?)
            }
            Rvalue::Aggregate(kind, args) => {
                let path = match &**kind {
                    AggregateKind::Adt(def, v, _, _, None) => {
                        tcx.def_path_str(tcx.adt_def(*def).variant(*v).def_id)
                    }
                    AggregateKind::Array(_) => "array".to_owned(),
                    AggregateKind::Tuple => "tuple".to_owned(),
                    AggregateKind::Closure(def, _) => tcx.def_path_str(*def),
                    _ => return Err("unsupported MIR observation aggregate".into()),
                };
                format!(
                    ".aggregate {} {} {}",
                    quoted(&path)?,
                    self.tag(r.ty(&body.local_decls, tcx)),
                    list(args.iter().map(|a| self.input(a)))?
                )
            }
            _ => return Err("unsupported MIR observation rvalue".into()),
        })
    }

    // Keep "StorageLive(Local)", "StorageDead(Local)" and
    // "PlaceMention(Box<Place<'tcx>>)" in the statement sequence.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L305-L412
    fn statement(&self, s: &StatementKind<'tcx>, body: &mir::Body<'tcx>) -> Result<String> {
        Ok(match s {
            StatementKind::StorageLive(i) => format!(".live {}", i.as_u32()),
            StatementKind::StorageDead(i) => format!(".dead {}", i.as_u32()),
            StatementKind::PlaceMention(p) => format!(".mention {}", self.place(**p)?),
            StatementKind::Assign(a) => {
                format!(".assign {} ({})", self.place(a.0)?, self.expr(&a.1, body)?)
            }
            _ => return Err("unsupported MIR observation statement".into()),
        })
    }

    // Preserve "target: Option<BasicBlock>" on Call, "replace: bool" on
    // Drop and the failure operands of Assert. Reject cleanup, unwind,
    // indirect call and coroutine edges instead of inventing successors.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L883
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1060-L1073
    fn edge(&self, t: &TerminatorKind<'tcx>) -> Result<String> {
        use mir::UnwindAction::Unreachable;
        Ok(match t {
            TerminatorKind::Goto { target } => format!(".jump {}", target.as_u32()),
            TerminatorKind::SwitchInt { discr, targets } => {
                let arms = list(
                    targets.iter().map(|(value, bb)| Ok(format!("({value}, {})", bb.as_u32()))),
                )?;
                format!(".switch ({}) {arms} {}", self.input(discr)?, targets.otherwise().as_u32())
            }
            TerminatorKind::Call {
                func: Operand::Constant(c),
                args,
                destination,
                target,
                unwind: Unreachable,
                ..
            } if destination.projection.is_empty() => {
                let ty = c.const_.ty();
                let ty::FnDef(def, _) = *ty.kind() else {
                    return Err("expected a direct MIR observation call".into());
                };
                let dest = destination.local.as_u32();
                let target =
                    target.map_or_else(|| "none".to_owned(), |t| format!("(some {})", t.as_u32()));
                let path = quoted(&self.0.def_path_str(def))?;
                let args = list(args.iter().map(|a| self.input(&a.node)))?;
                format!(".call ⟨{path}, {}⟩ {args} {dest} {target}", self.tag(ty))
            }
            TerminatorKind::Assert { cond, expected, msg, target, unwind: Unreachable } => {
                let (kind, args) = match &**msg {
                    AssertKind::BoundsCheck { len, index } => {
                        ("BoundsCheck".to_owned(), vec![len, index])
                    }
                    AssertKind::Overflow(op, a, b) => (format!("Overflow({op:?})"), vec![a, b]),
                    AssertKind::OverflowNeg(a) => ("OverflowNeg".to_owned(), vec![a]),
                    AssertKind::DivisionByZero(a) => ("DivisionByZero".to_owned(), vec![a]),
                    AssertKind::RemainderByZero(a) => ("RemainderByZero".to_owned(), vec![a]),
                    _ => return Err("unsupported MIR observation assertion".into()),
                };
                format!(
                    ".check ({}) {expected} {} {} {}",
                    self.input(cond)?,
                    target.as_u32(),
                    quoted(&kind)?,
                    list(args.into_iter().map(|a| self.input(a)))?
                )
            }
            TerminatorKind::Drop {
                place,
                target,
                replace,
                unwind: Unreachable,
                drop: None,
                async_fut: None,
            } => format!(".drop {} {} {replace}", self.place(*place)?, target.as_u32()),
            TerminatorKind::Return => ".done".to_owned(),
            TerminatorKind::Unreachable => ".unreachable".to_owned(),
            _ => return Err("unsupported MIR observation terminator".into()),
        })
    }

    // "A list of basic blocks. References to basic blocks use a newtyped
    // index type ... that indexes into this vector." Keep the vector order
    // and every successor, grouping by 16 only to bound elaboration depth.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L206-L250
    fn body(
        &self,
        out: &mut String,
        label: &str,
        path: &str,
        item: ty::Ty<'tcx>,
        body: &mir::Body<'tcx>,
    ) -> Result<()> {
        if body.phase != mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup)
            || body.coroutine.is_some()
            || body.spread_arg.is_some()
        {
            return Err("expected ordinary Runtime(PostCleanup) MIR".into());
        }
        let mut blocks = Vec::new();
        for block in body.basic_blocks.iter() {
            if block.is_cleanup {
                return Err("unexpected cleanup block in MIR observation".into());
            }
            let ss = list(block.statements.iter().map(|s| self.statement(&s.kind, body)))?;
            let edge = self.edge(&block.terminator().kind)?;
            blocks.push(format!("  ⟨{ss}, {edge}⟩"));
        }
        let groups = list(blocks.chunks(16).enumerate().map(|(i, chunk)| {
            let name = format!("blocks_{label}_{i}");
            writeln!(out, "def {name} : List MirView.Block := [\n{}]\n", chunk.join(",\n"))
                .unwrap();
            Ok(name)
        }))?;
        let locals = list(body.local_decls.iter().map(|decl| Ok(self.tag(decl.ty).to_string())))?;
        writeln!(
            out,
            "def body_{label} : MirView.Body := ⟨⟨{}, {}⟩, {}, {locals}, {groups}⟩\n",
            quoted(path)?,
            self.tag(item),
            body.arg_count
        )
        .unwrap();
        Ok(())
    }

    // Use the whole substitution, including the enclosing method's
    // parameters, from the emitted "Closure(DefId, GenericArgsRef<'tcx>)".
    // Check the instance with the same helper as executable capture.
    // "Instance::new_raw(def_id, args)"
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1554-L1563
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L704-L716
    fn nested(
        &self,
        out: &mut String,
        item: &Item,
        id: LocalDefId,
        parent: &mir::Body<'tcx>,
    ) -> Result<()> {
        let tcx = self.0;
        let mut found = None;
        for block in parent.basic_blocks.iter() {
            for statement in &block.statements {
                if let StatementKind::Assign(assign) = &statement.kind
                    && let Rvalue::Aggregate(kind, _) = &assign.1
                    && let AggregateKind::Closure(def, args) = **kind
                    && def == id.to_def_id()
                {
                    let ty = ty::Ty::new_closure(tcx, def, args);
                    let instance = crate::extract::observed_closure(tcx, ty)?;
                    if found.replace((instance, ty)).is_some() {
                        return Err("ambiguous MIR observation closure aggregate".into());
                    }
                }
            }
        }
        let (instance, ty) = found.ok_or("missing MIR observation closure aggregate")?;
        let resolved = crate::mono::instantiate_resolved(tcx, instance)?;
        self.body(out, &item.label, &item.path, ty, &resolved.body)
    }

    // Use only the arguments rustc inferred at a direct call. In particular
    // do not invent a nameable replacement for an anonymous closure type.
    // "query mir_drops_elaborated_and_const_checked(key: LocalDefId)"
    // "query promoted_mir(key: DefId)"
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L638-L749
    fn item(
        &self,
        out: &mut String,
        item: &Item,
        index: &BTreeMap<String, Vec<LocalDefId>>,
    ) -> Result<()> {
        let tcx = self.0;
        let resolve = |path: &str| match index.get(path).map(Vec::as_slice) {
            Some([id]) => Ok(*id),
            Some(_) => Err(format!("ambiguous MIR observation path {path}")),
            None => Err(format!("missing MIR observation path {path}")),
        };
        let id = resolve(&item.path)?;
        let path = &item.path;
        let label = &item.label;
        let raw = |id| {
            let result = tcx.mir_drops_elaborated_and_const_checked(id);
            if result.is_stolen() {
                return Err("MIR already stolen before observation");
            }
            Ok(result.borrow())
        };
        match (&item.caller, item.promoted) {
            (None, None) => self.body(
                out,
                label,
                path,
                tcx.type_of(id).instantiate_identity().skip_normalization(),
                &*raw(id)?,
            ),
            (None, Some(n)) => {
                let body = tcx
                    .promoted_mir(id.to_def_id())
                    .raw
                    .get(n as usize)
                    .ok_or("missing MIR observation promotion")?;
                self.body(
                    out,
                    label,
                    &format!("{path}::promoted[{n}]"),
                    tcx.type_of(id).instantiate_identity().skip_normalization(),
                    body,
                )
            }
            (Some(caller), None) => {
                let from = raw(resolve(caller)?)?;
                let target = if tcx.def_kind(id) == DefKind::Closure {
                    crate::extract::closure_definition(tcx, id.to_def_id())?.1
                } else {
                    id
                };
                let call = |body: &mir::Body<'tcx>, target: LocalDefId, block: Option<u32>| {
                    let mut calls = body.basic_blocks.iter_enumerated().filter_map(|(pc, bb)| {
                        if block.is_some_and(|n| n != pc.as_u32()) {
                            return None;
                        }
                        if let TerminatorKind::Call { func: Operand::Constant(c), .. } =
                            &bb.terminator().kind
                            && let ty::FnDef(def, args) = *c.const_.ty().kind()
                            && def == target.to_def_id()
                        {
                            return Some((c.const_.ty(), args));
                        }
                        None
                    });
                    let (ty, args) = calls.next().ok_or("missing MIR observation call site")?;
                    if calls.next().is_some() {
                        return Err("ambiguous MIR observation call site".to_owned());
                    }
                    let instance = crate::mono::resolve_concrete_instance(
                        tcx,
                        target.to_def_id(),
                        args,
                        path,
                    )?;
                    if instance.def_id() != target.to_def_id() {
                        return Err("MIR observation dispatch changed target".to_owned());
                    }
                    Ok((ty, crate::mono::instantiate_resolved(tcx, instance)?))
                };
                let (ty, resolved) = if let Some(via) = &item.via {
                    let (_, wrapper) = call(&from, resolve(via)?, None)?;
                    call(&wrapper.body, target, item.call_block)?
                } else {
                    call(&from, target, item.call_block)?
                };
                if id == target {
                    self.body(out, label, path, ty, &resolved.body)
                } else {
                    self.nested(out, item, id, &resolved.body)
                }
            }
            (Some(_), Some(_)) => Err("cannot observe a promotion as a direct call".into()),
        }
    }
}

fn word(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric())
}

fn validate(module: &str, items: &[Item]) -> Result<()> {
    if !module.strip_prefix("MirEvidence").is_some_and(word) || items.is_empty() {
        return Err("expected MirEvidence module and nonempty item list".into());
    }
    let mut labels = BTreeSet::new();
    let mut bindings = Bindings::default();
    for item in items {
        if item.via.is_some() && item.caller.is_none() {
            return Err("MIR observation wrapper requires a direct caller".into());
        }
        if item.call_block.is_some() && item.caller.is_none() {
            return Err("MIR observation block requires a direct caller".into());
        }
        if !word(&item.label) || !labels.insert(&item.label) || !bindings.insert(item) {
            return Err(format!("duplicate or malformed MIR observation in {module}"));
        }
    }
    Ok(())
}

/// Names in the same compiler session as the observation. Keep collisions
/// until lookup. Neither compiler traversal order nor a map insertion can
/// resolve an ambiguous request.
pub struct Catalog<'tcx> {
    tcx: TyCtxt<'tcx>,
    index: BTreeMap<String, Vec<LocalDefId>>,
}

impl<'tcx> Catalog<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Result<Self> {
        if tcx.dcx().has_errors().is_some() {
            return Err("compiler diagnostics prohibit MIR observation".into());
        }
        let mut index = BTreeMap::<String, Vec<_>>::new();
        for &id in tcx.mir_keys(()) {
            if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
                index.entry(tcx.def_path_str(id.to_def_id())).or_default().push(id);
            }
        }
        Ok(Self { tcx, index })
    }

    /// Render one specification input, without granting it trusted status.
    /// Replay with capture, using the complete source inventory.
    pub fn render(&self, sources: &str, module: &str, items: &[Item]) -> Result<String> {
        validate(module, items)?;
        let tcx = self.tcx;
        let mut out = format!(
            "prelude\nimport MirView\n\nnamespace {module}\n\ndef sources : String := {}\n\n",
            quoted(sources)?
        );
        for item in items {
            Encoder(tcx)
                .item(&mut out, item, &self.index)
                .map_err(|e| format!("{}: {e}", item.path))?;
        }
        if tcx.dcx().has_errors().is_some() {
            return Err("compiler diagnostics during MIR observation".into());
        }
        writeln!(out, "end {module}").unwrap();
        Ok(out)
    }
}

pub(crate) fn check(tcx: TyCtxt<'_>, requests: &[String]) -> Result<()> {
    if requests.is_empty() {
        return Ok(());
    }
    let catalog = Catalog::new(tcx)?;
    let mut modules = BTreeSet::new();
    let mut bindings = Bindings::default();
    for request in requests {
        let check: Check =
            serde_json::from_str(request).map_err(|e| format!("invalid MIR observation: {e}"))?;
        if !check.sources.bytes().all(|b| b.is_ascii_hexdigit())
            || check.sources.len() != 64
            || !check.sha256.bytes().all(|b| b.is_ascii_hexdigit())
            || check.sha256.len() != 64
        {
            return Err("invalid MIR observation digest".into());
        }
        if !modules.insert(check.module.clone())
            || check.items.iter().any(|item| !bindings.insert(item))
        {
            return Err("duplicate MIR observation binding".into());
        }
        let text = catalog.render(&check.sources, &check.module, &check.items)?;
        let actual = sha256_bytes(text.as_bytes());
        if actual != check.sha256 {
            return Err(format!(
                "MIR observation mismatch in {}: expected {}, captured {actual}",
                check.module, check.sha256
            ));
        }
    }
    Ok(())
}
