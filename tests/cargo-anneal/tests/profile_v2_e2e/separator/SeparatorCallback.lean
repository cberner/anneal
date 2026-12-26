-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorPredicate

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (equalByte)
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

-- The suspended count terminator, after moving its one argument. The
-- iterator saves the pair's slot until the callback has actually returned.
structure Cursor where
  k : Link
  ls : List LocalSlot
  ts : List TbTagVal
  a : Key
  b : Key
  lt : TbTagVal
  rt : TbTagVal

namespace Cursor

abbrev site (c : Cursor) := RedbPredicate.site (c.k.frame 3 9 2 c.ls c.ts) c.k.rest
  c.a.ptr c.b.ptr c.a.len c.b.len c.lt c.rt

abbrev call (c : Cursor) (fid i id : Nat) (t : TbTagVal) : Invocation :=
  let a := c.site
  let f := a.frame (some (a.pending i ⟨id, 0⟩))
  ⟨⟨fid, some a.dst, some a.target, f :: a.rest⟩, id, t⟩

abbrev param := MirTy.ref .shared ByteMir.ty_7
abbrev self := MirTy.ref .mut ByteMir.ty_3
abbrev inputs (id : Nat) := [(self, RedbPredicate.receiver), (param, Local.pointer id)]
abbrev values (id : Nat) := [RedbPredicate.receiver, Local.pointer id]

variable {s u : StateTb} {id i : Nat} {t : TbTagVal} {a b : Address}

variable {x y : UInt8}

private theorem element (h : a.Data s x) :
    tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 1)
      Anneal.Redb.KeyOrder.Prefix.one a.val = .ok () := by
  have ok : refValidInMemTb s.mem .shared byte a.val {} none [] = .ok () :=
    Address.valid h
  change (match refValidInMemTb s.mem .shared byte a.val {} none [] with
    | .error k => Except.error k
    | .ok () => .ok ()) = _
  rw [ok]

private theorem nested (h : (Local.pair a b).Stored s id)
    (l : a.Data s x) (r : b.Data s y) :
    tbEntryNestedRefsValid s.mem param (Local.pointer id) = .ok () := by
  let v := Local.pair a b
  have load : tbLoadRefPointee s.mem ByteMir.ty_7 (Local.pointer id) =
      .ok (some v.val) := by
    change (match findAllocation id s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some obj =>
        match decodeValV2 .little ByteMir.ty_7 ((obj.bytes.drop 0).take 16) with
        | .ok (some dv) => .ok (some dv)
        | .ok none => .error .undefined
        | .error k => .error k) = _
    rw [h.find]
    change (match decodeValV2 .little v.ty v.raw with
      | .ok (some dv) => Except.ok (some dv)
      | .ok none => .error FaultKind.undefined
      | .error k => .error k) = _
    rw [v.decode]
  change (match tbLoadRefPointee s.mem ByteMir.ty_7 (Local.pointer id) with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt s.mem 2 ByteMir.ty_7 dv) = _
  rw [load]
  let check := tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 1)
    Anneal.Redb.KeyOrder.Prefix.one
  change (match check a.val with
    | .error k => Except.error k
    | .ok () => match check b.val with
      | .error k => .error k
      | .ok () => .ok ()) = _
  unfold check
  rw [element l, element r]

private theorem arguments (h : (Local.pair a b).Stored s id)
    (l : a.Data s x) (r : b.Data s y) :
    Valid s.mem (inputs id) [self, param] (values id) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  have ok : refsValidInMemTb s.mem param (Local.pointer id)
      (lookupLocalFacts 2 []) (lookupPointeeSize 2 []) [] [] = .ok () := h.valid
  dsimp only [values, entryRefsValidTb, tbRefsValidList]
  erw [ok, nested h l r]
  rfl

-- The ZST receiver has no allocation. Retagging it yields a pointer tag
-- with no provenance. Only the pair acquires a protector on entry.
theorem enter (c : Cursor) (i : Nat) (below : Below s.nextFrameId s.tbState.frames)
    (h : (Local.pair a b).Stored s id) (l : a.Data s x) (r : b.Data s y)
    (shared : Shared s ByteMir.ty_7 (Local.pointer id) t) :
    ∃ u r, c.site.enter s i (Local.pointer id) t ⟨id, 0⟩ =
        .step ((c.call s.nextFrameId i id r).start u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      Shared u ByteMir.ty_7 (Local.pointer id) r := by
  have valid := arguments h l r
  let ⟨start, keep, top⟩ := begin_frame below
  let ⟨u, r, retag, after, ref, final⟩ := (shared.keep keep).enter top
  have params : tbRetagParamsLoop {} (ReadState.push s) (some s.nextFrameId) 1
      [self, param] (values id) [.none, t] [] = .ok (u, [.ptrTag none, r]) := by
    have zst : tbReborrowVal (ReadState.push s) (some s.nextFrameId) .fnEntry true
        self RedbPredicate.receiver .none {} none [] [] =
        .ok (ReadState.push s, .ptrTag none) := rfl
    dsimp only [tbRetagParamsLoop, values]
    erw [zst]
    dsimp only
    erw [retag]
  let site := c.site
  let f := site.frame (some (site.pending i ⟨id, 0⟩))
  have formals : (ByteMir.body_4.locals.drop 1).take ByteMir.body_4.argumentCount =
      [self, param] := rfl
  refine ⟨u, r, ?_, keep.trans after, final, ref⟩
  change enterCalleeTb {} prog f c.k.rest s 4 ByteMir.body_4 (inputs id)
    [.none, t] (localPlace 12) (some 10) = _
  unfold enterCalleeTb
  dsimp only
  rw [show prog.vtables = [] from rfl,
    show lookupBodyTbMeta 4 ByteMir.body_4.tbMeta [] = {} from rfl, formals,
    valid.values, valid.typed, valid.matching, valid.refs, valid.owned,
    valid.disjoint, start]
  dsimp only
  rw [params]
  rfl

theorem leave (c : Cursor) (i id : Nat) (t : TbTagVal) (prior : StateTb)
    (b : Bool) (top : Top s prior.nextFrameId prior.tbState.frames) :
    let cb := c.call prior.nextFrameId i id t
    ∃ u, evalStepTbWithState prog {} 0 (cb.exit s b) =
        c.site.resume u i ⟨id, 0⟩ b ∧
      Preserve s u ∧ u.tbState.frames = prior.tbState.frames := by
  let cb := c.call prior.nextFrameId i id t
  let end_ := cb.exit s b
  let ls := [flag b, live RedbPredicate.receiver, live cb.arg, dead, dead, dead, dead]
  have here : Stable s end_ := overlay _ _
  let ⟨u, done, after, restored⟩ :=
    clean (here.top top) (slots := ls) (fun _ => rfl)
  refine ⟨u, ?_, here.toPreserve.trans after, restored⟩
  change (match tbExitFrameAndClean end_ prior.nextFrameId ls with
    | .error k => StepResult.fault k
    | .ok z => c.site.resume z i ⟨id, 0⟩ b) = _
  rw [done]

end Cursor

end Separator
