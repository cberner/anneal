-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbChoice
public import Anneal.Redb.RetainedArithmetic
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Anneal.Redb.Retained.Fold

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-!
A borrowed index mapper makes a real call for each slice element. Returning
from a mapper advances the fold in the caller's suspended frame. This file
proves dispatch, resumption and termination by induction on the slice. Its
interface separates the permission and storage obligations of a *single*
callback invocation from traversal of the whole slice.
-/

abbrev unsigned := MirTy.int .isize false

/-- Facts discharged by the captured body and the allocated mapper slot. -/
structure Site where
  tm : TbProgramMeta
  p : Program
  body : Body
  caller : FrameTb
  rest : List FrameTb
  callee : DefId
  cb : Body
  dst : Place
  target : BasicBlockId
  uw : UnwindAction
  slot : MemPlace
  mapper : Nat
  env : MirTy
  q : PtrVal
  len : UInt64
  closure : Val
  parent : TbTagVal
  captured : TbTagVal
  recognized : isIndexMapTb (mapperTy mapper env) = true
  params : cb.argumentCount = 2
  locals : ∃ ls, cb.locals = unsigned :: .ref .mut env :: .ref .shared unsigned :: ls
  base : slot.offset = 0

abbrev Site.cursor (a : Site) : Val := .tuple [.slicePtr a.q a.len, a.closure]
abbrev Site.tags (a : Site) : TbTagVal := .seq [a.parent, a.captured]
abbrev Site.ty (a : Site) := mapperTy a.mapper a.env
abbrev Site.envPtr (a : Site) : Val := .ptr ⟨some a.slot.allocId, 0, .isize⟩

abbrev Site.frame (a : Site) (pending : Option IteratorFoldTb) : FrameTb :=
  { a.caller with pending }

abbrev Site.pending (a : Site) (i acc : Nat) :=
  IteratorFoldTb.borrowedMap a.ty a.cursor a.tags a.slot i acc

noncomputable abbrev Site.advance (a : Site) (prev : Option IteratorFoldTb)
    (s : StateTb) (i acc : Nat) :=
  advanceBorrowedMapTb a.tm a.p a.body (a.frame prev) a.rest s
    a.callee a.cb a.dst unsigned a.target a.ty a.cursor a.tags a.slot i acc

noncomputable abbrev Site.resume (a : Site) (s : StateTb) (i acc amount : Nat) :=
  resumeMappedSumTb a.tm a.p a.body (a.frame (some (a.pending i acc))) a.rest s
    a.callee a.cb a.dst unsigned a.target a.uw (a.pending i acc) (scalar amount)

noncomputable abbrev Site.finish (a : Site) (s : StateTb) (n : Nat) :=
  finishCallbackTb a.body (a.frame none) a.rest s a.dst unsigned a.target
    (usizeScalarVal n) .none

noncomputable abbrev Site.enter (a : Site) (s : StateTb) (i acc : Nat)
    (ptr : PtrVal) (envTag itemTag : TbTagVal) :=
  enterCalleeTb a.tm a.p (a.frame (some (a.pending i acc))) a.rest s a.callee a.cb
    [(.ref .mut a.env, a.envPtr), (.ref .shared unsigned, .ptr ptr)]
    [envTag, itemTag] a.dst (some a.target)

private theorem ifTrue {α : Type} {x : Bool} {a b : α} (h : x = true) :
    (if x then a else b) = a := by rw [h]; rfl

private theorem ifFalse {α : Type} {x : Bool} {a b : α} (h : x = false) :
    (if x then a else b) = b := by rw [h]; rfl

private theorem guard (a : Site) : (!isIndexMapTb a.ty || !Nat.beq a.cb.argumentCount 2 ||
      !MirTy.beq unsigned unsigned || !MirTy.beq unsigned unsigned ||
      !MirTy.beq (.ref .mut a.env) (.ref .mut a.env) ||
      !MirTy.beq (.ref .shared unsigned) (.ref .shared unsigned) ||
      !Nat.beq a.slot.offset 0) = false := by
    unfold Site.ty
    rw [a.recognized, a.params, a.base, mirTy_beq_refl, mirTy_beq_refl]
    rfl

variable {a : Site} {s v : StateTb} {i acc : Nat}

/-- Exact decomposition of a nonterminal dispatch. The element is borrowed
from the advanced slice pointer and the environment from the same slot at
every iteration. -/
theorem dispatch (a : Site) (prev : Option IteratorFoldTb) (s : StateTb)
    (i acc : Nat) (more : i < a.len.toNat) (ptr : PtrVal)
    (t u : StateTb) (itemTag envTag : TbTagVal)
    (offset : ptrAdvanceElem s.mem 8 a.q i = .ok ptr)
    (item : tbReborrowVal s none .default_ false (.ref .shared unsigned) (.ptr ptr) a.parent
      { isFreeze := true } none a.p.vtables = .ok (t, itemTag))
    (env : tbReborrowVal t none .default_ false (.ref .mut a.env) a.envPtr
      (tbStampValFromRoots s.allocRootTags a.envPtr) { isFreeze := true } none a.p.vtables =
        .ok (u, envTag)) :
    a.advance prev s i acc = a.enter u i acc ptr envTag itemTag := by
  let ⟨ls, signature⟩ := a.locals
  have ne : Nat.beq i a.len.toNat = false := by
    cases test : Nat.beq i a.len.toNat with
    | true => exact False.elim (Nat.ne_of_lt more (Nat.eq_of_beq_eq_true test))
    | false => rfl
  unfold Site.advance advanceBorrowedMapTb
  dsimp only [Site.cursor, Site.tags, Site.ty, mapperTy]
  rw [signature, show layoutOfTyV2 unsigned = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [ifFalse (guard a)]
  have within : (!Nat.blt i a.len.toNat) = false := by rw [nat_blt_true more]; rfl
  rw [ifFalse ne, ifFalse within]
  rw [offset]
  dsimp only
  rw [item]
  dsimp only
  rw [env]

theorem exhausted (a : Site) (prev : Option IteratorFoldTb) (s t : StateTb)
    (i acc : Nat) (done : i = a.len.toNat)
    (release : deallocateLocalTb s (.indirect a.slot) = .ok t) :
    a.advance prev s i acc = a.finish t acc := by
  let ⟨ls, signature⟩ := a.locals
  subst i
  unfold Site.advance advanceBorrowedMapTb
  dsimp only [Site.cursor, Site.tags, Site.ty, mapperTy]
  rw [signature, show layoutOfTyV2 unsigned = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [ifFalse (guard a)]
  rw [ifTrue (nat_beq_refl _)]
  dsimp only [releaseFoldTb]
  rw [release]

/-- The history required by a callback is an invariant of the current
iteration. The final result and the total removed byte count are deliberately
absent from the invariant's parameters. -/
structure Invariant where
  ready : StateTb → Nat → List Nat → Prop
  entry : StateTb → Nat → Nat → Nat → List Nat → Prop
  released : StateTb → Prop

/-- Obligations for a single invocation of the mapper. The index and the
amount come from the decoded page. Neither the next dispatch nor summation
is an obligation of a callback. -/
structure Calls (a : Site) (inv : Invariant) (measure : Nat → Option Nat) : Prop where
  enter : ∀ {s i j tail}, inv.ready s i (j :: tail) → ∀ acc,
    ∃ ptr t u itemTag envTag start,
      ptrAdvanceElem s.mem 8 a.q i = .ok ptr ∧
      tbReborrowVal s none .default_ false (.ref .shared unsigned) (.ptr ptr) a.parent
        { isFreeze := true } none a.p.vtables = .ok (t, itemTag) ∧
      tbReborrowVal t none .default_ false (.ref .mut a.env) a.envPtr
        (tbStampValFromRoots s.allocRootTags a.envPtr) { isFreeze := true } none a.p.vtables =
          .ok (u, envTag) ∧
      a.enter u i acc ptr envTag itemTag = .step start ∧ inv.entry start i acc j tail
  body : ∀ {start i acc j tail amount}, inv.entry start i acc j tail →
    evalBinOp .addWithOverflow (word j) (word 1) = .ok (.tuple [word (j+1), .bool false]) →
    measure j = some amount →
    ∃ exit t, ReachesTbWith a.p a.tm start exit ∧
      evalStepTbWithState a.p a.tm 0 exit = a.resume t i acc amount ∧
      inv.ready t (i+1) tail
  release : ∀ {s i}, inv.ready s i [] → ∃ t,
    deallocateLocalTb s (.indirect a.slot) = .ok t ∧ inv.released t

private theorem join {p : Program} {tm : TbProgramMeta} {u : StateTb}
    (h : ReachesTbWith p tm s u) (g : ReachesTbWith p tm u v) :
    ReachesTbWith p tm s v := by
  induction g with
  | refl => exact h
  | tail _ step ih => exact .tail ih step

/-- Traverse all requested indices using the actual dispatch and return
continuations. The proof accepts an empty slice and starts at any cursor
position. It does not impose a bound on the number of iterations. -/
theorem run {inv : Invariant} {measure : Nat → Option Nat} (calls : Calls a inv measure)
    {remaining : List Nat} {total : Nat} (visits : Visits measure acc remaining total)
    (length : i + remaining.length = a.len.toNat) (ready : inv.ready s i remaining)
    (prev : Option IteratorFoldTb) (post : StateTb → Prop)
    (finish : ∀ clean, inv.released clean → ∃ last, a.finish clean total = .step last ∧ post last) :
    ∃ first last, a.advance prev s i acc = .step first ∧
      ReachesTbWith a.p a.tm first last ∧ post last := by
  induction visits generalizing s i prev with
  | done acc =>
    let ⟨clean, freed, safe⟩ := calls.release ready
    let ⟨last, wr, ok⟩ := finish clean safe
    exact ⟨last, last, (exhausted a prev s clean i acc length freed).trans wr, .refl _, ok⟩
  | @visit acc j n tail total exclusive size resume _ ih =>
    let ⟨ptr, t, u, itemTag, envTag, first, off, item, env, invoked, start⟩ := calls.enter ready acc
    let ⟨exit, mid, body, ret, next⟩ := calls.body start exclusive size
    have less : i < a.len.toNat := by
      rw [← length]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have remaining : (i+1) + tail.length = a.len.toNat := by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact length
    let ⟨after, last, more, runTail, result⟩ := ih remaining next (some (a.pending i acc)) finish
    have resumed : evalStepTbWith a.p a.tm 0 exit = .step after := by
      unfold evalStepTbWith
      rw [ret]
      unfold Site.resume
      rw [resume]
      unfold Site.advance at more
      rw [more]
      rfl
    have initial := dispatch a prev s i acc less ptr t u itemTag envTag off item env
    have step := Anneal.MirWp.TbChoice.step_of_eval resumed
    exact ⟨first, last, initial.trans invoked, join (.tail body step) runTail, result⟩

/-- The measured fold traverses exactly all supplied indices. Both checked
subtractions in the caller have their expected operands and results. -/
theorem erases {inv : Invariant} {fmt : Layout} {raw : Bytes} {xs kept : List Entry}
    {ids : List Nat} {cut : Nat} (edit : Erases 0 xs ids kept cut)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) (size : raw.length < limit)
    (calls : Calls a inv (fun j => lengthOfPairs fmt raw xs.length j (j + 1)))
    (length : ids.length = a.len.toNat) (ready : inv.ready s 0 ids)
    (post : StateTb → Prop)
    (finish : ∀ clean, inv.released clean → ∃ last, a.finish clean cut = .step last ∧ post last) :
    (∃ first last, a.advance none s 0 0 = .step first ∧
      ReachesTbWith a.p a.tm first last ∧ post last) ∧
    evalBinOp .subWithOverflow (word xs.length) (word ids.length) =
      .ok (.tuple [word kept.length, .bool false]) ∧
    evalBinOp .subWithOverflow (word (payloadBytes xs)) (word cut) =
      .ok (.tuple [word (payloadBytes kept), .bool false]) := by
  let ⟨visits, after⟩ := edit.checked decoded fit size
  exact ⟨run calls visits ((Nat.zero_add _).trans length) ready none post finish, after⟩

end Anneal.Redb.Retained.Fold
