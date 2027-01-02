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
public import Anneal.Redb.KeyOrder
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Anneal.Redb.KeyOrder.Prefix

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-!
The byte-key separator compares pairs until the first mismatch or
the end of either key. Factor the proof into a rule for one predicate
call and a traversal theorem for arbitrary input lengths. The latter
uses the actual Tree Borrows dispatch and return continuations.
-/

abbrev view := MirTy.ref .shared (.slice (.int .i8 false))
abbrev word := MirTy.int .isize false

/-- Static facts at the count call and the two input slices. The closure
environment is zero-sized. A temporary pair is allocated for each call. -/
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
  layout : StructLayout
  pair : MirTy
  env : MirTy
  self : Val
  l : PtrVal
  r : PtrVal
  n : UInt64
  m : UInt64
  lt : TbTagVal
  rt : TbTagVal
  recognized : isPrefixCursorTb (.struct_ layout [view, view, env]) = true
  arity : cb.argumentCount = 2
  locals : ∃ ls, cb.locals = .bool :: .ref .mut env :: .ref .shared pair :: ls
  receiver : emptyCallbackReceiverTb env (.ref .mut env) = some self

abbrev Site.bound (a : Site) := Nat.min a.n.toNat a.m.toNat
abbrev Site.ty (a : Site) := MirTy.struct_ a.layout [view, view, a.env]
abbrev Site.cursor (a : Site) : Val :=
  .tuple [.slicePtr a.l a.n, .slicePtr a.r a.m, .tuple []]
abbrev Site.tags (a : Site) : TbTagVal := .seq [a.lt, a.rt, .none]
abbrev Site.pending (a : Site) (i : Nat) (slot : MemPlace) :=
  IteratorFoldTb.zipPrefix a.ty a.cursor a.tags i slot
abbrev Site.frame (a : Site) (prev : Option IteratorFoldTb) :=
  { a.caller with pending := prev }

noncomputable abbrev Site.advance (a : Site) (prev : Option IteratorFoldTb)
    (s : StateTb) (i : Nat) (keep : Bool) :=
  advancePrefixCountTb a.tm a.p a.body (a.frame prev) a.rest s
    a.callee a.cb a.dst word a.target a.ty a.cursor a.tags i keep

noncomputable abbrev Site.finish (a : Site) (s : StateTb) (n : Nat) :=
  finishCallbackTb a.body (a.frame none) a.rest s a.dst word a.target
    (usizeScalarVal n) .none

noncomputable abbrev Site.enter (a : Site) (s : StateTb) (i : Nat)
    (arg : Val) (tag : TbTagVal) (slot : MemPlace) :=
  enterCalleeTb a.tm a.p (a.frame (some (a.pending i slot))) a.rest s a.callee a.cb
    [(.ref .mut a.env, a.self), (.ref .shared a.pair, arg)]
    [.none, tag] a.dst (some a.target)

/-- Continuation in evalReturnToCallerTb after the predicate's
protectors have been removed. -/
noncomputable abbrev Site.resume (a : Site) (s : StateTb) (i : Nat)
    (slot : MemPlace) (keep : Bool) : StepResult StateTb (TerminalOut × StateTb) :=
  match releaseFoldTb s (some (a.pending i slot)) with
  | .error k => .fault k
  | .ok t => tbContinueStep (a.advance (some (a.pending i slot)) t
      (if keep then i + 1 else i) keep)

private theorem ifFalse {α : Type} {b : Bool} {x y : α} (h : b = false) :
    (if b then x else y) = y := by rw [h]; rfl

private theorem ifTrue {α : Type} {b : Bool} {x y : α} (h : b = true) :
    (if b then x else y) = x := by rw [h]; rfl

private theorem guard (a : Site) : (!isPrefixCursorTb a.ty || !Nat.beq a.cb.argumentCount 2 ||
    !MirTy.beq word (.int .isize false)) = false := by
  unfold Site.ty
  rw [a.recognized, a.arity]
  rfl

/-- The first mismatch and exhaustion both return the current count.
Neither branch borrows another byte. -/
theorem stop (a : Site) (prev : Option IteratorFoldTb) (s : StateTb)
    (i : Nat) (keep : Bool) (le : i ≤ a.bound)
    (done : keep = false ∨ i = a.bound) :
    a.advance prev s i keep = a.finish s i := by
  let ⟨ls, signature⟩ := a.locals
  have test : (!keep || Nat.beq i a.bound) = true := by
    cases done with
    | inl no => rw [no]; rfl
    | inr end_ => rw [end_, nat_beq_refl]; cases keep <;> rfl
  unfold Site.advance advancePrefixCountTb
  dsimp only [Site.cursor, Site.tags, Site.ty]
  rw [signature]
  dsimp only
  rw [ifFalse (guard a), a.receiver]
  dsimp only
  rw [ifFalse (show (!Nat.ble i a.bound) = false from by rw [nat_ble_true le]; rfl)]
  rw [ifTrue test]

/-- A nonterminal dispatch calls the actual predicate with the borrowed
pair and suspends the caller with the pair's slot and the current index. -/
theorem dispatch (a : Site) (prev : Option IteratorFoldTb) (s t : StateTb)
    (i : Nat) (more : i < a.bound) (arg : Val) (tag : TbTagVal) (slot : MemPlace)
    (pair : prefixPairTb s a.pair a.l a.r a.lt a.rt i = .ok (t, arg, tag, slot)) :
    a.advance prev s i true = a.enter t i arg tag slot := by
  let ⟨ls, signature⟩ := a.locals
  have ne : Nat.beq i a.bound = false := by
    cases test : Nat.beq i a.bound with
    | true => exact False.elim (Nat.ne_of_lt more (Nat.eq_of_beq_eq_true test))
    | false => rfl
  unfold Site.advance advancePrefixCountTb
  dsimp only [Site.cursor, Site.tags, Site.ty]
  rw [signature]
  dsimp only
  rw [ifFalse (guard a), a.receiver]
  dsimp only
  rw [ifFalse (show (!Nat.ble i a.bound) = false from by
    rw [nat_ble_true (Nat.le_of_lt more)]; rfl)]
  rw [ifFalse (show ((!true) || Nat.beq i a.bound) = false from by rw [ne]; rfl)]
  rw [pair]

/-- The storage invariant refers to the remaining bytes. Clean means
there is no borrowed stack pair still to be released. -/
structure Invariant where
  ready : StateTb → Nat → Bytes → Bytes → Prop
  entry : StateTb → Nat → MemPlace → UInt8 → UInt8 → Bytes → Bytes → Prop
  clean : StateTb → Prop

noncomputable def equalByte (x y : UInt8) : Bool :=
  match byteCmp x y with
  | .eq => true
  | _ => false

/-- Per-call obligations. Only the equality case has to reestablish
the invariant on the remaining input. The callback need not know the
number of successful comparisons. -/
structure Calls (a : Site) (inv : Invariant) : Prop where
  readyClean : ∀ {s i xs ys}, inv.ready s i xs ys → inv.clean s
  enter : ∀ {s i x y xs ys}, inv.ready s i (x :: xs) (y :: ys) →
    ∃ t arg tag slot start,
      prefixPairTb s a.pair a.l a.r a.lt a.rt i = .ok (t, arg, tag, slot) ∧
      a.enter t i arg tag slot = .step start ∧ inv.entry start i slot x y xs ys
  body : ∀ {start i slot x y xs ys}, inv.entry start i slot x y xs ys →
    ∃ exit t u, ReachesTbWith a.p a.tm start exit ∧
      evalStepTbWithState a.p a.tm 0 exit = a.resume t i slot (equalByte x y) ∧
      deallocateLocalTb t (.indirect slot) = .ok u ∧ inv.clean u ∧
      (equalByte x y = true → inv.ready u (i+1) xs ys)

private theorem join {p : Program} {tm : TbProgramMeta} {s u v : StateTb}
    (h : ReachesTbWith p tm s u) (g : ReachesTbWith p tm u v) :
    ReachesTbWith p tm s v := by
  induction g with
  | refl => exact h
  | tail _ step ih => exact .tail ih step

private theorem smaller {n m i : Nat} (l : i < n) (r : i < m) : i < Nat.min n m := by
  change i < (if n ≤ m then n else m)
  cases Nat.lt_or_ge m n with
  | inl h => rw [ite_eq_right (Nat.not_le_of_lt h)]; exact r
  | inr h => rw [ite_eq_left h]; exact l

private theorem reached {i n m : Nat} (l : i ≤ n) (r : i ≤ m)
    (one : i = n ∨ i = m) : i = Nat.min n m := by
  change i = (if n ≤ m then n else m)
  cases Nat.lt_or_ge m n with
  | inl h =>
    rw [ite_eq_right (Nat.not_le_of_lt h)]
    cases one with
    | inl e => rw [e] at r; exact False.elim (Nat.not_le_of_lt h r)
    | inr e => exact e
  | inr h =>
    rw [ite_eq_left h]
    cases one with
    | inl e => exact e
    | inr e => rw [e] at l; exact e.trans (Nat.le_antisymm l h)

variable {a : Site} {s : StateTb} {i : Nat}

private theorem resumed {t u exit after : StateTb} {slot : MemPlace} {keep : Bool}
    (ret : evalStepTbWithState a.p a.tm 0 exit = a.resume t i slot keep)
    (freed : deallocateLocalTb t (.indirect slot) = .ok u)
    (more : a.advance (some (a.pending i slot)) u (if keep then i + 1 else i) keep =
      .step after) :
    evalStepTbWith a.p a.tm 0 exit = .step after := by
  unfold evalStepTbWith
  rw [ret]
  unfold Site.resume
  rw [show releaseFoldTb t (some (a.pending i slot)) = .ok u from freed]
  dsimp only
  rw [more]
  rfl

/-- The count begins at the current index and ends at that index plus
the common prefix length. No fuel bound or premise about the final
count is required of the comparison callback. -/
theorem run {inv : Invariant} (calls : Calls a inv) {xs ys : Bytes}
    (left : i + xs.length = a.n.toNat) (right : i + ys.length = a.m.toNat)
    (ready : inv.ready s i xs ys) (prev : Option IteratorFoldTb)
    (post : StateTb → Prop)
    (finish : ∀ t, inv.clean t → ∃ last, a.finish t (i + common xs ys) = .step last ∧ post last) :
    ∃ first last, a.advance prev s i true = .step first ∧
      ReachesTbWith a.p a.tm first last ∧ post last := by
  induction xs generalizing s i ys prev with
  | nil =>
    have end_ : i = a.bound :=
      reached (Nat.le_of_eq left) (right ▸ Nat.le_add_right i ys.length) (.inl left)
    rw [show common [] ys = 0 from rfl] at finish
    let ⟨last, wr, done⟩ := finish s (calls.readyClean ready)
    exact ⟨last, last, (stop a prev s i true (Nat.le_of_eq end_) (.inr end_)).trans wr,
      .refl _, done⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have end_ : i = a.bound :=
        reached (left ▸ Nat.le_add_right i (x :: xs).length) (Nat.le_of_eq right) (.inr right)
      rw [show common (x :: xs) [] = 0 from rfl] at finish
      let ⟨last, wr, done⟩ := finish s (calls.readyClean ready)
      exact ⟨last, last, (stop a prev s i true (Nat.le_of_eq end_) (.inr end_)).trans wr,
        .refl _, done⟩
    | cons y ys =>
      have more : i < a.bound := by
        unfold Site.bound
        rw [← left, ← right]
        exact smaller (Nat.lt_add_of_pos_right (Nat.succ_pos _))
          (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      let ⟨t, arg, tag, slot, first, pair, start, entry⟩ := calls.enter ready
      let ⟨exit, v, u, path, ret, freed, clean, next⟩ := calls.body entry
      have begin_ := (dispatch a prev s t i more arg tag slot pair).trans start
      have mismatch (neq : equalByte x y = false) (short : common (x :: xs) (y :: ys) = 0) :
          ∃ first last, a.advance prev s i true = .step first ∧
            ReachesTbWith a.p a.tm first last ∧ post last := by
        rw [short] at finish
        let ⟨last, wr, done⟩ := finish u clean
        rw [neq] at ret
        have final_ := stop a (some (a.pending i slot)) u i false (Nat.le_of_lt more) (.inl rfl)
        have step := Anneal.MirWp.TbChoice.step_of_eval (resumed ret freed (final_.trans wr))
        exact ⟨first, last, begin_, .tail path step, done⟩
      cases cmp : byteCmp x y with
      | lt => exact mismatch (by rw [equalByte, cmp]) (by rw [common, cmp])
      | gt => exact mismatch (by rw [equalByte, cmp]) (by rw [common, cmp])
      | eq =>
        have yes : equalByte x y = true := by rw [equalByte, cmp]
        have lx : (i+1) + xs.length = a.n.toNat := by
          rw [Nat.add_assoc, Nat.add_comm 1]; exact left
        have ry : (i+1) + ys.length = a.m.toNat := by
          rw [Nat.add_assoc, Nat.add_comm 1]; exact right
        have count : i + common (x :: xs) (y :: ys) = (i+1) + common xs ys := by
          rw [common, cmp, Nat.add_assoc i 1, Nat.add_comm 1]
        rw [count] at finish
        let ⟨after, last, go, tail, ok⟩ :=
          ih lx ry (next yes) (some (a.pending i slot)) finish
        rw [yes] at ret
        have step := Anneal.MirWp.TbChoice.step_of_eval (resumed ret freed go)
        exact ⟨first, last, begin_, join (.tail path step) tail, ok⟩

/-- When the two keys are ordered, the traversal's count determines a
separator satisfying both redb debug assertions and its space bound. -/
theorem ordered {inv : Invariant} (calls : Calls a inv) {xs ys : Bytes}
    (lt : byteSlices.lt xs ys = true) (left : xs.length = a.n.toNat)
    (right : ys.length = a.m.toNat) (ready : inv.ready s 0 xs ys)
    (post : Nat → StateTb → Prop)
    (finish : ∀ t k, inv.clean t → ∃ last, a.finish t k = .step last ∧ post k last) :
    ∃ first last k, a.advance none s 0 true = .step first ∧
      ReachesTbWith a.p a.tm first last ∧ post k last ∧ k = common xs ys ∧
      ValidSeparator byteSlices xs ys
        (if k + 1 < xs.length ∧ k + 1 < ys.length then ys.take (k+1) else xs) := by
  let ⟨first, last, go, path, result⟩ := run calls ((Nat.zero_add _).trans left)
    ((Nat.zero_add _).trans right) ready none (post (common xs ys))
    (fun t safe => by rw [Nat.zero_add]; exact finish t _ safe)
  exact ⟨first, last, common xs ys, go, path, result, rfl, separator_valid lt⟩

end Anneal.Redb.KeyOrder.Prefix
