-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics.State

namespace CountRoots
open Trusted.MirAst Trusted.MirSemantics

noncomputable def base (cm : CallerMemory) : StateTb :=
  { frames := [], nextFrameId := 1, nextTag := 1, tbState := ⟨[], []⟩,
    memTags := [], allocRootTags := [], callerMem := cm,
    mem := entryMemoryWithCaller cm }

noncomputable def regs (cm : CallerMemory) : StateTb :=
  tbRegisterMissingAllocs (base cm) cm.allocations

/-- The tree installed by `miriInitAllocTree`. A zero-byte allocation still
has a root tag but carries no byte permissions. -/
def rootTree (id root size : Nat) : MiriAllocTree :=
  { allocId := id, tree := [⟨root, none, []⟩],
    segments := if Nat.beq size 0 then []
      else [⟨0, size, [⟨root, miriNewAccessed .unique .none⟩]⟩] }

theorem miriFindAllocation_eq (id : AllocId) (xs : List Allocation) :
    miriFindAllocation id xs = findAllocation id xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [miriFindAllocation, findAllocation, ih]

private theorem register_preserves (st : StateTb) (xs : List Allocation) :
    let after := tbRegisterMissingAllocs st xs
    after.tbState.frames = st.tbState.frames ∧ after.mem = st.mem ∧
      after.callerMem = st.callerMem := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a xs ih =>
    rw [tbRegisterMissingAllocs]
    cases miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some _ => exact ih st
    | none => apply ih

theorem regs_preserves (cm : CallerMemory) :
    (regs cm).tbState.frames = [] ∧ (regs cm).mem = entryMemoryWithCaller cm ∧
      (regs cm).callerMem = cm :=
  register_preserves (base cm) cm.allocations

-- The tree lookup folds from the left. A fresh tree goes at the end, so
-- its id determines whether the final step replaces the previous result.
private theorem find_init {tb : MiriTbState} {fresh : AllocId}
    (missing : miriFindAllocTree? fresh tb.allocTrees = none)
    (id root size : Nat) :
    miriFindAllocTree? id (miriInitAllocTree tb fresh root size).allocTrees =
      if Nat.beq fresh id then some (rootTree fresh root size)
      else miriFindAllocTree? id tb.allocTrees := by
  let t := rootTree fresh root size
  let step := fun (acc : Option MiriAllocTree) (x : MiriAllocTree) =>
    if Nat.beq x.allocId id then some x else acc
  have h (trees : List MiriAllocTree) (acc : Option MiriAllocTree) :
      (trees ++ [t]).foldl step acc = step (trees.foldl step acc) t := by
    induction trees generalizing acc with
    | nil => rfl
    | cons x xs ih => exact ih (step acc x)
  simp only [miriInitAllocTree, miriUpsertAllocTree, missing]
  exact h tb.allocTrees none

private def Registered (st : StateTb) (id size : Nat) : Prop :=
  ∃ root, root < st.nextTag ∧
    tbLookupRootTag id st.allocRootTags = some root ∧
    miriFindAllocTree? id st.tbState.allocTrees = some (rootTree id root size)

-- An existing tree causes registration to skip that id. Each other new
-- tree gets a fresh tag, leaving both lookups for this id unchanged.
private theorem keep_root {id size : Nat} (st : StateTb) (xs : List Allocation)
    (h : Registered st id size) :
    Registered (tbRegisterMissingAllocs st xs) id size := by
  induction xs generalizing st with
  | nil => exact h
  | cons b xs ih =>
    rw [tbRegisterMissingAllocs]
    cases hb : miriFindAllocTree? b.allocId st.tbState.allocTrees with
    | some _ => exact ih st h
    | none =>
      apply ih
      cases h with
      | intro root hr =>
        have hne : Nat.beq b.allocId id = false := by
          cases he : Nat.beq b.allocId id with
          | false => rfl
          | true =>
            rw [Nat.eq_of_beq_eq_true he, hr.2.2] at hb
            cases hb
        refine ⟨root, Nat.lt_succ_of_lt hr.1, ?_, ?_⟩
        · simp only [tbLookupRootTag, hne]
          exact hr.2.1
        · simp only [find_init hb, hne]
          exact hr.2.2

private theorem register_root {id : AllocId} {a : Allocation}
    (st : StateTb) (xs : List Allocation)
    (missing : miriFindAllocTree? id st.tbState.allocTrees = none)
    (found : findAllocation id xs = some a) :
    Registered (tbRegisterMissingAllocs st xs) id a.bytes.length := by
  induction xs generalizing st with
  | nil => cases found
  | cons b xs ih =>
    rw [findAllocation] at found
    rw [tbRegisterMissingAllocs]
    cases he : Nat.beq b.allocId id with
    | true =>
      rw [he] at found
      have hba : b = a := Option.some.inj found
      subst a
      have hid := Nat.eq_of_beq_eq_true he
      subst id
      rw [missing]
      apply keep_root
      refine ⟨st.nextTag, Nat.lt_succ_self _, ?_, ?_⟩
      · simp only [tbLookupRootTag, Nat.beq_refl]
        rfl
      · simp only [find_init missing, Nat.beq_refl]
        rfl
    | false =>
      rw [he] at found
      cases hb : miriFindAllocTree? b.allocId st.tbState.allocTrees with
      | some _ => exact ih st missing found
      | none =>
        refine ih _ ?_ found
        simp only [find_init hb, he]
        exact missing

/-- Both `findAllocation` and registration use the first occurrence of an id.
The caller memory validity check is unnecessary for this lookup. -/
theorem regs_root {cm : CallerMemory} {id : AllocId} {a : Allocation}
    (found : findAllocation id cm.allocations = some a) :
    ∃ root, root < (regs cm).nextTag ∧
      tbLookupRootTag id (regs cm).allocRootTags = some root ∧
      miriFindAllocTree? id (regs cm).tbState.allocTrees =
        some (rootTree id root a.bytes.length) :=
  register_root (base cm) cm.allocations rfl found

theorem regs_begin_frame (cm : CallerMemory) :
    miriBeginFrame (regs cm).tbState 1 =
      .ok ⟨[⟨1, []⟩], (regs cm).tbState.allocTrees⟩ := by
  unfold miriBeginFrame
  rw [(regs_preserves cm).1]
  rfl

/-- With default type metadata, entry retags a single shared reference by
reborrowing the outer pointer at the allocation's root tag. -/
theorem retag_single_shared [TargetLayoutProfile] {st st' : StateTb}
    {p : PtrVal} {id root size : Nat} {ty : MirTy} {tag : TbTagVal}
    (hp : p.allocId = some id)
    (hroot : tbLookupRootTag id st.allocRootTags = some root)
    (hsize : tbPointeeSize ty none none = some size)
    (hborrow : tbReborrowOnePtr st (some 1) .fnEntry true .shared false p
      (.ptrTag (some root)) {} size = .ok (st', tag)) :
    tbRetagParamsLoop {} st (some 1) 1 [.ref .shared ty] [.ptr p]
      ([Val.ptr p].map (tbStampValFromRoots st.allocRootTags)) [] =
        .ok (st', [tag]) := by
  have stamp : [Val.ptr p].map (tbStampValFromRoots st.allocRootTags) =
      [TbTagVal.ptrTag (some root)] := by
    simp only [List.map, tbStampValFromRoots, hp, hroot]
  have step : tbReborrowVal st (some 1) .fnEntry true (.ref .shared ty)
      (.ptr p) (.ptrTag (some root)) {} none [] [] = .ok (st', tag) := by
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some n => tbReborrowOnePtr st (some 1) .fnEntry true .shared false p
          (.ptrTag (some root)) {} n) = _
    rw [hsize]
    exact hborrow
  rw [stamp, tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [step]
  rfl

end CountRoots
