-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Memory
public import Anneal.MiriTreeBorrows.Script
public import Anneal.MirWp.V2ReturnMem
public import Trusted.MirSemantics.State

public section

/-!
The state that an execution starts with, and the memory that its caller gets
back.
-/

namespace Anneal.MiriTreeBorrows.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MiriTreeBorrows.Segments Anneal.MiriTreeBorrows.Script

/-- Allocation `aid` has `len` bytes, and no reborrow has reached it. -/
@[expose] def Fresh (st : StateTb) (aid : AllocId) (len : Nat) : Prop :=
  ∃ root, tbLookupRootTag aid st.allocRootTags = some root ∧
    root < st.nextTag ∧
    TreeIs st.tbState aid [⟨root, none, []⟩]
      (fun _ => [⟨root, miriNewAccessed .unique .none⟩]) len

/-- One step of `tbRegisterMissingAllocs`. -/
private noncomputable def register (st : StateTb) (a : Allocation) : StateTb :=
  match miriFindAllocTree? a.allocId st.tbState.allocTrees with
  | some _ => st
  | none =>
    { st with
      nextTag := st.nextTag + 1
      tbState := miriInitAllocTree st.tbState a.allocId st.nextTag
        a.bytes.length
      allocRootTags := (a.allocId, st.nextTag) :: st.allocRootTags }

private theorem register_eq (st : StateTb) (a : Allocation)
    (rest : List Allocation) :
    tbRegisterMissingAllocs st (a :: rest) =
      tbRegisterMissingAllocs (register st a) rest := rfl

private theorem foldl_snoc {α β : Type} (f : β → α → β) (x : α) :
    ∀ (xs : List α) (b : β), (xs ++ [x]).foldl f b = f (xs.foldl f b) x
  | [], _ => rfl
  | y :: xs, b => foldl_snoc f x xs (f b y)

private theorem find_snoc (aid : AllocId) (trees : List MiriAllocTree)
    (t : MiriAllocTree) :
    miriFindAllocTree? aid (trees ++ [t]) =
      if Nat.beq t.allocId aid then some t
      else miriFindAllocTree? aid trees :=
  foldl_snoc _ t trees none

private theorem root_tiles (root len : Nat) :
    Tiles (fun _ => [⟨root, miriNewAccessed .unique .none⟩]) 0
      (if Nat.beq len 0 then []
        else [⟨0, len, [⟨root, miriNewAccessed .unique .none⟩]⟩]) len := by
  cases hl : Nat.beq len 0 with
  | true => exact (nat_eq_of_beq hl).symm
  | false =>
    refine ⟨rfl, Nat.pos_of_ne_zero fun h0 => ?_, fun _ _ _ => rfl,
      Nat.zero_add _⟩
    have h0 : len = 0 := h0
    rw [h0] at hl
    cases hl

/-- A new allocation gets a tree with only a root. -/
theorem init_tree {st : MiriTbState} {aid : AllocId} {tag len : Nat}
    (h : miriFindAllocTree? aid st.allocTrees = none) :
    TreeIs (miriInitAllocTree st aid tag len) aid [⟨tag, none, []⟩]
        (fun _ => [⟨tag, miriNewAccessed .unique .none⟩]) len ∧
      SameElse aid st (miriInitAllocTree st aid tag len) := by
  let t : MiriAllocTree := ⟨aid, [⟨tag, none, []⟩],
    if Nat.beq len 0 then [] else
      [⟨0, len, [⟨tag, miriNewAccessed .unique .none⟩]⟩]⟩
  have htrees : (miriInitAllocTree st aid tag len).allocTrees =
      st.allocTrees ++ [t] := by
    dsimp only [miriInitAllocTree, miriUpsertAllocTree]
    rw [h]
  refine ⟨⟨t.segments, ?_, root_tiles _ _⟩, fun other ho => ?_⟩
  · rw [htrees, find_snoc, nat_beq_refl]
    rfl
  · rw [htrees, find_snoc, show Nat.beq t.allocId other = false from
      bool_eq_false_of_ne_true fun hb => ho (nat_eq_of_beq hb).symm]
    rfl

private theorem register_trees {st : StateTb} {a : Allocation}
    (h : miriFindAllocTree? a.allocId st.tbState.allocTrees = none) :
    (register st a).tbState.allocTrees = st.tbState.allocTrees ++
      [⟨a.allocId, [⟨st.nextTag, none, []⟩],
        if Nat.beq a.bytes.length 0 then [] else
          [⟨0, a.bytes.length,
            [⟨st.nextTag, miriNewAccessed .unique .none⟩]⟩]⟩] := by
  unfold register
  rw [h]
  dsimp only [miriInitAllocTree, miriUpsertAllocTree]
  rw [h]

private theorem register_new {st : StateTb} {a : Allocation}
    (h : miriFindAllocTree? a.allocId st.tbState.allocTrees = none) :
    Fresh (register st a) a.allocId a.bytes.length := by
  have hroots : (register st a).allocRootTags =
      (a.allocId, st.nextTag) :: st.allocRootTags := by
    unfold register
    rw [h]
  have hnext : (register st a).nextTag = st.nextTag + 1 := by
    unfold register
    rw [h]
  refine ⟨st.nextTag, ?_, ?_, _, ?_, root_tiles _ _⟩
  · rw [hroots]
    unfold tbLookupRootTag
    rw [nat_beq_refl]
    rfl
  · rw [hnext]
    exact Nat.lt_succ_self _
  · rw [register_trees h, find_snoc, nat_beq_refl]
    rfl

private theorem register_other {st : StateTb} {a : Allocation} {aid : AllocId}
    (hne : Nat.beq a.allocId aid = false) :
    miriFindAllocTree? aid (register st a).tbState.allocTrees =
        miriFindAllocTree? aid st.tbState.allocTrees ∧
      tbLookupRootTag aid (register st a).allocRootTags =
        tbLookupRootTag aid st.allocRootTags ∧
      st.nextTag ≤ (register st a).nextTag := by
  cases h : miriFindAllocTree? a.allocId st.tbState.allocTrees with
  | some t =>
    have hr : register st a = st := by
      unfold register
      rw [h]
    rw [hr]
    exact ⟨rfl, rfl, Nat.le_refl _⟩
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · rw [register_trees h, find_snoc]
      dsimp only
      rw [hne]
      rfl
    · unfold register
      rw [h]
      dsimp only [tbLookupRootTag]
      rw [hne]
      rfl
    · unfold register
      rw [h]
      exact Nat.le_succ _

private theorem Fresh.keep {aid : AllocId} {len : Nat} :
    ∀ (allocs : List Allocation) {st : StateTb}, Fresh st aid len →
      Fresh (tbRegisterMissingAllocs st allocs) aid len
  | [], _, h => h
  | a :: rest, st, h => by
    rw [register_eq]
    refine Fresh.keep rest ?_
    cases hb : Nat.beq a.allocId aid with
    | true =>
      let ⟨root, _, _, segs, hf, _⟩ := h
      have hr : register st a = st := by
        unfold register
        rw [nat_eq_of_beq hb, hf]
      rw [hr]
      exact h
    | false =>
      let ⟨root, hl, hn, segs, hf, ht⟩ := h
      let ⟨h1, h2, h3⟩ := register_other (st := st) hb
      exact ⟨root, h2.trans hl, Nat.lt_of_lt_of_le hn h3, segs, h1.trans hf, ht⟩

/-- An allocation that has a tree keeps it. -/
theorem registered_keep {aid : AllocId} {t : MiriAllocTree} :
    ∀ (allocs : List Allocation) {st : StateTb},
      miriFindAllocTree? aid st.tbState.allocTrees = some t →
      miriFindAllocTree? aid (tbRegisterMissingAllocs st
        allocs).tbState.allocTrees = some t
  | [], _, h => h
  | a :: rest, st, h => by
    rw [register_eq]
    refine registered_keep rest ?_
    cases hb : Nat.beq a.allocId aid with
    | true =>
      have hr : register st a = st := by
        unfold register
        rw [nat_eq_of_beq hb, h]
      rw [hr]
      exact h
    | false => exact (register_other hb).1.trans h

/-- Every allocation has a tree of its own at the start. -/
theorem registered {aid : AllocId} {a : Allocation} :
    ∀ (allocs : List Allocation) {st : StateTb},
      findAllocation aid allocs = some a →
      miriFindAllocTree? aid st.tbState.allocTrees = none →
      Fresh (tbRegisterMissingAllocs st allocs) aid a.bytes.length
  | [], _, h, _ => nomatch h
  | b :: rest, st, h, hn => by
    rw [register_eq]
    unfold findAllocation at h
    cases hb : Nat.beq b.allocId aid with
    | true =>
      rw [hb] at h
      cases h
      have he := nat_eq_of_beq hb
      subst he
      exact Fresh.keep rest (register_new hn)
    | false =>
      rw [hb] at h
      exact registered rest h ((register_other hb).1.trans hn)

/-- An allocation that has no root tag has no tree either. -/
private theorem unknown_register {st : StateTb} {a : Allocation}
    (h0 : 0 < st.nextTag)
    (h : ∀ aid, (tbLookupRootTag aid st.allocRootTags).getD 0 = 0 →
      miriFindAllocTree? aid st.tbState.allocTrees = none) :
    ∀ aid, (tbLookupRootTag aid (register st a).allocRootTags).getD 0 = 0 →
      miriFindAllocTree? aid (register st a).tbState.allocTrees = none := by
  intro aid haid
  cases hb : Nat.beq a.allocId aid with
  | false =>
    let ⟨h1, h2, _⟩ := register_other (st := st) hb
    rw [h2] at haid
    exact h1.trans (h aid haid)
  | true =>
    have he := nat_eq_of_beq hb
    subst he
    cases hf : miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some t =>
      have hr : register st a = st := by
        unfold register
        rw [hf]
      rw [hr] at haid
      rw [h _ haid] at hf
      cases hf
    | none =>
      unfold register at haid
      rw [hf] at haid
      dsimp only [tbLookupRootTag] at haid
      rw [nat_beq_refl] at haid
      exact absurd haid (Nat.ne_of_gt h0)

private theorem unknown_registered : ∀ (allocs : List Allocation)
    {st : StateTb}, 0 < st.nextTag →
      (∀ aid, (tbLookupRootTag aid st.allocRootTags).getD 0 = 0 →
        miriFindAllocTree? aid st.tbState.allocTrees = none) →
      ∀ aid, (tbLookupRootTag aid (tbRegisterMissingAllocs st
          allocs).allocRootTags).getD 0 = 0 →
        miriFindAllocTree? aid (tbRegisterMissingAllocs st
          allocs).tbState.allocTrees = none
  | [], _, _, h => h
  | a :: rest, st, h0, h => by
    rw [register_eq]
    refine unknown_registered rest ?_ (unknown_register h0 h)
    unfold register
    cases miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some _ => exact h0
    | none => exact Nat.succ_pos _

/-- An id that no allocation has gets no root tag. -/
private theorem no_root_registered {aid : AllocId} :
    ∀ (allocs : List Allocation) {st : StateTb},
      findAllocation aid allocs = none →
      tbLookupRootTag aid (tbRegisterMissingAllocs st allocs).allocRootTags =
        tbLookupRootTag aid st.allocRootTags
  | [], _, _ => rfl
  | a :: rest, st, h => by
    unfold findAllocation at h
    cases hb : Nat.beq a.allocId aid with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h
      rw [register_eq, no_root_registered rest h]
      exact (register_other hb).2.1

/-- Nothing else changes. -/
theorem registered_state : ∀ (allocs : List Allocation) (st : StateTb),
    tbRegisterMissingAllocs st allocs =
      { st with
        nextTag := (tbRegisterMissingAllocs st allocs).nextTag
        tbState := ⟨st.tbState.frames,
          (tbRegisterMissingAllocs st allocs).tbState.allocTrees⟩
        allocRootTags := (tbRegisterMissingAllocs st allocs).allocRootTags }
  | [], _ => rfl
  | a :: rest, st => by
    rw [register_eq, registered_state rest (register st a)]
    dsimp only
    have h : (register st a).frames = st.frames ∧
        (register st a).nextFrameId = st.nextFrameId ∧
        (register st a).tbState.frames = st.tbState.frames ∧
        (register st a).memTags = st.memTags ∧
        (register st a).callerMem = st.callerMem ∧
        (register st a).mem = st.mem ∧
        (register st a).exposedTags = st.exposedTags ∧
        (register st a).run = st.run := by
      unfold register
      cases miriFindAllocTree? a.allocId st.tbState.allocTrees <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## Facts about valid entries -/

theorem allocation_exists {aid : AllocId} {a : Allocation} :
    ∀ {seen : List AllocId} {allocs : List Allocation},
      allocIdsValid seen allocs = true →
      findAllocation aid allocs = some a → aid ≠ 0
  | _, [], _, h => nomatch h
  | seen, b :: rest, hv, h => by
    unfold allocIdsValid at hv
    unfold findAllocation at h
    cases hb : Nat.beq b.allocId aid with
    | true =>
      intro h0
      rw [nat_eq_of_beq hb, h0] at hv
      cases hv
    | false =>
      rw [hb] at h
      exact allocation_exists (bool_and_right hv) h

/-- No byte is in two disjoint spans, if one of them is that of a mutable
reference. -/
theorem disjoint_bytes {m1 m2 : Bool} {s t : Span}
    (h : spanDisjoint (m1, s.aid, s.off, s.size) (m2, t.aid, t.off, t.size) =
      true) (hm : (m1 || m2) = true) (aid : AllocId) (x : Nat) :
    ((Nat.beq s.aid aid && inside s.off s.size x) &&
      (Nat.beq t.aid aid && inside t.off t.size x)) = false :=
  bool_eq_false_of_ne_true fun hb => by
    have hs := bool_and_left hb
    have ht := bool_and_right hb
    have hs1 := nat_eq_of_beq (bool_and_left hs)
    have ht1 := nat_eq_of_beq (bool_and_left ht)
    have hs2 := inside_iff.mp (bool_and_right hs)
    have ht2 := inside_iff.mp (bool_and_right ht)
    have hn1 : Nat.beq s.size 0 = false := bool_eq_false_of_ne_true fun h0 => by
      rw [nat_eq_of_beq h0] at hs2
      exact absurd (Nat.lt_of_le_of_lt hs2.1 hs2.2) (Nat.lt_irrefl _)
    have hn2 : Nat.beq t.size 0 = false := bool_eq_false_of_ne_true fun h0 => by
      rw [nat_eq_of_beq h0] at ht2
      exact absurd (Nat.lt_of_le_of_lt ht2.1 ht2.2) (Nat.lt_irrefl _)
    unfold spanDisjoint at h
    dsimp only at h
    rw [hm, hn1, hn2, hs1, ht1, nat_beq_refl] at h
    have h : (Nat.ble (s.off + s.size) t.off ||
      Nat.ble (t.off + t.size) s.off) = true := h
    cases h1 : Nat.ble (s.off + s.size) t.off with
    | true =>
      exact absurd (Nat.lt_of_lt_of_le hs2.2 (Nat.le_trans
        ((nat_ble_iff _ _).mp h1) ht2.1)) (Nat.lt_irrefl _)
    | false =>
      rw [h1] at h
      exact absurd (Nat.lt_of_lt_of_le ht2.2 (Nat.le_trans
        ((nat_ble_iff _ _).mp h) hs2.1)) (Nat.lt_irrefl _)

private theorem any_exists {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.any p = true → ∃ x, x ∈ xs ∧ p x = true
  | [], h => nomatch h
  | x :: xs, h => by
    cases hx : p x with
    | true => exact ⟨x, .head _, hx⟩
    | false =>
      have h : (p x || xs.any p) = true := h
      rw [hx] at h
      let ⟨y, hm, hy⟩ := any_exists (xs := xs) h
      exact ⟨y, .tail _ hm, hy⟩

private theorem all_at {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → xs.all p = true → p x = true
  | _ :: _, .head _, h => bool_and_left h
  | _ :: xs, .tail _ hm, h => all_at (xs := xs) hm (bool_and_right h)

/-- Bytes outside the pointers at `words` do not carry provenance. -/
private theorem plain_range {words : List MemPlace} {aid : AllocId} :
    ∀ {bs : List AllocByte} {base : Nat} (o k : Nat),
      provOnlyInWordsTb words aid base bs = true →
      (∀ w, w ∈ words → Nat.beq w.allocId aid = true → ∀ x, base + o ≤ x →
        x < base + o + k → (Nat.ble w.offset x &&
          Nat.blt x (w.offset + (intLayout .isize).size)) = false) →
      tbBytesHaveNoProv ((bs.drop o).take k) = true
  | [], _, o, k, _, _ => by cases o <;> cases k <;> rfl
  | _ :: _, _, 0, 0, _, _ => rfl
  | b :: bs, base, 0, k + 1, h, hw => by
    unfold provOnlyInWordsTb at h
    have hb : tbBytesHaveNoProv [b] = true := by
      have hany : words.any (fun w => Nat.beq w.allocId aid &&
          Nat.ble w.offset base &&
            Nat.blt base (w.offset + (intLayout .isize).size)) = false :=
        bool_eq_false_of_ne_true fun hany => by
          let ⟨w, hm, hx⟩ := any_exists hany
          have ha := bool_and_left (bool_and_left hx)
          have hc := hw w hm ha base (Nat.le_refl _)
            (Nat.lt_add_of_pos_right (Nat.succ_pos k))
          rw [bool_and_right (bool_and_left hx), bool_and_right hx] at hc
          cases hc
      have h := bool_and_left h
      rw [hany, Bool.or_false] at h
      exact h
    have hrest := plain_range (bs := bs) (base := base + 1) 0 k
      (bool_and_right h) fun w hm ha x hl hu =>
        hw w hm ha x (Nat.le_of_succ_le hl)
          (Nat.lt_of_lt_of_eq hu (Nat.add_right_comm base 1 k))
    cases b with
    | uninit => exact hrest
    | init _ prov =>
      cases prov with
      | none => exact hrest
      | some _ => cases hb
  | _ :: bs, base, o + 1, k, h, hw => by
    unfold provOnlyInWordsTb at h
    refine plain_range (bs := bs) (base := base + 1) o k (bool_and_right h) ?_
    rw [Nat.add_assoc base 1 o, Nat.add_comm 1 o]
    exact hw

/-- The bytes of a range do not carry provenance if the arguments, which store
pointers at `words`, store none there. -/
theorem no_provenance {tys : List MirTy} {args : List Val} {cm : CallerMemory}
    {words : List MemPlace} {aid : AllocId} {a : Allocation} (off size : Nat)
    (h : callerBytesPlainTb tys args cm = true)
    (hwords : argPtrWordsTb tys args = words)
    (hfind : findAllocation aid cm.allocations = some a)
    (hapart : ∀ w, w ∈ words → Nat.beq w.allocId aid = true → ∀ x, off ≤ x →
      x < off + size → (Nat.ble w.offset x &&
        Nat.blt x (w.offset + (intLayout .isize).size)) = false) :
    tbBytesHaveNoProv ((a.bytes.drop off).take size) = true := by
  unfold callerBytesPlainTb at h
  rw [hwords] at h
  have ha := all_at (Anneal.MirWp.findAllocation_mem hfind) h
  rw [Anneal.MirWp.findAllocation_allocId_eq hfind] at ha
  refine plain_range off size ha ?_
  rw [Nat.zero_add]
  exact hapart

/-- No byte has provenance, in the words of the byte codec. -/
theorem no_provenance_bytes : ∀ {bs : List AllocByte},
    tbBytesHaveNoProv bs = true → anyByteHasProv bs = false
  | [], _ => rfl
  | .uninit :: bs, h => no_provenance_bytes (bs := bs) h
  | .init _ none :: bs, h => no_provenance_bytes (bs := bs) h
  | .init _ (some _) :: _, h => nomatch h

/-! ## The initial state -/

/-- What `initStateTbWith` checks of the program. -/
@[expose] noncomputable def Starts (p : Program) (body : Body) : Prop :=
  (!Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 3) = false ∧
    Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
    (body.isExternal || body.basicBlocks.isEmpty ||
      !Nat.blt body.argumentCount body.locals.length ||
      !storageAnnotationsInBounds body || !discriminantTypesValidV2 body ||
      !castTypesValid body || !assertConditionTypesValid body ||
      (body.locals.any isTxnLocal &&
        !transactionLocalsWith isServiceBufferTb body.argumentCount
          body.locals) ||
      !body.locals.all isSupportedTbLocalTy ||
      bodyMixesHeapHandleAndRawPtrTb body) = false ∧
    (!((p.vtables.isEmpty && body.vtables.isEmpty) ||
        vtableDescListBeq body.vtables p.vtables) ||
      (bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables)) =
        false ∧
    body.vtables = p.vtables

/-- The trees and root tags of the initial state. -/
@[expose] noncomputable def allocated (cm : CallerMemory) (m : MemoryState) :
    StateTb :=
  tbRegisterMissingAllocs
    { frames := [], nextFrameId := 1, nextTag := 1
      tbState := { frames := [], allocTrees := [] }, memTags := []
      allocRootTags := [], callerMem := cm, mem := m } m.allocations

/-- The root tag of an allocation. -/
@[expose] noncomputable def rootOf (st : StateTb) (aid : AllocId) : Nat :=
  (tbLookupRootTag aid st.allocRootTags).getD 0

private theorem fresh_root {st : StateTb} {aid : AllocId} {len : Nat}
    (h : Fresh st aid len) :
    tbLookupRootTag aid st.allocRootTags = some (rootOf st aid) ∧
      rootOf st aid < st.nextTag ∧
      TreeIs st.tbState aid [⟨rootOf st aid, none, []⟩]
        (fun _ => [⟨rootOf st aid, miriNewAccessed .unique .none⟩]) len := by
  let ⟨root, hl, hlt, ht⟩ := h
  have hr : rootOf st aid = root := by
    unfold rootOf
    rw [hl]
    rfl
  rw [hr]
  exact ⟨hl, hlt, ht⟩

theorem root_tag {cm : CallerMemory} {m : MemoryState} {aid : AllocId}
    {a : Allocation} (h : findAllocation aid m.allocations = some a) :
    tbLookupRootTag aid (allocated cm m).allocRootTags =
      some (rootOf (allocated cm m) aid) :=
  (fresh_root (registered m.allocations h rfl)).1

/-- An id that no allocation has gets no root tag, which `rootOf` gives as
0. -/
theorem no_root {cm : CallerMemory} {m : MemoryState} {aid : AllocId}
    (h : findAllocation aid m.allocations = none) :
    rootOf (allocated cm m) aid = 0 := by
  unfold rootOf allocated
  rw [no_root_registered m.allocations h]
  rfl

/-- A script that runs for every byte can start. -/
theorem start {cm : CallerMemory} {m : MemoryState} {spans : List Span}
    {ops : List Op} (hids : allocIdsValid [] m.allocations = true)
    (hspans : ∀ s, s ∈ spans → ∃ a,
      findAllocation s.aid m.allocations = some a ∧
        s.off + s.size ≤ a.bytes.length)
    (hrun : ∀ s, s ∈ spans → ∀ x, run (inAlloc s.aid spans)
      (withByte s.aid x spans) ops [] rootTree rootEntries = true) :
    Runs spans (rootOf (allocated cm m))
      (fun i => (allocated cm m).nextTag + i)
      (allocated cm m).tbState [] ops :=
  .start
    (by
      unfold allocated
      rw [registered_state])
    (unknown_registered m.allocations (Nat.succ_pos 0) fun _ _ => rfl)
    (fun s hs => by
      let ⟨a, ha, _⟩ := hspans s hs
      let ⟨_, hlt, ht⟩ := fresh_root (registered m.allocations
        (st := { frames := [], nextFrameId := 1, nextTag := 1
                 tbState := { frames := [], allocTrees := [] }, memTags := []
                 allocRootTags := [], callerMem := cm, mem := m }) ha rfl)
      refine ⟨allocation_exists hids ha, hlt, _, ht, fun t ht he => ?_⟩
      let ⟨b, hb, hle⟩ := hspans t ht
      rw [he, ha] at hb
      cases hb
      exact hle) hrun

/-- The reborrow of the first of the arguments. -/
theorem retag {tmeta : TbTypeMeta} {st st1 st2 : StateTb} {fid : Option Nat}
    {idx : Nat} {ty : MirTy} {tys : List MirTy} {v : Val} {vs : List Val}
    {tag tag' : TbTagVal} {tags tags' : List TbTagVal}
    {vtables : List VTableDesc}
    (h : tbReborrowVal st fid .fnEntry tmeta.implicitWrites ty v tag
      (lookupLocalFacts idx tmeta.localFacts)
      (lookupPointeeSize idx tmeta.pointeeSizes) vtables
      tmeta.structFieldFacts = .ok (st1, tag'))
    (h' : tbRetagParamsLoop tmeta st1 fid (idx + 1) tys vs tags vtables =
      .ok (st2, tags')) :
    tbRetagParamsLoop tmeta st fid idx (ty :: tys) (v :: vs) (tag :: tags)
      vtables = .ok (st2, tag' :: tags') := by
  change (match tbReborrowVal st fid .fnEntry tmeta.implicitWrites ty v tag
      (lookupLocalFacts idx tmeta.localFacts)
      (lookupPointeeSize idx tmeta.pointeeSizes) vtables
      tmeta.structFieldFacts with
    | .error k => (.error k : Except FaultKind (StateTb × List TbTagVal))
    | .ok (st1, tag) =>
      match tbRetagParamsLoop tmeta st1 fid (idx + 1) tys vs tags vtables with
      | .error k => .error k
      | .ok (st2, tags) => .ok (st2, tag :: tags)) = _
  rw [h]
  dsimp only
  rw [h']

/-- `entryRefsValidTb` of arguments that own no references. -/
theorem refs_of_list {tmeta : TbTypeMeta} {m : MemoryState} {i : Nat}
    {tys : List MirTy} {vs : List Val} {vtables : List VTableDesc}
    (h : tbRefsValidList tmeta m i tys vs vtables = true)
    (hborrows : tbOwnerBorrowSpanList m tys vs = .ok []) :
    entryRefsValidTb tmeta m i tys vs vtables = true := by
  unfold entryRefsValidTb
  rw [h, hborrows]
  rfl

private theorem no_dyn {t : MirTy} {ts : List MirTy}
    (h : tyListHasDynV2 (t :: ts) = false) :
    tyHasDynV2 t = false ∧ tyListHasDynV2 ts = false := by
  have h : (tyHasDynV2 t || tyListHasDynV2 ts) = false := h
  cases ht : tyHasDynV2 t with
  | true => rw [ht] at h; cases h
  | false => rw [ht] at h; exact ⟨rfl, h⟩

/-- What a value owns together with what the later ones own, if the model knows
both. -/
@[expose] noncomputable def joinRoots (first others : Option (List OwnedRootV2)) :
    Option (List OwnedRootV2) :=
  match first, others with
  | some rs, some others => some (rs ++ others)
  | _, _ => none

theorem owned_roots_cons {m : MemoryState} {ty : MirTy} {tys : List MirTy}
    {v : Val} {vs : List Val} :
    ownedRootsListV2 m (ty :: tys) (v :: vs) =
      joinRoots (ownedRootsV2 m ty v) (ownedRootsListV2 m tys vs) := by
  unfold joinRoots
  rfl

private theorem owned_root {vtables : List VTableDesc} {m : MemoryState}
    {ty : MirTy} {v : Val} (h : tyHasDynV2 ty = false) :
    ownedRootsWithVTablesV2 vtables m ty v = ownedRootsV2 m ty v := by
  have h : (!tyHasDynV2 ty) = true := by rw [h]; rfl
  -- Not `unfold`: its equation would add 14 `_sparseCasesOn` helpers.
  cases ty with
  | ref _ t => cases t <;> cases v <;> exact ite_true_of h
  | option t =>
    cases v with
    | optionVal o => cases o <;> exact ite_true_of h
    | _ => exact ite_true_of h
  | _ => cases v <;> exact ite_true_of h

/-- Without trait objects, the vtables do not matter for ownership. -/
theorem owned_roots {vtables : List VTableDesc} {m : MemoryState} :
    ∀ {tys : List MirTy} {vs : List Val}, tyListHasDynV2 tys = false →
      ownedRootsListWithVTablesV2 vtables m tys vs = ownedRootsListV2 m tys vs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, v :: vs, h => by
    let ⟨ht, hts⟩ := no_dyn h
    have hjoin : joinRoots (ownedRootsWithVTablesV2 vtables m t v)
        (ownedRootsListWithVTablesV2 vtables m ts vs) =
          ownedRootsListWithVTablesV2 vtables m (t :: ts) (v :: vs) := by
      unfold joinRoots
      rfl
    rw [← hjoin, owned_root ht, owned_roots hts]
    exact owned_roots_cons.symm

/-- The initial state of a valid entry, given the reborrows of its arguments. If
the run is watched, no argument may lead to a pointer that keeps the root tag of
its allocation, or to a place that needs a witness. -/
theorem init [runs : RunWatch] {p : Program} {progMeta : TbProgramMeta}
    {q : Query} {body : Body}
    {tb : MiriTbState} {st : StateTb} {tags : List TbTagVal}
    (hp : Starts p body)
    (hq : ValidEntryArgsTbWith
      (lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta) body q)
    (hbegin : miriBeginFrame (allocated q.callerMem (entryMemoryForArgsV2
      q.callerMem ((body.locals.drop 1).take body.argumentCount)
      q.args)).tbState 1 = .ok tb)
    (hretag :
      let tys := (body.locals.drop 1).take body.argumentCount
      let m := entryMemoryForArgsV2 q.callerMem tys q.args
      let st0 := allocated q.callerMem m
      tbRetagParamsLoop
        (lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta)
        { frames := [], nextFrameId := 2, nextTag := st0.nextTag, tbState := tb
          memTags := tbSeedEntryMemTags st0.allocRootTags m tys q.args []
            p.vtables
          allocRootTags := st0.allocRootTags, callerMem := q.callerMem
          mem := m }
        (some 1) 1 tys q.args
        (q.args.map (tbStampValFromRoots st0.allocRootTags)) p.vtables =
          .ok (st, tags))
    (hroots : runs.watched = true → tbNeedsTracking body
      (lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta)
      ((body.locals.drop 1).take body.argumentCount) = false := by
        intro _; rfl)
    (hwitness : runs.watched = true →
      ((body.locals.drop 1).take body.argumentCount).any tyNeedsWitnessTb =
        false := by intro _; rfl) :
    initStateTbWith p progMeta q =
      let frames : List FrameTb := [{
        frameId := 1
        frame := {
          defId := p.entryDefId, blockIdx := 0, stmtIdx := 0
          locals := initLocalsLoop body q.args 0 body.locals }
        localTags := tbInitCallLocalTags body.argumentCount tags 0
          body.locals }]
      match runs with
      | ⟨false⟩ => .ok { st with frames := frames }
      | ⟨true⟩ => .ok { tbEnterBody body { st with run := {
          argTys := (body.locals.drop 1).take body.argumentCount
          args := q.args
          argTags := tags
          memTags := st.memTags
          tmeta := lookupBodyTbMeta p.entryDefId body.tbMeta
            progMeta.bodyMeta
          isUnsafe := body.isUnsafe
          fnPtrs := programHasFnPtrTb p
          madeFnPtrs := programFnPtrsTb p
          unsafeFnPtrs := programUnsafeFnPtrsTb p } } with frames := frames } := by
  let ⟨h1, h2, h3, h4, h5⟩ := hp
  let ⟨hmem, hargs, hrefs, hdisjoint, howned⟩ := hq
  rw [h5] at hrefs hdisjoint howned
  have howned : ownedTreeOkWithVTablesV2 p.vtables (entryMemoryForArgsV2
      q.callerMem ((body.locals.drop 1).take body.argumentCount) q.args)
      ((body.locals.drop 1).take body.argumentCount) q.args = true := by
    cases hdyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount)
      with
    | true =>
      rw [hdyn, ite_false_of (show ¬ (!true) = true from
        fun h => nomatch h)] at howned
      exact howned
    | false =>
      rw [hdyn, ite_true_of (show (!false) = true from rfl)] at howned
      unfold ownedTreeOkWithVTablesV2
      rw [owned_roots hdyn]
      exact howned
  unfold initStateTbWith
  rw [h1, hmem, h2]
  dsimp only
  rw [h3, h4, hargs, hrefs, howned]
  dsimp only at hdisjoint hretag
  have hspans : ∀ {b c : Bool}, (b = true → c = true) → (b && !c) = false :=
    fun {b c} h => by
      cases b with
      | false => rfl
      | true => rw [h rfl]; rfl
  rw [hspans hdisjoint]
  have hbegin : miriBeginFrame (tbRegisterMissingAllocs
    { frames := [], nextFrameId := 1, nextTag := 1
      tbState := { frames := [], allocTrees := [] }, memTags := []
      allocRootTags := [], callerMem := q.callerMem
      mem := entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args }
    (entryMemoryForArgsV2 q.callerMem ((body.locals.drop 1).take
      body.argumentCount) q.args).allocations).tbState 1 = .ok tb := hbegin
  rw [hbegin]
  dsimp only [Bool.not]
  rw [registered_state]
  unfold allocated at hretag
  dsimp only
  rw [hretag]
  cases runs with
  | mk watched => cases watched with
    | false => rfl
    | true =>
      dsimp only
      rw [hroots rfl, hwitness rfl]
      rfl

/-! ## The memory of the caller -/

private theorem extract_ids {m : MemoryState} :
    ∀ {allocs : List Allocation} {seen : List AllocId},
      allocIdsValid seen allocs = true →
      (∀ a, a ∈ allocs → ∀ b, findAllocation a.allocId m.allocations = some b →
        b.allocId = a.allocId ∧ b.bytes.length = a.bytes.length ∧
          b.alignLog2 = a.alignLog2) →
      allocIdsValid seen (extractCallerAllocations m allocs) = true
  | [], _, _, _ => rfl
  | a :: rest, seen, hv, h => by
    have hrest := extract_ids (m := m) (bool_and_right hv)
      fun b hb => h b (.tail _ hb)
    unfold allocIdsValid at hv
    unfold extractCallerAllocations
    dsimp only
    unfold allocIdsValid
    cases hf : findAllocation a.allocId m.allocations with
    | none =>
      dsimp only [Option.getD]
      rw [bool_and_left hv, hrest]
      rfl
    | some b =>
      let ⟨h1, h2, h3⟩ := h a (.head _) b hf
      dsimp only [Option.getD]
      rw [h1, h2, h3, bool_and_left hv, hrest]
      rfl

private theorem find_replaced {new : Allocation} {aid : AllocId} :
    ∀ {allocs : List Allocation} {b : Allocation},
      findAllocation aid (replaceAllocation new allocs) = some b →
      b = new ∨ findAllocation aid allocs = some b
  | [], _, h => nomatch h
  | c :: allocs, b, h => by
    unfold replaceAllocation at h
    cases hc : Nat.beq c.allocId new.allocId with
    | true =>
      rw [hc, ite_true_of rfl] at h
      unfold findAllocation at h
      unfold findAllocation
      rw [nat_eq_of_beq hc]
      cases hn : Nat.beq new.allocId aid with
      | true => rw [hn] at h; cases h; exact .inl rfl
      | false => rw [hn] at h; exact .inr h
    | false =>
      rw [hc, ite_false_of (fun h => nomatch h)] at h
      unfold findAllocation at h
      unfold findAllocation
      cases hn : Nat.beq c.allocId aid with
      | true => rw [hn] at h; exact .inr h
      | false => rw [hn] at h; exact find_replaced h

private theorem drop_length {α : Type} : ∀ (n : Nat) (xs : List α),
    (xs.drop n).length = xs.length - n
  | 0, _ => rfl
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs =>
    (drop_length n xs).trans (Nat.succ_sub_succ_eq_sub xs.length n).symm

/-- The caller gets valid memory back after a write to an allocation. -/
theorem valid_after_write {cm : CallerMemory} {aid : AllocId} {a : Allocation}
    {off : Nat} {bytes : List AllocByte} (hv : validCallerMemory cm = true)
    (hfind : findAllocation aid cm.allocations = some a)
    (hbounds : off + bytes.length ≤ a.bytes.length) :
    validCallerMemory (extractCallerMemory cm (spliced
      (entryMemoryWithCaller cm) a off bytes)) = true := by
  refine extract_ids hv fun c hc b hb => ?_
  have hunique := find_of_valid hv c hc
  let new : Allocation := { a with
    bytes := a.bytes.take off ++ bytes ++ a.bytes.drop (off + bytes.length) }
  have hb : findAllocation c.allocId (replaceAllocation new cm.allocations) =
    some b := hb
  cases find_replaced hb with
  | inr h => rw [hunique] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | inl h =>
    have hid : new.allocId = c.allocId := by
      rw [← h]
      exact Anneal.MirWp.findAllocation_allocId_eq hb
    have ha : a.allocId = aid := Anneal.MirWp.findAllocation_allocId_eq hfind
    have he : a = c := by
      rw [← ha, show a.allocId = c.allocId from hid, hunique] at hfind
      cases hfind
      rfl
    subst he h
    refine ⟨rfl, ?_, rfl⟩
    have htake : (a.bytes.take off).length = off :=
      Anneal.MirWp.list_drop_take_len 0 off a.bytes (by
        rw [Nat.zero_add]
        exact Nat.le_trans (Nat.le_add_right _ _) hbounds)
    dsimp only [new]
    rw [List.length_append, List.length_append, htake, drop_length,
      Nat.add_sub_of_le hbounds]

end Anneal.MiriTreeBorrows.Entry

end
