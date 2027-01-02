-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Prune

public section

/-!
Tree Borrows operations as a script that evaluation can check.

A script names tags and ranges of bytes by small numbers, whatever they are in
an execution. What it does to a byte depends only on which ranges are in the
allocation of the byte, and on which of them have the byte. It has no undefined
behavior in any execution if `run` is true for each combination.

A script can use the numbers of tags again that it does not need any more
(`Op.forget`). So one script describes every iteration of a loop.
-/

namespace Anneal.MiriTreeBorrows.Script

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Segments
open Anneal.MiriTreeBorrows.Rename
open Anneal.MiriTreeBorrows.Prune

/-! ## Scripts -/

/-- A check of the tree and the states of a byte. It also gets the ranges that
the allocation of the byte has and those that have the byte, as functions that
it only applies (`congr`). -/
structure Check where
  ok : (Nat → Bool) → (Nat → Bool) → List MiriTopoNode → List MiriTagEntry →
    Bool
  congr : ∀ {here here' has has' : Nat → Bool}, (∀ i, here i = here' i) →
    (∀ i, has i = has' i) → ∀ T E, ok here has T E = ok here' has' T E

/-- An operation. A tag that a frame protects is recorded with its range. -/
inductive Op where
  /-- An access to range `i` through `tag`. -/
  | access (i tag : Nat) (kind : MiriAccessKind)
  /-- A reborrow of range `i` through `parent` as `new`. If `prot` is a frame,
  it protects `new`, and `implicit` gives implicit writes. -/
  | reborrow (i parent new : Nat) (kind : MiriRefKind) (prot : Option Nat)
      (implicit : Bool)
  /-- The start of a frame. -/
  | enter (fid : Nat)
  /-- The end of a frame, with the release of the tags that it protects. -/
  | exit (fid : Nat)
  /-- The tags from `m + 1` to `m + d` are not used any more. The next new tag
  gets the number `m + 1`. This is not an operation of the execution. -/
  | forget (m d : Nat)
  /-- A check, which is not an operation of the execution either. -/
  | check (c : Check)

@[expose] def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => bitAt bs i

/-- The protected tags of an allocation that has the ranges `here`. -/
@[expose] def guarded (here : Nat → Bool) (F : List MiriFrameProtectors) :
    List Nat :=
  F.foldl (fun acc f => f.protectedTags.foldl (fun acc p =>
    if here p.1 then acc ++ [p.2] else acc) acc) []

@[expose] def Op.frames (F : List MiriFrameProtectors) :
    Op → List MiriFrameProtectors
  | .access _ _ _ => F
  | .reborrow i _ new _ prot _ =>
    (miriRegisterProtectorOpt ⟨F, []⟩ prot i new).frames
  | .enter fid => ⟨fid, []⟩ :: F
  | .exit fid => (miriEndCall ⟨F, []⟩ fid).frames
  | .forget _ _ | .check _ => F

@[expose] def Op.tree (here : Nat → Bool) (T : List MiriTopoNode) :
    Op → List MiriTopoNode
  | .reborrow i parent new _ _ _ =>
    if here i then miriInsertChildTopo T parent new else T
  | .forget m _ => Prune.nodes (without (above m T)) T
  | .access _ _ _ | .enter _ | .exit _ | .check _ => T

/-- The state of a new tag inside and outside of its range, and the access that
a reborrow makes through its parent. -/
@[expose] def newStates (kind : MiriRefKind) (entry implicit : Bool) :
    Option (MiriLocState × MiriLocState × MiriAccessKind) :=
  let perm := miriSelectRetagPerm kind true true entry (entry && implicit)
  match miriInitialInsideLoc 0 perm entry with
  | .error _ => none
  | .ok inLoc =>
    match miriInitialOutsideLoc 0
        (miriSelectRetagPerm kind false true entry (entry && implicit)) entry
      with
    | .error _ => none
    | .ok outLoc =>
      match miriAssociatedAccess perm with
      | none => none
      | some kind => some (inLoc, outLoc, kind)

@[expose] def entriesOf : MiriTbResult MiriSegment → Option (List MiriTagEntry)
  | .ok seg => some seg.entries
  | .err _ _ => none

/-- The states after an access that is made if `touched`. -/
@[expose] def accessByte (T : List MiriTopoNode) (P : List Nat) (tag : Nat)
    (kind : MiriAccessKind) (touched : Bool) (E : List MiriTagEntry) :
    Option (List MiriTagEntry) :=
  if touched then entriesOf (miriPerformSegmentAccess T P tag kind
    .visitChildrenOfAccessed ⟨0, 0, E⟩) else some E

/-- The states after the release of protected tags. -/
@[expose] def releaseByte (here : Nat → Bool) (T : List MiriTopoNode)
    (P : List Nat) :
    List (Nat × Nat) → List MiriTagEntry → Option (List MiriTagEntry)
  | [], E => some E
  | (i, tag) :: tags, E =>
    if here i then
      if usable T tag then
        match entriesOf (releaseSegment T P tag ⟨0, 0, E⟩) with
        | none => none
        | some E' => releaseByte here T P tags E'
      else none
    else releaseByte here T P tags E

/-- The states of the tags of a byte after the operation. `none` if it is
undefined behavior there, or its tags and frames are not there. The allocation
has the ranges `here`, and the byte is in the ranges `has`. -/
@[expose] def Op.byte (here has : Nat → Bool) (F : List MiriFrameProtectors)
    (T : List MiriTopoNode) (E : List MiriTagEntry) :
    Op → Option (List MiriTagEntry)
  | .access i tag kind =>
    if here i then
      if usable T tag then
        accessByte T (guarded here F) tag kind (has i) E
      else none
    else some E
  | .reborrow i parent new kind prot implicit =>
    if here i then
      if usable T parent && (miriFindTopoNode? new T).isNone then
        match newStates kind (miriIsProtectedOpt prot) implicit with
        | none => none
        | some (inLoc, outLoc, kind) =>
          match accessByte T (guarded here
              (miriRegisterProtectorOpt ⟨F, []⟩ prot i new).frames)
              parent kind (has i) E with
          | none => none
          | some E' => some (reborrowed T parent new outLoc.sifa
              (if has i then inLoc else outLoc) E')
      else none
    else some E
  | .enter _ => some E
  | .exit fid =>
    match miriFindFrame? fid F with
    | none => none
    | some f => releaseByte here T (guarded here F) f.protectedTags E
  | .forget m d =>
    if forgettable m d T E then
      some (Prune.entries (without (above m T)) E)
    else none
  | .check c => if c.ok here has T E then some E else none

private theorem foldl_congr {α β : Type} {f g : β → α → β}
    (h : ∀ b a, f b a = g b a) :
    ∀ (xs : List α) (b : β), xs.foldl f b = xs.foldl g b
  | [], _ => rfl
  | x :: xs, b =>
    (congrArg (fun b => xs.foldl f b) (h b x)).trans (foldl_congr h xs _)

section Congr

variable {here here' has has' : Nat → Bool}

private theorem guarded_congr (h1 : ∀ i, here i = here' i)
    (F : List MiriFrameProtectors) : guarded here F = guarded here' F := by
  unfold guarded
  refine foldl_congr (fun acc f => foldl_congr (fun acc p => ?_) _ _) _ _
  rw [h1 p.1]

private theorem releaseByte_congr (h1 : ∀ i, here i = here' i)
    {T : List MiriTopoNode} {P : List Nat} :
    ∀ (tags : List (Nat × Nat)) (E : List MiriTagEntry),
      releaseByte here T P tags E = releaseByte here' T P tags E
  | [], _ => rfl
  | (i, tag) :: tags, E => by
    unfold releaseByte
    rw [h1 i]
    cases here' i with
    | false => exact releaseByte_congr h1 tags E
    | true =>
      cases usable T tag with
      | false => rfl
      | true =>
        cases entriesOf (releaseSegment T P tag ⟨0, 0, E⟩) with
        | none => rfl
        | some E' => exact releaseByte_congr h1 tags E'

/-- What an operation does to the tree only depends on the ranges that the
allocation has. -/
theorem tree_congr (h1 : ∀ i, here i = here' i) {T : List MiriTopoNode} :
    ∀ op : Op, op.tree here T = op.tree here' T
  | .reborrow i _ _ _ _ _ => by dsimp only [Op.tree]; rw [h1 i]
  | .access _ _ _ | .enter _ | .exit _ | .forget _ _ | .check _ => rfl

/-- What an operation does to a byte only depends on the ranges that the
allocation and the byte are in. -/
theorem byte_congr (h1 : ∀ i, here i = here' i) (h2 : ∀ i, has i = has' i)
    {F : List MiriFrameProtectors} {T : List MiriTopoNode}
    {E : List MiriTagEntry} :
    ∀ op : Op, op.byte here has F T E = op.byte here' has' F T E
  | .access i _ _ | .reborrow i _ _ _ _ _ => by
    dsimp only [Op.byte]
    rw [h1 i, h2 i, guarded_congr h1]
  | .exit fid => by
    dsimp only [Op.byte]
    cases miriFindFrame? fid F with
    | none => rfl
    | some f =>
      dsimp only
      rw [guarded_congr h1]
      exact releaseByte_congr h1 _ _
  | .check c => by dsimp only [Op.byte]; rw [c.congr h1 h2 T E]
  | .enter _ | .forget _ _ => rfl

end Congr

/-- Whether the script has no undefined behavior for a byte. -/
@[expose] def run (here has : List Bool) :
    List Op → List MiriFrameProtectors → List MiriTopoNode →
      List MiriTagEntry → Bool
  | [], _, _, _ => true
  | op :: ops, F, T, E =>
    match op.byte (bitAt here) (bitAt has) F T E with
    | none => false
    | some E' => run here has ops (op.frames F) (op.tree (bitAt here) T) E'

/-- Whether no access to a byte with the states `E` went through `tag`, or
through a tag that was made from it. -/
@[expose] def unused (tag : Nat) (E : List MiriTagEntry) : Bool :=
  match miriFindTagEntry? tag E with
  | some e => !e.loc.accessed
  | none => false

/-- A check that `tag` was used only for range `i`, which it was made for. -/
@[expose] def Op.onlyOwn (i tag : Nat) : Op :=
  .check ⟨fun here has _ E => !here i || has i || unused tag E,
    fun h1 h2 _ _ => by rw [h1 i, h2 i]⟩

/-- `run` with functions in place of the lists. -/
@[expose] def runAt (here has : Nat → Bool) :
    List Op → List MiriFrameProtectors → List MiriTopoNode →
      List MiriTagEntry → Bool
  | [], _, _, _ => true
  | op :: ops, F, T, E =>
    match op.byte here has F T E with
    | none => false
    | some E' => runAt here has ops (op.frames F) (op.tree here T) E'

theorem runAt_congr {here here' has has' : Nat → Bool}
    (h1 : ∀ i, here i = here' i) (h2 : ∀ i, has i = has' i) :
    ∀ (ops : List Op) (F : List MiriFrameProtectors) (T : List MiriTopoNode)
      (E : List MiriTagEntry), runAt here has ops F T E = runAt here' has' ops F T E
  | [], _, _, _ => rfl
  | op :: ops, F, T, E => by
    unfold runAt
    rw [byte_congr h1 h2 op, tree_congr h1 op]
    cases op.byte here' has' F T E with
    | none => rfl
    | some _ => exact runAt_congr h1 h2 ops _ _ _

/-- A check that the execution could also go on with `ops`. Its frames are
`F`. -/
@[expose] def also (F : List MiriFrameProtectors) (ops : List Op) : Op :=
  .check ⟨fun here has T E => runAt here has ops F T E,
    fun h1 h2 T E => runAt_congr h1 h2 ops F T E⟩

/-- The tree and the states of an allocation that no reborrow has reached. -/
@[expose] def rootTree : List MiriTopoNode := [⟨0, none, []⟩]

@[expose] def rootEntries : List MiriTagEntry :=
  [⟨0, miriNewAccessed .unique .none⟩]

/-! ## Executions -/

/-- A range of bytes of an allocation. -/
structure Span where
  aid : AllocId
  off : Nat
  size : Nat

/-- Range `i` of `spans`. No allocation has the id of a missing one. -/
@[expose] def spanAt : List Span → Nat → Span
  | [], _ => ⟨0, 0, 0⟩
  | s :: _, 0 => s
  | _ :: spans, i + 1 => spanAt spans i

/-- For each range, whether it is in allocation `aid`. -/
@[expose] def inAlloc (aid : AllocId) (spans : List Span) : List Bool :=
  spans.map fun s => Nat.beq s.aid aid

/-- For each range, whether it has byte `x` of allocation `aid`. -/
@[expose] def withByte (aid : AllocId) (x : Nat) (spans : List Span) :
    List Bool :=
  spans.map fun s => Nat.beq s.aid aid && inside s.off s.size x

/-- The tags of an allocation with the root tag `root`. The root has number 0.
Number `i + 1` is `tags i`, for every allocation. -/
@[expose] def tagsFrom (root : Nat) (tags : Nat → Nat) : Nat → Nat
  | 0 => root
  | i + 1 => tags i

/-- A frame of the execution. `root` gives the root tag of an allocation. -/
@[expose] def frame (spans : List Span) (root : AllocId → Nat)
    (tags : Nat → Nat) (f : MiriFrameProtectors) : MiriFrameProtectors :=
  ⟨f.frameId, f.protectedTags.map fun p => ((spanAt spans p.1).aid,
    tagsFrom (root (spanAt spans p.1).aid) tags p.2)⟩

/-- `K` holds of every byte of allocation `aid` with its tree and states. `r`
gives the names of its tags. The actual tree may have more tags, which the
script does not use any more. -/
@[expose] def Each (spans : List Span) (r : Nat → Nat) (st : MiriTbState)
    (aid : AllocId)
    (K : Nat → List MiriTopoNode → List MiriTagEntry → Bool) : Prop :=
  ∃ (len : Nat) (T : List MiriTopoNode) (f : Nat → List MiriTagEntry)
      (k : Nat → Bool) (A : List MiriTopoNode) (g : Nat → List MiriTagEntry),
    TreeIs st aid A g len ∧
    (∀ s, s ∈ spans → s.aid = aid → s.off + s.size ≤ len) ∧
    Sees r T k A ∧ (∀ x, SeesStates r k A (f x) (g x)) ∧
    ∀ x, K x T (f x) = true

/-- The frames of `st` are `F`, and `K` holds of every byte of the allocations
that have a range. An allocation without a root tag, which `root` gives as 0,
has no tree. -/
structure Sim (spans : List Span) (root : AllocId → Nat) (tags : Nat → Nat)
    (st : MiriTbState) (F : List MiriFrameProtectors)
    (K : List Bool → List Bool → List MiriTopoNode → List MiriTagEntry → Bool) :
    Prop where
  frames : st.frames = F.map (frame spans root tags)
  names : Injective tags
  exists_ : ∀ s, s ∈ spans → s.aid ≠ 0
  each : ∀ s, s ∈ spans →
    Each spans (tagsFrom (root s.aid) tags) st s.aid fun x =>
      K (inAlloc s.aid spans) (withByte s.aid x spans)
  unknown : ∀ aid, root aid = 0 →
    miriFindAllocTree? aid st.allocTrees = none

/-- The execution can continue with the script `ops`. -/
@[expose] def Runs (spans : List Span) (root : AllocId → Nat) (tags : Nat → Nat)
    (st : MiriTbState) (F : List MiriFrameProtectors) (ops : List Op) : Prop :=
  Sim spans root tags st F fun here has T E => run here has ops F T E

/-! ## Names -/

private theorem beq_zero {aid : AllocId} (h : aid ≠ 0) :
    Nat.beq 0 aid = false :=
  bool_eq_false_of_ne_true fun hb => h (nat_eq_of_beq hb).symm

private theorem bitAt_inAlloc {aid : AllocId} (h : aid ≠ 0) :
    ∀ (spans : List Span) (i : Nat),
      bitAt (inAlloc aid spans) i = Nat.beq (spanAt spans i).aid aid
  | [], _ => (beq_zero h).symm
  | _ :: _, 0 => rfl
  | _ :: spans, i + 1 => bitAt_inAlloc h spans i

private theorem bitAt_withByte (aid : AllocId) (x : Nat) :
    ∀ (spans : List Span) (i : Nat), bitAt (withByte aid x spans) i =
      (Nat.beq (spanAt spans i).aid aid &&
        inside (spanAt spans i).off (spanAt spans i).size x)
  | [], _ => by
    have h : inside 0 0 x = false := inside_false fun h =>
      absurd (Nat.lt_of_lt_of_le h.2 h.1) (Nat.lt_irrefl _)
    exact h.symm ▸ (bool_and_false_right _).symm
  | _ :: _, 0 => rfl
  | _ :: spans, i + 1 => bitAt_withByte aid x spans i

theorem spanAt_mem : ∀ (spans : List Span) (i : Nat),
    Nat.blt i spans.length = true → spanAt spans i ∈ spans
  | [], _, h => nomatch h
  | _ :: _, 0, _ => .head _
  | _ :: spans, i + 1, h => .tail _ (spanAt_mem spans i h)

theorem add_injective (next : Nat) : Injective fun i => next + i :=
  fun a b => by
    cases hab : Nat.beq a b with
    | true => rw [nat_eq_of_beq hab]; exact nat_beq_refl _
    | false =>
      refine bool_eq_false_of_ne_true fun h => ?_
      rw [Nat.add_left_cancel (nat_eq_of_beq h), nat_beq_refl] at hab
      cases hab

theorem tagsFrom_injective {root : Nat} {tags : Nat → Nat}
    (h : Injective tags) (hroot : ∀ i, Nat.beq root (tags i) = false) :
    Injective (tagsFrom root tags) := by
  intro a b
  cases a with
  | zero => cases b with
    | zero => exact nat_beq_refl root
    | succ b => exact hroot b
  | succ a => cases b with
    | zero =>
      refine bool_eq_false_of_ne_true fun hb => ?_
      have hb : tags a = root := nat_eq_of_beq hb
      have := hroot a
      rw [hb, nat_beq_refl] at this
      cases this
    | succ b => exact h a b

/-- A root is older than the tags that are created in order from `next`. -/
theorem older {root next : Nat} (h : root < next) (i : Nat) :
    Nat.beq root (next + i) = false :=
  bool_eq_false_of_ne_true fun hb => by
    rw [nat_eq_of_beq hb] at h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (Nat.lt_irrefl _)

section Names

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}

private theorem guarded_map {aid : AllocId} (h : aid ≠ 0)
    (F : List MiriFrameProtectors) :
    miriProtectedTagsOnAlloc aid (F.map (frame spans root tags)) =
      (guarded (bitAt (inAlloc aid spans)) F).map (tagsFrom (root aid) tags) :=
  foldl_map (s := List.map (tagsFrom (root aid) tags)) (fun acc f =>
    foldl_map (s := List.map (tagsFrom (root aid) tags)) (fun acc p => by
      dsimp only
      rw [bitAt_inAlloc h]
      cases hb : Nat.beq (spanAt spans p.1).aid aid with
      | false => rfl
      | true =>
        rw [nat_eq_of_beq hb]
        exact (map_append _ acc [p.2]).symm) f.protectedTags acc) F []

private theorem find_map (fid : Nat) (F : List MiriFrameProtectors) :
    miriFindFrame? fid (F.map (frame spans root tags)) =
      (miriFindFrame? fid F).map (frame spans root tags) :=
  foldl_map (s := Option.map (frame spans root tags)) (fun acc f => by
    have hf : (frame spans root tags f).frameId = f.frameId := rfl
    rw [hf]
    cases Nat.beq f.frameId fid <;> rfl) F none

private theorem register_map (i new : Nat) (prot : Option Nat)
    (trees : List MiriAllocTree) (F : List MiriFrameProtectors) :
    (miriRegisterProtectorOpt ⟨F.map (frame spans root tags), trees⟩ prot
        (spanAt spans i).aid
        (tagsFrom (root (spanAt spans i).aid) tags new)).frames =
      (miriRegisterProtectorOpt ⟨F, []⟩ prot i new).frames.map
        (frame spans root tags) := by
  cases prot with
  | none => rfl
  | some fid =>
    dsimp only [miriRegisterProtectorOpt]
    induction F with
    | nil => rfl
    | cons f F ih =>
      dsimp only [List.map]
      rw [ih]
      refine congrArg (· :: _) ?_
      have hf : (frame spans root tags f).frameId = f.frameId := rfl
      rw [hf]
      cases Nat.beq f.frameId fid with
      | false => rfl
      | true =>
        exact congrArg (MiriFrameProtectors.mk f.frameId)
          (map_append _ f.protectedTags [(i, new)]).symm

private theorem end_map (fid : Nat) (trees : List MiriAllocTree)
    (F : List MiriFrameProtectors) :
    (miriEndCall ⟨F.map (frame spans root tags), trees⟩ fid).frames =
      (miriEndCall ⟨F, []⟩ fid).frames.map (frame spans root tags) :=
  foldl_map (s := List.map (frame spans root tags)) (fun acc f => by
    have hf : (frame spans root tags f).frameId = f.frameId := rfl
    rw [hf]
    cases Nat.beq f.frameId fid with
    | true => rfl
    | false => exact (map_append _ acc [f]).symm) F []

end Names

/-! ## One allocation -/

private theorem entriesOf_some {res : MiriTbResult MiriSegment}
    {E : List MiriTagEntry} (h : entriesOf res = some E) :
    ∃ seg, res = .ok seg ∧ seg.entries = E := by
  cases res with
  | ok seg => cases h; exact ⟨seg, rfl, rfl⟩
  | err _ _ => cases h

private theorem entriesD_eq {o : Option (List MiriTagEntry)}
    {E : List MiriTagEntry} (h : o = some E) : o.getD [] = E := by
  rw [h]
  rfl

/-- The states after an operation that does the same to a byte in any
segment. -/
private theorem entriesOf_eq {act : MiriSegment → MiriTbResult MiriSegment}
    {G G' : List MiriTagEntry} (h : ∀ o n, act ⟨o, n, G⟩ = .ok ⟨o, n, G'⟩) :
    (entriesOf (act ⟨0, 0, G⟩)).getD [] = G' :=
  entriesD_eq (by rw [h 0 0]; rfl)

section Steps

variable {spans : List Span} {r : Nat → Nat} {st : MiriTbState}
  {aid : AllocId} {K K' : Nat → List MiriTopoNode → List MiriTagEntry → Bool}

private theorem Each.imp (h : Each spans r st aid K)
    (hK : ∀ x T E, K x T E = true → K' x T E = true) :
    Each spans r st aid K' :=
  let ⟨len, T, f, k, A, g, ht, hb, hs, hv, hk⟩ := h
  ⟨len, T, f, k, A, g, ht, hb, hs, hv, fun x => hK _ _ _ (hk x)⟩

private theorem Each.same {st' : MiriTbState} (h : Each spans r st aid K)
    (ht : miriFindAllocTree? aid st'.allocTrees =
      miriFindAllocTree? aid st.allocTrees) :
    Each spans r st' aid K :=
  let ⟨len, T, f, k, A, g, h1, rest⟩ := h
  ⟨len, T, f, k, A, g, by
    unfold TreeIs at h1; unfold TreeIs; rw [ht]; exact h1, rest⟩

/-- What holds of an allocation that no reborrow has reached. -/
private theorem Each.root {len rt : Nat} (hr : Injective r) (h0 : r 0 = rt)
    (ht : TreeIs st aid [⟨rt, none, []⟩]
      (fun _ => [⟨rt, miriNewAccessed .unique .none⟩]) len)
    (hb : ∀ s, s ∈ spans → s.aid = aid → s.off + s.size ≤ len)
    (hk : ∀ x, K x rootTree rootEntries = true) :
    Each spans r st aid K := by
  subst h0
  exact ⟨len, rootTree, fun _ => rootEntries, fun _ => true, _, _, ht, hb,
    { names := hr, nodes := rfl, kept := fun _ => rfl
      junk := {
        parent := fun _ _ _ _ _ => rfl
        children := fun _ _ h => nomatch h
        root := fun _ _ h => nomatch h } },
    fun _ => ⟨rfl, fun _ _ _ _ h => nomatch h⟩, hk⟩

/-- An access of a range that `K` permits. -/
private theorem Each.access {s : Span} {off size tag : Nat}
    {kind : MiriAccessKind} {P : List Nat}
    (h : Each spans r st s.aid K) (hs : s ∈ spans)
    (hin : off + size ≤ s.off + s.size)
    (hP : miriProtectedTagsOnAlloc s.aid st.frames = P.map r)
    (hK : ∀ x T E, K x T E = true → usable T tag = true ∧
      ∃ E', accessByte T P tag kind (inside off size x) E = some E' ∧
        K' x T E' = true) :
    ∃ st', miriPerformRangedAccess st s.aid (r tag) off size kind
        .visitChildrenOfAccessed = .ok st' ∧
      st'.frames = st.frames ∧ Each spans r st' s.aid K' ∧
      SameElse s.aid st st' := by
  let ⟨len, T, f, k, A, g, htree, hb, hsee, hv, hk⟩ := h
  have hu := (hK _ _ _ (hk 0)).1
  have hbyte : ∀ x E', accessByte T P tag kind true (f x) = some E' →
      ∃ G', (∀ o n, miriPerformSegmentAccess A (P.map r) (r tag) kind
        .visitChildrenOfAccessed ⟨o, n, g x⟩ = .ok ⟨o, n, G'⟩) ∧
        SeesStates r k A E' G' := fun x E' hE => by
    let ⟨seg, hseg, he⟩ := entriesOf_some
      (res := miriPerformSegmentAccess T P tag kind .visitChildrenOfAccessed
        ⟨0, 0, f x⟩) hE
    rw [← he]
    exact hsee.access hu (hv x) hseg
  let ⟨st', hst, hf, htree', ho⟩ := htree.access (tag := r tag) (kind := kind)
    (mode := .visitChildrenOfAccessed)
    (g := fun x => (entriesOf (miriPerformSegmentAccess A (P.map r) (r tag)
      kind .visitChildrenOfAccessed ⟨0, 0, g x⟩)).getD []) hP
    ((hsee.has tag).trans (bool_and_left (bool_and_left hu)))
    (Nat.le_trans hin (hb s hs rfl))
    (fun x h1 h2 o n => by
      let ⟨_, E', hE, _⟩ := hK _ _ _ (hk x)
      rw [inside_iff.mpr ⟨h1, h2⟩] at hE
      let ⟨G', h3, _⟩ := hbyte x E' hE
      rw [h3 o n, entriesOf_eq h3])
  refine ⟨st', hst, hf, ⟨len, T, fun x => (accessByte T P tag kind
    (inside off size x) (f x)).getD [], k, A, _, htree', hb, hsee,
      fun x => ?_, fun x => ?_⟩, ho⟩
  · let ⟨_, E', hE, _⟩ := hK _ _ _ (hk x)
    dsimp only
    rw [entriesD_eq hE]
    unfold update
    cases hi : inside off size x with
    | true =>
      rw [hi] at hE
      let ⟨G', h3, h4⟩ := hbyte x E' hE
      rw [ite_true_of rfl]
      dsimp only
      rw [entriesOf_eq h3]
      exact h4
    | false =>
      rw [hi] at hE
      cases hE
      exact hv x
  · let ⟨_, E', hE, hK'⟩ := hK _ _ _ (hk x)
    dsimp only
    rw [entriesD_eq hE]
    exact hK'

/-- A release of a protected tag that `K` permits. -/
private theorem Each.release {tag : Nat} {P : List Nat}
    (h : Each spans r st aid K)
    (hP : miriProtectedTagsOnAlloc aid st.frames = P.map r)
    (hK : ∀ x T E, K x T E = true → usable T tag = true ∧
      ∃ E', entriesOf (releaseSegment T P tag ⟨0, 0, E⟩) = some E' ∧
        K' x T E' = true) :
    ∃ st', miriReleaseOneProtector st aid (r tag) = .ok st' ∧
      st'.frames = st.frames ∧ Each spans r st' aid K' ∧
      SameElse aid st st' := by
  let ⟨len, T, f, k, A, g, htree, hb, hsee, hv, hk⟩ := h
  have hu := (hK _ _ _ (hk 0)).1
  have hbyte : ∀ x E', entriesOf (releaseSegment T P tag ⟨0, 0, f x⟩) =
      some E' → ∃ G', (∀ o n, releaseSegment A (P.map r) (r tag)
        ⟨o, n, g x⟩ = .ok ⟨o, n, G'⟩) ∧ SeesStates r k A E' G' :=
    fun x E' hE => by
      let ⟨seg, hseg, he⟩ := entriesOf_some hE
      rw [← he]
      exact hsee.release hu (hv x) hseg
  let ⟨st', hst, hf, htree', ho⟩ := htree.release (tag := r tag)
    (g := fun x => (entriesOf (releaseSegment A (P.map r) (r tag)
      ⟨0, 0, g x⟩)).getD []) hP
    ((hsee.has tag).trans (bool_and_left (bool_and_left hu)))
    (fun x _ o n => by
      let ⟨_, E', hE, _⟩ := hK _ _ _ (hk x)
      let ⟨G', h3, _⟩ := hbyte x E' hE
      rw [h3 o n, entriesOf_eq h3])
  refine ⟨st', hst, hf, ⟨len, T, fun x => (entriesOf (releaseSegment T P tag
    ⟨0, 0, f x⟩)).getD [], k, A, _, htree', hb, hsee, fun x => ?_, fun x => ?_⟩,
      ho⟩
  · let ⟨_, E', hE, _⟩ := hK _ _ _ (hk x)
    let ⟨G', h3, h4⟩ := hbyte x E' hE
    dsimp only
    rw [entriesD_eq hE, entriesOf_eq h3]
    exact h4
  · let ⟨_, E', hE, hK'⟩ := hK _ _ _ (hk x)
    dsimp only
    rw [entriesD_eq hE]
    exact hK'

/-- The numbers above `m` can be used again. -/
private theorem Each.forget {m d : Nat} {r' : Nat → Nat}
    (hr' : ∀ i, r' i = skip (m + 1) d r i) (h : Each spans r st aid K)
    (hK : ∀ x T E, K x T E = true → forgettable m d T E = true ∧
      K' x (Prune.nodes (without (above m T)) T)
        (Prune.entries (without (above m T)) E) = true) :
    Each spans r' st aid K' :=
  let ⟨len, T, f, _, A, g, ht, hb, hs, hv, hk⟩ := h
  ⟨len, _, fun x => Prune.entries (without (above m T)) (f x), _, A, g, ht, hb,
    hs.forget (hK _ _ _ (hk 0)).1 hr',
    fun x => (hv x).forget hs (hK _ _ _ (hk x)).1 hr',
    fun x => (hK _ _ _ (hk x)).2⟩

/-- What the retag policy gives for a new tag does not depend on the tag. A
write access needs a mutable reference, and the state outside of the range
bounds the record of foreign accesses. -/
private theorem newStates_ok {kind : MiriRefKind} {entry implicit : Bool}
    {inLoc outLoc : MiriLocState} {access : MiriAccessKind}
    (h : newStates kind entry implicit = some (inLoc, outLoc, access))
    (tag : Nat) :
    miriInitialInsideLoc tag (miriSelectRetagPerm kind true true entry
        (entry && implicit)) entry = .ok inLoc ∧
      miriInitialOutsideLoc tag (miriSelectRetagPerm kind false true entry
        (entry && implicit)) entry = .ok outLoc ∧
      miriAssociatedAccess (miriSelectRetagPerm kind true true entry
        (entry && implicit)) = some access ∧
      miriSifaEnsureNoStrongerThan outLoc.sifa inLoc.sifa = outLoc.sifa ∧
      (miriKindIsRead access = false → kind = .mutable) := by
  cases kind <;> cases entry <;> cases implicit <;> cases h <;>
    exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h <;> rfl⟩

private theorem newStates_some (kind : MiriRefKind) (entry implicit : Bool) :
    ∃ inLoc outLoc access,
      newStates kind entry implicit = some (inLoc, outLoc, access) := by
  cases kind <;> cases entry <;> cases implicit <;> exact ⟨_, _, _, rfl⟩

/-- The mode of a reborrow, at function entry or elsewhere. -/
@[expose] def modeOf (prot : Option Nat) : MiriRetagMode :=
  if miriIsProtectedOpt prot then .fnEntry else .default_

private theorem mode_ok (kind : MiriRefKind) (prot : Option Nat) :
    miriShouldRetag kind false (modeOf prot) { isFreeze := true } = true ∧
      miriModeMatchesProt (modeOf prot) (miriIsProtectedOpt prot) = true := by
  cases kind <;> cases prot <;> exact ⟨rfl, rfl⟩

/-- A reborrow of a range that `K` permits. -/
private theorem Each.reborrow {s : Span} {parent new : Nat}
    {kind : MiriRefKind} {prot : Option Nat} {implicit : Bool} {P : List Nat}
    {mem : MemoryState} {a : Allocation}
    {inLoc outLoc : MiriLocState} {access : MiriAccessKind}
    (h : Each spans r st s.aid K) (hs : s ∈ spans)
    (hmem : miriFindAllocation s.aid mem.allocations = some a)
    (hlive : a.live = true)
    (hmut : kind = .mutable → 0 < s.size → a.mutability = .mut)
    (hfid : miriCheckFrameOpt prot st.frames = .ok ())
    (hstates : newStates kind (miriIsProtectedOpt prot) implicit =
      some (inLoc, outLoc, access))
    (hP : miriProtectedTagsOnAlloc s.aid (miriRegisterProtectorOpt st prot
      s.aid (r new)).frames = P.map r)
    (hK : ∀ x T E, K x T E = true → usable T parent = true ∧
      (miriFindTopoNode? new T).isNone = true ∧
      ∃ E', accessByte T P parent access (inside s.off s.size x) E = some E' ∧
        K' x (miriInsertChildTopo T parent new) (reborrowed T parent new
          outLoc.sifa (if inside s.off s.size x then inLoc else outLoc) E') =
            true) :
    ∃ st', miriReborrowTagRanged mem st prot s.aid (r new) (r parent) kind
        false (modeOf prot) implicit { isFreeze := true } s.off s.size =
          .ok (st', r new) ∧
      st'.frames = (miriRegisterProtectorOpt st prot s.aid (r new)).frames ∧
      Each spans r st' s.aid K' ∧ SameElse s.aid st st' := by
  let ⟨len, T, f, k, A, g, htree, hb, hsee, hv, hk⟩ := h
  have hu := (hK _ _ _ (hk 0)).1
  have hparent : (miriFindTopoNode? (r parent) A).isSome = true :=
    (hsee.has parent).trans (bool_and_left (bool_and_left hu))
  have hnew : miriFindTopoNode? (r new) A = none := by
    have h1 : (miriFindTopoNode? (r new) A).isSome =
      (miriFindTopoNode? new T).isSome := hsee.has new
    have h2 := (hK _ _ _ (hk 0)).2.1
    cases hf : miriFindTopoNode? (r new) A with
    | none => rfl
    | some _ =>
      rw [hf] at h1
      cases ho : miriFindTopoNode? new T with
      | none => rw [ho] at h1; cases h1
      | some _ => rw [ho] at h2; cases h2
  have hbyte : ∀ x E', accessByte T P parent access true (f x) = some E' →
      ∃ G', (∀ o n, miriPerformSegmentAccess A (P.map r) (r parent) access
        .visitChildrenOfAccessed ⟨o, n, g x⟩ = .ok ⟨o, n, G'⟩) ∧
        SeesStates r k A E' G' := fun x E' hE => by
    let ⟨seg, hseg, he⟩ := entriesOf_some
      (res := miriPerformSegmentAccess T P parent access
        .visitChildrenOfAccessed ⟨0, 0, f x⟩) hE
    rw [← he]
    exact hsee.access hu (hv x) hseg
  let ⟨hin, hout, hacc, hsifa, hwrite⟩ := newStates_ok hstates (r new)
  let ⟨hshould, hmode⟩ := mode_ok kind prot
  have finish : ∀ {st' : MiriTbState} {g' : Nat → List MiriTagEntry},
      TreeIs st' s.aid (miriInsertChildTopo A (r parent) (r new)) g' len →
      (∀ x E', accessByte T P parent access (inside s.off s.size x) (f x) =
          some E' → ∃ G', SeesStates r k A E' G' ∧
        g' x = reborrowed A (r parent) (r new) outLoc.sifa
          (if inside s.off s.size x then inLoc else outLoc) G') →
      Each spans r st' s.aid K' := fun htree' hg =>
    ⟨len, miriInsertChildTopo T parent new, fun x =>
      reborrowed T parent new outLoc.sifa
        (if inside s.off s.size x then inLoc else outLoc)
        ((accessByte T P parent access (inside s.off s.size x) (f x)).getD []),
      k, _, _, htree', hb, hsee.insert parent new,
      fun x => by
        let ⟨_, _, E', hE, _⟩ := hK _ _ _ (hk x)
        dsimp only
        rw [entriesD_eq hE]
        let ⟨G', h1, h2⟩ := hg x E' hE
        rw [h2]
        exact h1.reborrow hsee hu new _ _,
      fun x => by
        let ⟨_, _, E', hE, hK'⟩ := hK _ _ _ (hk x)
        dsimp only
        rw [entriesD_eq hE]
        exact hK'⟩
  cases Nat.eq_zero_or_pos s.size with
  | inl h0 =>
    let ⟨st', hst, hf, htree', ho⟩ := htree.reborrow_empty (off := s.off)
      (impl := implicit) hmem hlive hfid hshould hmode hout hnew hparent
    rw [h0]
    refine ⟨st', hst, hf, finish htree' fun x E' hE => ?_, ho⟩
    have hi : inside s.off s.size x = false := inside_false fun h => by
      rw [h0] at h
      exact absurd (Nat.lt_of_lt_of_le h.2 h.1) (Nat.lt_irrefl _)
    rw [hi] at hE
    rw [hi]
    cases hE
    exact ⟨g x, hv x, rfl⟩
  | inr hpos =>
    let ⟨st', hst, hf, htree', ho⟩ := htree.reborrow
      (g := fun x => (entriesOf (miriPerformSegmentAccess A (P.map r)
        (r parent) access .visitChildrenOfAccessed ⟨0, 0, g x⟩)).getD [])
      hmem hlive (fun h => hmut (hwrite h) hpos) hfid hP hshould hmode hin hout
      hacc hnew hparent hpos (hb s hs rfl) (fun x h1 h2 o n => by
        let ⟨_, _, E', hE, _⟩ := hK _ _ _ (hk x)
        rw [inside_iff.mpr ⟨h1, h2⟩] at hE
        let ⟨G', h3, _⟩ := hbyte x E' hE
        rw [h3 o n, entriesOf_eq h3])
    rw [hsifa] at htree'
    refine ⟨st', hst, hf, finish htree' fun x E' hE => ?_, ho⟩
    unfold update
    cases hi : inside s.off s.size x with
    | true =>
      rw [hi] at hE
      let ⟨G', h3, h4⟩ := hbyte x E' hE
      refine ⟨G', h4, ?_⟩
      rw [ite_true_of rfl, ite_true_of rfl]
      dsimp only
      rw [entriesOf_eq h3]
    | false =>
      rw [hi] at hE
      cases hE
      exact ⟨g x, hv x, rfl⟩

end Steps

/-! ## The whole execution -/

section Machine

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {st : MiriTbState} {F : List MiriFrameProtectors} {ops : List Op}

/-- An operation that changes one allocation, where `K` permits it. -/
private theorem Sim.one {st' : MiriTbState} {F' : List MiriFrameProtectors}
    {K K' : List Bool → List Bool → List MiriTopoNode → List MiriTagEntry →
      Bool} (h : Sim spans root tags st F K) {t : Span} (ht : t ∈ spans)
    (hframes : st'.frames = F'.map (frame spans root tags))
    (heach : Each spans (tagsFrom (root t.aid) tags) st' t.aid fun x =>
      K' (inAlloc t.aid spans) (withByte t.aid x spans))
    (hsame : SameElse t.aid st st')
    (hK : ∀ here has T E, (∀ i, (spanAt spans i).aid = t.aid →
        bitAt here i = false) →
      K here has T E = true → K' here has T E = true) :
    Sim spans root tags st' F' K' where
  frames := hframes
  names := h.names
  exists_ := h.exists_
  unknown aid h0 := by
    refine (hsame aid fun he => ?_).trans (h.unknown aid h0)
    let ⟨_, _, _, _, _, _, ⟨_, hf, _⟩, _⟩ := h.each t ht
    rw [← he, h.unknown aid h0] at hf
    cases hf
  each s hs := by
    cases hb : Nat.beq t.aid s.aid with
    | true =>
      rw [← nat_eq_of_beq hb]
      exact heach
    | false =>
      have hne : s.aid ≠ t.aid := fun he => by
        rw [he, nat_beq_refl] at hb
        cases hb
      refine ((h.each s hs).same (hsame _ hne)).imp fun _ T E =>
        hK _ _ T E fun i hi => ?_
      rw [bitAt_inAlloc (h.exists_ s hs), hi, hb]

private theorem run_cons {op : Op} {here has : List Bool}
    {T : List MiriTopoNode} {E : List MiriTagEntry}
    (h : run here has (op :: ops) F T E = true) :
    ∃ E', op.byte (bitAt here) (bitAt has) F T E = some E' ∧
      run here has ops (op.frames F) (op.tree (bitAt here) T) E' = true := by
  unfold run at h
  cases hb : op.byte (bitAt here) (bitAt has) F T E with
  | none => rw [hb] at h; cases h
  | some E' => rw [hb] at h; exact ⟨E', rfl, h⟩

private theorem runAt_lists {here has : List Bool} : ∀ (ops : List Op)
    {F : List MiriFrameProtectors} {T : List MiriTopoNode}
    {E : List MiriTagEntry},
    runAt (bitAt here) (bitAt has) ops F T E = run here has ops F T E
  | [], _, _, _ => rfl
  | op :: ops, F, T, E => by
    unfold runAt run
    cases op.byte (bitAt here) (bitAt has) F T E with
    | none => rfl
    | some _ => exact runAt_lists ops

private theorem guarded_none {here : Nat → Bool} :
    ∀ {F : List MiriFrameProtectors},
      (∀ f, f ∈ F → ∀ p, p ∈ f.protectedTags → here p.1 = false) →
        guarded here F = []
  | [], _ => rfl
  | f :: F, h => by
    have hf : ∀ (ps : List (Nat × Nat)) (acc : List Nat),
        (∀ p, p ∈ ps → here p.1 = false) →
          ps.foldl (fun acc p => if here p.1 then acc ++ [p.2] else acc) acc =
            acc := fun ps => by
      induction ps with
      | nil => exact fun _ _ => rfl
      | cons p ps ih =>
        intro acc hp
        dsimp only [List.foldl]
        rw [hp p (.head _)]
        exact ih acc fun q hq => hp q (.tail _ hq)
    unfold guarded
    dsimp only [List.foldl]
    rw [hf _ _ (h f (.head _))]
    exact guarded_none fun g hg => h g (.tail _ hg)

/-- No tag of the allocation `aid` is protected if no frame protects a tag of a
place in it. -/
theorem Runs.unprotected {aid : AllocId} (h : Runs spans root tags st F ops)
    (haid : aid ≠ 0) (hF : ∀ f, f ∈ F → ∀ p, p ∈ f.protectedTags →
      (spanAt spans p.1).aid ≠ aid) :
    miriProtectedTagsOnAlloc aid st.frames = [] := by
  rw [h.frames, guarded_map haid, guarded_none fun f hf p hp => by
    rw [bitAt_inAlloc haid]
    exact bool_eq_false_of_ne_true fun hb => hF f hf p hp (nat_eq_of_beq hb)]
  rfl

/-- Each place of a script has a borrow tree. -/
theorem Runs.has_tree {i : Nat} (h : Runs spans root tags st F ops)
    (hi : Nat.blt i spans.length = true) :
    ∃ t, miriFindAllocTree? (spanAt spans i).aid st.allocTrees = some t :=
  let ⟨_, _, _, _, _, _, ⟨_, hf, _⟩, _⟩ := h.each _ (spanAt_mem spans i hi)
  ⟨_, hf⟩

/-- The execution can go on with either of two scripts. -/
theorem Runs.also {alt : List Op}
    (h : Runs spans root tags st F (also F alt :: ops)) :
    Runs spans root tags st F alt ∧ Runs spans root tags st F ops := by
  have both : ∀ {here has : List Bool} {T : List MiriTopoNode}
      {E : List MiriTagEntry},
      run here has (Script.also F alt :: ops) F T E = true →
        run here has alt F T E = true ∧ run here has ops F T E = true := by
    intro here has T E hrun
    let ⟨E', hE, hR⟩ := run_cons hrun
    have hE : (if runAt (bitAt here) (bitAt has) alt F T E then some E
      else none) = some E' := hE
    rw [runAt_lists] at hE
    cases ha : run here has alt F T E with
    | false => rw [ha] at hE; cases hE
    | true => rw [ha] at hE; cases hE; exact ⟨rfl, hR⟩
  exact ⟨{ h with each := fun s hs => (h.each s hs).imp fun _ _ _ hrun =>
      (both hrun).1 },
    { h with each := fun s hs => (h.each s hs).imp fun _ _ _ hrun =>
      (both hrun).2 }⟩

private theorem here_self {i : Nat} (h : (spanAt spans i).aid ≠ 0) :
    bitAt (inAlloc (spanAt spans i).aid spans) i = true := by
  rw [bitAt_inAlloc h]
  exact nat_beq_refl _

private theorem has_self (i x : Nat) :
    bitAt (withByte (spanAt spans i).aid x spans) i =
      inside (spanAt spans i).off (spanAt spans i).size x := by
  rw [bitAt_withByte, nat_beq_refl]
  rfl

private theorem check_ok {c : Check} {here has : List Bool}
    {T : List MiriTopoNode} {E : List MiriTagEntry}
    (h : run here has (.check c :: ops) F T E = true) :
    c.ok (bitAt here) (bitAt has) T E = true ∧
      run here has ops F T E = true := by
  let ⟨E', hE, hR⟩ := run_cons h
  dsimp only [Op.byte] at hE
  cases hc : c.ok (bitAt here) (bitAt has) T E with
  | true => rw [hc] at hE; cases hE; exact ⟨rfl, hR⟩
  | false => rw [hc] at hE; cases hE

private theorem all_tiles {f : Nat → List MiriTagEntry} {ok : MiriSegment → Bool}
    (h : ∀ s, 0 < s.size → (∀ x, s.offset ≤ x → x < s.offset + s.size →
      s.entries = f x) → ok s = true) :
    ∀ {segs : List MiriSegment} {a b : Nat}, Tiles f a segs b →
      segs.all ok = true
  | [], _, _, _ => rfl
  | s :: segs, a, b, ht => by
    let ⟨ha, hpos, hbytes, hrest⟩ := ht
    subst ha
    change (ok s && segs.all ok) = true
    rw [h s hpos hbytes, all_tiles h hrest]
    rfl

/-- The execution used the tag of a check only for the range that it was made
for. It can go on with the rest of the script. -/
theorem Runs.onlyOwn {i tag : Nat}
    (h : Runs spans root tags st F (.onlyOwn i tag :: ops))
    (hi : Nat.blt i spans.length = true) {s : StateTb} (hst : s.tbState = st) :
    tbOnlyUsed s (spanAt spans i).aid (spanAt spans i).off
        (spanAt spans i).size
        (tagsFrom (root (spanAt spans i).aid) tags tag) = true ∧
      Runs spans root tags st F ops := by
  subst hst
  refine ⟨?_, {
    frames := h.frames, names := h.names, exists_ := h.exists_
    unknown := h.unknown
    each := fun s hs => (h.each s hs).imp fun _ _ _ h => (check_ok h).2 }⟩
  have hs := spanAt_mem spans i hi
  let ⟨len, T, f, k, A, g, ⟨segs, hfind, htiles⟩, _, hsees, hstates, hrun⟩ :=
    h.each _ hs
  -- What the script says about a byte is what the tree says.
  have hentry : ∀ x, miriFindTagEntry?
      (tagsFrom (root (spanAt spans i).aid) tags tag) (g x) =
        (miriFindTagEntry? tag (f x)).map
          (Rename.entry (tagsFrom (root (spanAt spans i).aid) tags)) :=
    fun x => by
      rw [← Prune.findEntry (hsees.kept tag), (hstates x).entries,
        Rename.findEntry hsees.names]
  have hcheck : ∀ x, inside (spanAt spans i).off (spanAt spans i).size x = true ∨
      unused tag (f x) = true := fun x => by
    have hE : (!bitAt (inAlloc (spanAt spans i).aid spans) i ||
        bitAt (withByte (spanAt spans i).aid x spans) i ||
          unused tag (f x)) = true := (check_ok (hrun x)).1
    rw [here_self (h.exists_ _ hs), has_self] at hE
    exact (bool_or_eq_true_iff _ _).mp hE
  unfold tbOnlyUsed
  rw [hfind]
  refine all_tiles (fun s hpos hbytes => ?_) htiles
  cases hu : unused tag (f s.offset) with
  | true =>
    have he := hentry s.offset
    rw [← hbytes s.offset (Nat.le_refl _) (Nat.lt_add_of_pos_right hpos)] at he
    unfold unused at hu
    cases hf : miriFindTagEntry? tag (f s.offset) with
    | none => rw [hf] at hu; cases hu
    | some e =>
      rw [hf] at hu he
      rw [he]
      exact (bool_or_eq_true_iff _ _).mpr (.inr hu)
  | false =>
    -- All bytes of the segment have the same states, so all are in the range.
    have hin : ∀ x, s.offset ≤ x → x < s.offset + s.size →
        inside (spanAt spans i).off (spanAt spans i).size x = true :=
      fun x h1 h2 => (hcheck x).resolve_right fun hx => by
        have he : g x = g s.offset := (hbytes x h1 h2).symm.trans
          (hbytes s.offset (Nat.le_refl _) (Nat.lt_add_of_pos_right hpos))
        have he : (miriFindTagEntry? tag (f x)).map (Rename.entry _) =
            (miriFindTagEntry? tag (f s.offset)).map (Rename.entry _) :=
          (hentry x).symm.trans ((congrArg _ he).trans (hentry s.offset))
        unfold unused at hu hx
        cases h1 : miriFindTagEntry? tag (f x) with
        | none => rw [h1] at hx; cases hx
        | some a =>
          cases h2 : miriFindTagEntry? tag (f s.offset) with
          | none => rw [h1, h2] at he; cases he
          | some b =>
            rw [h1] at hx he
            rw [h2] at hu he
            injection he with he
            have hab : (Rename.entry _ a).loc = (Rename.entry _ b).loc :=
              congrArg MiriTagEntry.loc he
            have hab : a.loc = b.loc := hab
            have hx : (!a.loc.accessed) = true := hx
            have hu : (!b.loc.accessed) = false := hu
            rw [← hab, hx] at hu
            cases hu
    let ⟨h1, _⟩ := inside_iff.mp (hin s.offset (Nat.le_refl _)
      (Nat.lt_add_of_pos_right hpos))
    have hlast : s.offset + (s.size - 1) < s.offset + s.size :=
      Nat.add_lt_add_left (Nat.sub_lt hpos Nat.zero_lt_one) _
    let ⟨_, h2⟩ := inside_iff.mp (hin _ (Nat.le_add_right _ _) hlast)
    have h2 : s.offset + s.size ≤ (spanAt spans i).off +
        (spanAt spans i).size := by
      have h3 : s.offset + (s.size - 1) + 1 = s.offset + s.size := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hpos]
      rw [← h3]
      exact h2
    rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]
    rfl

/-- The next access of the script succeeds. -/
theorem Runs.access {i tag : Nat} {kind : MiriAccessKind}
    (h : Runs spans root tags st F (.access i tag kind :: ops))
    (hi : Nat.blt i spans.length = true) :
    ∃ st', miriPerformRangedAccess st (spanAt spans i).aid
        (tagsFrom (root (spanAt spans i).aid) tags tag) (spanAt spans i).off
        (spanAt spans i).size kind .visitChildrenOfAccessed = .ok st' ∧
      Runs spans root tags st' F ops := by
  have hs := spanAt_mem spans i hi
  have hne := h.exists_ _ hs
  let ⟨st', hst, hf, heach, hsame⟩ := (h.each _ hs).access (tag := tag)
    (kind := kind) (P := guarded (bitAt (inAlloc (spanAt spans i).aid spans)) F)
    (K' := fun x T E => run (inAlloc (spanAt spans i).aid spans)
      (withByte (spanAt spans i).aid x spans) ops F T E)
    hs (Nat.le_refl _) (by rw [h.frames, guarded_map hne])
    (fun x T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      rw [here_self hne, has_self] at hE
      cases ht : usable T tag with
      | false => rw [ht] at hE; cases hE
      | true => rw [ht] at hE; exact ⟨rfl, E', hE, hR⟩)
  refine ⟨st', hst, Sim.one h hs (hf.trans h.frames) heach hsame
    fun here has T E hother hrun => ?_⟩
  let ⟨E', hE, hR⟩ := run_cons hrun
  dsimp only [Op.byte] at hE
  rw [hother i rfl] at hE
  cases hE
  exact hR

/-- The next reborrow of the script succeeds. -/
theorem Runs.reborrow {i parent new : Nat} {kind : MiriRefKind}
    {prot : Option Nat} {implicit : Bool} {mem : MemoryState} {a : Allocation}
    (h : Runs spans root tags st F
      (.reborrow i parent new kind prot implicit :: ops))
    (hi : Nat.blt i spans.length = true)
    (hfid : miriCheckFrameOpt prot F = .ok ())
    (hmem : miriFindAllocation (spanAt spans i).aid mem.allocations = some a)
    (hlive : a.live = true)
    (hmut : kind = .mutable → 0 < (spanAt spans i).size →
      a.mutability = .mut) :
    ∃ st', miriReborrowTagRanged mem st prot (spanAt spans i).aid
        (tagsFrom (root (spanAt spans i).aid) tags new)
        (tagsFrom (root (spanAt spans i).aid) tags parent) kind false
        (modeOf prot) implicit { isFreeze := true } (spanAt spans i).off
        (spanAt spans i).size =
          .ok (st', tagsFrom (root (spanAt spans i).aid) tags new) ∧
      Runs spans root tags st'
        (Op.frames F (.reborrow i parent new kind prot implicit)) ops := by
  have hs := spanAt_mem spans i hi
  have hne := h.exists_ _ hs
  let ⟨inLoc, outLoc, access, hstates⟩ :=
    newStates_some kind (miriIsProtectedOpt prot) implicit
  have hreg : (miriRegisterProtectorOpt st prot (spanAt spans i).aid
      (tagsFrom (root (spanAt spans i).aid) tags new)).frames =
        (Op.frames F (.reborrow i parent new kind prot implicit)).map
          (frame spans root tags) := by
    have hst : st = ⟨F.map (frame spans root tags), st.allocTrees⟩ := by
      rw [← h.frames]
    rw [hst]
    exact register_map _ _ _ _ _
  let ⟨st', hst, hf, heach, hsame⟩ := (h.each _ hs).reborrow
    (parent := parent) (new := new) (kind := kind) (prot := prot)
    (implicit := implicit)
    (P := guarded (bitAt (inAlloc (spanAt spans i).aid spans))
      (Op.frames F (.reborrow i parent new kind prot implicit)))
    (K' := fun x T E => run (inAlloc (spanAt spans i).aid spans)
      (withByte (spanAt spans i).aid x spans) ops
      (Op.frames F (.reborrow i parent new kind prot implicit)) T E)
    hs hmem hlive hmut
    (by
      rw [h.frames]
      cases prot with
      | none => rfl
      | some fid =>
        unfold miriCheckFrameOpt at hfid
        unfold miriCheckFrameOpt
        dsimp only at hfid
        dsimp only
        rw [find_map]
        cases hff : miriFindFrame? fid F with
        | none => rw [hff] at hfid; cases hfid
        | some f => rfl)
    hstates (by rw [hreg, guarded_map hne])
    (fun x T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      dsimp only [Op.tree] at hR
      rw [here_self hne, has_self] at hE
      rw [here_self hne] at hR
      cases hp : usable T parent with
      | false => rw [hp] at hE; cases hE
      | true =>
        cases hn : (miriFindTopoNode? new T).isNone with
        | false => rw [hp, hn] at hE; cases hE
        | true =>
          rw [hp, hn, hstates] at hE
          have hE : (match accessByte T (guarded
              (bitAt (inAlloc (spanAt spans i).aid spans))
              (Op.frames F (.reborrow i parent new kind prot implicit)))
              parent access
              (inside (spanAt spans i).off (spanAt spans i).size x) E with
            | none => none
            | some E' => some (reborrowed T parent new outLoc.sifa
                (if inside (spanAt spans i).off (spanAt spans i).size x then
                  inLoc else outLoc) E')) = some E' := hE
          cases ha : accessByte T (guarded
              (bitAt (inAlloc (spanAt spans i).aid spans))
              (Op.frames F (.reborrow i parent new kind prot implicit)))
              parent access
              (inside (spanAt spans i).off (spanAt spans i).size x) E with
          | none => rw [ha] at hE; cases hE
          | some E1 => rw [ha] at hE; cases hE; exact ⟨rfl, rfl, E1, rfl, hR⟩)
  refine ⟨st', hst, Sim.one h hs (hf.trans hreg) heach hsame
    fun here has T E hother hrun => ?_⟩
  let ⟨E', hE, hR⟩ := run_cons hrun
  dsimp only [Op.byte] at hE
  dsimp only [Op.tree] at hR
  rw [hother i rfl] at hE hR
  cases hE
  exact hR

/-- The next frame of the script begins. -/
theorem Runs.enter {fid : Nat}
    (h : Runs spans root tags st F (.enter fid :: ops))
    (hfid : miriFindFrame? fid F = none) :
    ∃ st', miriBeginFrame st fid = .ok st' ∧
      Runs spans root tags st' (⟨fid, []⟩ :: F) ops := by
  refine ⟨⟨⟨fid, []⟩ :: st.frames, st.allocTrees⟩, ?_, ?_⟩
  · unfold miriBeginFrame
    rw [h.frames, find_map, hfid]
    rfl
  · exact {
      frames := congrArg (_ :: ·) h.frames
      names := h.names
      exists_ := h.exists_
      each := fun s hs => Each.same (st := st) ((h.each s hs).imp
        fun _ T E hrun => by
          let ⟨E', hE, hR⟩ := run_cons hrun
          cases hE
          exact hR) rfl
      unknown := h.unknown }

/-- The states of a byte satisfy `K` after the release of `ps`. -/
private def released (F : List MiriFrameProtectors)
    (K : List Bool → List Bool → List MiriTopoNode → List MiriTagEntry → Bool)
    (ps : List (Nat × Nat)) (here has : List Bool) (T : List MiriTopoNode)
    (E : List MiriTagEntry) : Bool :=
  match releaseByte (bitAt here) T (guarded (bitAt here) F) ps E with
  | none => false
  | some E' => K here has T E'

private theorem release_all {mem : MemoryState}
    {K : List Bool → List Bool → List MiriTopoNode → List MiriTagEntry → Bool} :
    ∀ (ps : List (Nat × Nat)) {st : MiriTbState},
      (∀ p, p ∈ ps → ∃ a, miriFindAllocation (spanAt spans p.1).aid
        mem.allocations = some a ∧ a.live = true) →
      ps.all (fun p => Nat.blt p.1 spans.length) = true →
      Sim spans root tags st F (released F K ps) →
      ∃ st', miriReleaseTagListForward mem st (ps.map fun p =>
          ((spanAt spans p.1).aid,
            tagsFrom (root (spanAt spans p.1).aid) tags p.2)) = .ok st' ∧
        Sim spans root tags st' F K
  | [], st, _, _, h => ⟨st, rfl, h⟩
  | (i, tag) :: ps, st, hmem, hin, h => by
    have hs := spanAt_mem spans i (bool_and_left hin)
    have hne := h.exists_ _ hs
    let ⟨a, ha, hlive⟩ := hmem _ (.head _)
    let ⟨st1, h1, hf, heach, hsame⟩ := (h.each _ hs).release (tag := tag)
      (P := guarded (bitAt (inAlloc (spanAt spans i).aid spans)) F)
      (K' := fun x => released F K ps (inAlloc (spanAt spans i).aid spans)
        (withByte (spanAt spans i).aid x spans))
      (by rw [h.frames, guarded_map hne])
      (fun x T E hrun => by
        unfold released releaseByte at hrun
        rw [here_self hne] at hrun
        cases ht : usable T tag with
        | false => rw [ht] at hrun; cases hrun
        | true =>
          cases hE : entriesOf (releaseSegment T
              (guarded (bitAt (inAlloc (spanAt spans i).aid spans)) F) tag
              ⟨0, 0, E⟩) with
          | none => rw [ht, hE] at hrun; cases hrun
          | some E' => rw [ht, hE] at hrun; exact ⟨rfl, E', rfl, hrun⟩)
    let ⟨st', h', hsim⟩ := release_all ps (st := st1)
      (fun p hp => hmem p (.tail _ hp)) (bool_and_right hin)
      (Sim.one h hs (hf.trans h.frames) heach hsame
        fun here has T E hother hrun => by
          unfold released releaseByte at hrun
          rw [hother i rfl] at hrun
          exact hrun)
    refine ⟨st', ?_, hsim⟩
    unfold miriReleaseTagListForward at h'
    unfold miriReleaseTagListForward
    rw [List.map_cons, List.foldl_cons]
    dsimp only
    rw [ha]
    dsimp only
    rw [hlive, ite_true_of rfl, h1]
    exact h'

/-- The next end of a frame in the script succeeds if the ranges that the frame
protects are live. -/
theorem Runs.exit {fid : Nat} {f : MiriFrameProtectors} {mem : MemoryState}
    (h : Runs spans root tags st F (.exit fid :: ops))
    (hfid : miriFindFrame? fid F = some f)
    (hin : f.protectedTags.all (fun p => Nat.blt p.1 spans.length) = true)
    (hmem : ∀ p, p ∈ f.protectedTags → ∃ a,
      miriFindAllocation (spanAt spans p.1).aid mem.allocations = some a ∧
        a.live = true) :
    ∃ st', miriExitCallFrame mem st fid = .ok st' ∧
      Runs spans root tags st' (Op.frames F (.exit fid)) ops := by
  let ⟨st1, h1, hsim⟩ := release_all (F := F)
    (K := fun here has T E => run here has ops (Op.frames F (.exit fid)) T E)
    f.protectedTags hmem hin {
      frames := h.frames
      names := h.names
      exists_ := h.exists_
      each := fun s hs => (h.each s hs).imp fun _ T E hrun => by
        let ⟨E', hE, hR⟩ := run_cons hrun
        dsimp only [Op.byte] at hE
        rw [hfid] at hE
        have hE : releaseByte (bitAt (inAlloc s.aid spans)) T
          (guarded (bitAt (inAlloc s.aid spans)) F) f.protectedTags E =
            some E' := hE
        unfold released
        rw [hE]
        exact hR
      unknown := h.unknown }
  refine ⟨miriEndCall st1 fid, ?_, ?_⟩
  · unfold miriExitCallFrame
    rw [h.frames, find_map, hfid]
    dsimp only [Option.map, frame]
    rw [h1]
  · exact {
      frames := by
        have hst : st1 = ⟨F.map (frame spans root tags), st1.allocTrees⟩ := by
          rw [← hsim.frames]
        rw [hst]
        exact end_map _ _ _
      names := h.names
      exists_ := h.exists_
      each := fun s hs => (hsim.each s hs).same rfl
      unknown := hsim.unknown }

/-- An execution can start with a script if it runs for every byte. -/
theorem Runs.start {next : Nat} (hframes : st.frames = [])
    (hunknown : ∀ aid, root aid = 0 →
      miriFindAllocTree? aid st.allocTrees = none)
    (h : ∀ s, s ∈ spans → s.aid ≠ 0 ∧ root s.aid < next ∧
      ∃ len, TreeIs st s.aid [⟨root s.aid, none, []⟩]
          (fun _ => [⟨root s.aid, miriNewAccessed .unique .none⟩]) len ∧
        ∀ t, t ∈ spans → t.aid = s.aid → t.off + t.size ≤ len)
    (hrun : ∀ s, s ∈ spans → ∀ x, run (inAlloc s.aid spans)
      (withByte s.aid x spans) ops [] rootTree rootEntries = true) :
    Runs spans root (fun i => next + i) st [] ops where
  frames := hframes
  names := add_injective next
  exists_ s hs := (h s hs).1
  each s hs :=
    let ⟨_, ht, hb⟩ := (h s hs).2.2
    .root (tagsFrom_injective (add_injective next) (older (h s hs).2.1)) rfl ht
      hb (hrun s hs)
  unknown := hunknown

private theorem map_eq {α β : Type} {f g : α → β} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    change f x :: xs.map f = g x :: xs.map g
    rw [h x (.head _), map_eq fun y hy => h y (.tail _ hy)]

/-- The script can use the numbers of unused tags again. -/
theorem Runs.forget {m d : Nat} {tags' : Nat → Nat}
    (h : Runs spans root tags st F (.forget m d :: ops))
    (htags : ∀ i, tags' i = skip m d tags i)
    (hF : F.all (fun f => f.protectedTags.all fun p => Nat.ble p.2 m) = true :=
      by rfl) :
    Runs spans root tags' st F ops := by
  have hr' : ∀ (aid : AllocId) (i : Nat), tagsFrom (root aid) tags' i =
      skip (m + 1) d (tagsFrom (root aid) tags) i := fun aid i => by
    cases i with
    | zero => rfl
    | succ i =>
      refine (htags i).trans ?_
      have hb : Nat.blt (i + 1) (m + 1) = Nat.blt i m := rfl
      unfold skip
      rw [hb]
      cases Nat.blt i m with
      | true => rfl
      | false =>
        have hs : i + 1 + d = i + d + 1 := Nat.succ_add i d
        rw [ite_false_of (fun h => nomatch h),
          ite_false_of (fun h => nomatch h), hs]
        rfl
  exact {
    frames := h.frames.trans (map_eq fun f hf => by
      refine congrArg (MiriFrameProtectors.mk f.frameId) (map_eq fun p hp => ?_)
      have hb : Nat.blt p.2 (m + 1) = true := Prune.all_mem
        (p := fun p : Nat × Nat => Nat.ble p.2 m) (Prune.all_mem
          (p := fun f : MiriFrameProtectors =>
            f.protectedTags.all fun p => Nat.ble p.2 m) hF hf) hp
      rw [hr']
      unfold skip
      rw [hb, ite_true_of rfl])
    names := fun a b => by
      rw [htags, htags]
      exact Prune.skip_injective h.names a b
    exists_ := h.exists_
    each := fun s hs => (h.each s hs).forget (hr' s.aid) fun _ T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      cases hf : forgettable m d T E with
      | false => rw [hf] at hE; cases hE
      | true => rw [hf] at hE; cases hE; exact ⟨rfl, hR⟩
    unknown := h.unknown }

/-! ### More and fewer ranges -/

/-- What a script does to a byte only depends on the ranges it is in. -/
theorem run_congr {here here' has has' : List Bool}
    (h1 : ∀ i, bitAt here i = bitAt here' i)
    (h2 : ∀ i, bitAt has i = bitAt has' i) :
    ∀ (ops : List Op) (F : List MiriFrameProtectors) (T : List MiriTopoNode)
      (E : List MiriTagEntry), run here has ops F T E = run here' has' ops F T E
  | [], _, _, _ => rfl
  | op :: ops, F, T, E => by
    unfold run
    rw [byte_congr h1 h2 op, tree_congr h1 op]
    cases op.byte (bitAt here') (bitAt has') F T E with
    | none => rfl
    | some E' => exact run_congr h1 h2 ops _ _ _

private theorem bitAt_snoc (b : Bool) : ∀ (xs : List Bool) (i : Nat),
    bitAt (xs ++ [b]) i = (bitAt xs i || (Nat.beq i xs.length && b))
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | x :: _, 0 => (Bool.or_false x).symm
  | _ :: xs, i + 1 => bitAt_snoc b xs i

private theorem bitAt_none : ∀ (xs : List Span) (i : Nat),
    bitAt (xs.map fun _ => false) i = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => bitAt_none xs i

theorem map_snoc {α β : Type} (f : α → β) (xs : List α) (x : α) :
    (xs ++ [x]).map f = xs.map f ++ [f x] := map_append f xs [x]

theorem spanAt_snoc (s : Span) : ∀ (spans : List Span) (i : Nat),
    Nat.blt i spans.length = true →
      spanAt (spans ++ [s]) i = spanAt spans i
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: spans, i + 1, h => spanAt_snoc s spans i h

theorem spanAt_last (s : Span) : ∀ spans : List Span,
    spanAt (spans ++ [s]) spans.length = s
  | [] => rfl
  | _ :: spans => spanAt_last s spans

theorem last_in_range (s : Span) : ∀ spans : List Span,
    Nat.blt spans.length (spans ++ [s]).length = true
  | [] => rfl
  | _ :: spans => last_in_range s spans

theorem length_snoc (s : Span) : ∀ spans : List Span,
    (spans ++ [s]).length = spans.length + 1
  | [] => rfl
  | _ :: spans => congrArg Nat.succ (length_snoc s spans)

private theorem mem_snoc {α : Type} {x y : α} {xs : List α}
    (h : x ∈ xs ++ [y]) : x ∈ xs ∨ x = y := by
  cases mem_append h with
  | inl h => exact .inl h
  | inr h =>
    cases h with
    | head => exact .inr rfl
    | tail _ h => cases h

private theorem mem_append_left {α : Type} {x : α} (ys : List α) :
    ∀ {xs : List α}, x ∈ xs → x ∈ xs ++ ys
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_append_left ys h)

private theorem bitAt_over {aid : AllocId} : ∀ (spans : List Span) (i : Nat),
    Nat.blt i spans.length = false → bitAt (inAlloc aid spans) i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: spans, i + 1, h => bitAt_over spans i h

/-- A byte of an allocation that has a range is not in a range `s` of another
one. -/
private theorem run_snoc {t s : Span} (hne : t.aid ≠ s.aid) (x : Nat)
    (T : List MiriTopoNode) (E : List MiriTagEntry) :
    run (inAlloc t.aid (spans ++ [s])) (withByte t.aid x (spans ++ [s])) ops F T
        E = run (inAlloc t.aid spans) (withByte t.aid x spans) ops F T E := by
  have hb : Nat.beq s.aid t.aid = false :=
    bool_eq_false_of_ne_true fun h => hne (nat_eq_of_beq h).symm
  refine run_congr (fun i => ?_) (fun i => ?_) ops F T E
  · unfold inAlloc
    rw [map_snoc, bitAt_snoc, hb, Bool.and_false, Bool.or_false]
  · unfold withByte
    rw [map_snoc, bitAt_snoc, hb, Bool.false_and, Bool.and_false, Bool.or_false]

/-- The root tags with that of a new allocation. -/
@[expose] def withRoot (root : AllocId → Nat) (new : AllocId) (rt : Nat)
    (aid : AllocId) : Nat :=
  if Nat.beq aid new then rt else root aid

theorem withRoot_other {root : AllocId → Nat} {new aid : AllocId} {rt : Nat}
    (h : aid ≠ new) : withRoot root new rt aid = root aid := by
  unfold withRoot
  rw [bool_eq_false_of_ne_true fun hb => h (nat_eq_of_beq hb)]
  rfl

theorem withRoot_self {root : AllocId → Nat} {new : AllocId} {rt : Nat} :
    withRoot root new rt new = rt := by
  unfold withRoot
  rw [nat_beq_refl]
  rfl

/-- The execution creates an allocation, with the root tag `rt`. The script goes
on with a range `s` of it. -/
theorem Runs.alloc {s : Span} {rt len : Nat} {st' : MiriTbState}
    (h : Runs spans root tags st F ops) (haid : s.aid ≠ 0)
    (hroot : root s.aid = 0) (hrt : rt ≠ 0)
    (hnew : ∀ i, Nat.beq rt (tags i) = false) (hb : s.off + s.size ≤ len)
    (hframes : st'.frames = st.frames)
    (ht : TreeIs st' s.aid [⟨rt, none, []⟩]
      (fun _ => [⟨rt, miriNewAccessed .unique .none⟩]) len)
    (hsame : SameElse s.aid st st')
    (hF : F.all (fun f => f.protectedTags.all fun p =>
      Nat.blt p.1 spans.length) = true)
    (hrun : ∀ b, run ((spans.map fun _ => false) ++ [true])
      ((spans.map fun _ => false) ++ [b]) ops F rootTree rootEntries = true) :
    Runs (spans ++ [s]) (withRoot root s.aid rt) tags st' F ops := by
  have hne : ∀ t, t ∈ spans → t.aid ≠ s.aid := fun t ht he => by
    let ⟨_, _, _, _, _, _, ⟨_, hf, _⟩, _⟩ := h.each t ht
    rw [he, h.unknown _ hroot] at hf
    cases hf
  exact {
    frames := by
      refine (hframes.trans h.frames).trans (map_eq fun f hf => ?_)
      refine congrArg (MiriFrameProtectors.mk f.frameId) (map_eq fun p hp => ?_)
      have hi : Nat.blt p.1 spans.length = true := Prune.all_mem
        (p := fun p : Nat × Nat => Nat.blt p.1 spans.length) (Prune.all_mem
          (p := fun f : MiriFrameProtectors =>
            f.protectedTags.all fun p => Nat.blt p.1 spans.length) hF hf) hp
      rw [spanAt_snoc s spans p.1 hi,
        withRoot_other (hne _ (spanAt_mem spans p.1 hi))]
    names := h.names
    exists_ := fun t ht => by
      cases mem_snoc ht with
      | inl ht => exact h.exists_ t ht
      | inr ht => rw [ht]; exact haid
    each := fun t ht' => by
      cases mem_snoc ht' with
      | inl hin =>
        rw [withRoot_other (hne t hin)]
        let ⟨len, T, f, k, A, g, h1, h2, h3, h4, h5⟩ :=
          (h.each t hin).same (hsame _ (hne t hin))
        refine ⟨len, T, f, k, A, g, h1, fun u hu he => ?_, h3, h4, fun x => ?_⟩
        · cases mem_snoc hu with
          | inl hu => exact h2 u hu he
          | inr hu => rw [hu] at he; exact absurd he.symm (hne t hin)
        · exact (run_snoc (hne t hin) x T (f x)).trans (h5 x)
      | inr he =>
        subst he
        rw [withRoot_self]
        refine .root (tagsFrom_injective h.names hnew) rfl ht
          (fun u hu he => ?_) fun x => ?_
        · cases mem_snoc hu with
          | inl hu => exact absurd he (hne u hu)
          | inr hu => rw [hu]; exact hb
        · have hnone : ∀ i, bitAt (inAlloc t.aid spans) i = false := fun i => by
            cases hi : Nat.blt i spans.length with
            | true =>
              rw [bitAt_inAlloc haid]
              exact bool_eq_false_of_ne_true fun h =>
                hne _ (spanAt_mem spans i hi) (nat_eq_of_beq h)
            | false => exact bitAt_over _ i hi
          refine (run_congr (fun i => ?_) (fun i => ?_) ops F _ _).trans
            (hrun (inside t.off t.size x))
          · unfold inAlloc
            rw [map_snoc, bitAt_snoc, bitAt_snoc, bitAt_none, map_length,
              map_length, nat_beq_refl]
            exact congrArg (· || _) (hnone i)
          · unfold withByte
            rw [map_snoc, bitAt_snoc, bitAt_snoc, bitAt_none, map_length,
              map_length, nat_beq_refl]
            refine congrArg (· || _) ?_
            have := bitAt_withByte t.aid x spans i
            refine this.trans ?_
            rw [← bitAt_inAlloc haid, hnone i]
            rfl
    unknown := fun aid h0 => by
      cases hb : Nat.beq aid s.aid with
      | true =>
        rw [nat_eq_of_beq hb, withRoot_self] at h0
        exact absurd h0 hrt
      | false =>
        have hn : aid ≠ s.aid := fun he => by
          rw [he, nat_beq_refl] at hb
          cases hb
        rw [withRoot_other hn] at h0
        exact (hsame aid hn).trans (h.unknown aid h0) }

/-- The script does not need the last range any more. -/
theorem Runs.drop {s : Span} (h : Runs (spans ++ [s]) root tags st F ops)
    (hne : ∀ t, t ∈ spans → t.aid ≠ s.aid)
    (hF : F.all (fun f => f.protectedTags.all fun p =>
      Nat.blt p.1 spans.length) = true) :
    Runs spans root tags st F ops where
  frames := h.frames.trans (map_eq fun f hf => by
    refine congrArg (MiriFrameProtectors.mk f.frameId) (map_eq fun p hp => ?_)
    have hi : Nat.blt p.1 spans.length = true := Prune.all_mem
      (p := fun p : Nat × Nat => Nat.blt p.1 spans.length) (Prune.all_mem
        (p := fun f : MiriFrameProtectors =>
          f.protectedTags.all fun p => Nat.blt p.1 spans.length) hF hf) hp
    rw [spanAt_snoc s spans p.1 hi])
  names := h.names
  exists_ t ht := h.exists_ t (mem_append_left [s] ht)
  each t ht :=
    let ⟨len, T, f, k, A, g, h1, h2, h3, h4, h5⟩ :=
      h.each t (mem_append_left [s] ht)
    ⟨len, T, f, k, A, g, h1, fun u hu => h2 u (mem_append_left [s] hu), h3, h4,
      fun x => (run_snoc (hne t ht) x T (f x)).symm.trans (h5 x)⟩
  unknown := h.unknown

/-! ### Single bytes -/

private theorem inside_first (off n : Nat) : inside off (n + 1) off = true :=
  inside_iff.mpr ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩

private theorem inside_rest {off n x : Nat} (h : off ≠ x) :
    inside off (n + 1) x = inside (off + 1) n x := by
  have hsum : off + (n + 1) = off + 1 + n := by
    rw [Nat.add_assoc, Nat.add_comm 1 n]
  cases hr : inside (off + 1) n x with
  | true =>
    let ⟨h1, h2⟩ := inside_iff.mp hr
    exact inside_iff.mpr ⟨Nat.le_of_succ_le h1, by rw [hsum]; exact h2⟩
  | false =>
    refine inside_false fun ⟨h1, h2⟩ => ?_
    rw [hsum] at h2
    rw [inside_iff.mpr ⟨Nat.lt_of_le_of_ne h1 h, h2⟩] at hr
    cases hr

private theorem inside_one {off x : Nat} (h : off ≠ x) :
    inside off 1 x = false :=
  (inside_rest (n := 0) h).trans (inside_false fun ⟨h1, h2⟩ =>
    absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _))

private theorem inside_none (off x : Nat) : inside off 0 x = false :=
  inside_false fun ⟨h1, h2⟩ =>
    absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)

/-- Accesses to `n` single bytes from `off`. -/
@[expose] def accessBytes (aid : AllocId) (tag : Nat) (kind : MiriAccessKind) :
    Nat → Nat → MiriTbState → MiriTbResult MiriTbState
  | _, 0, st => .ok st
  | off, n + 1, st =>
    match miriPerformRangedAccess st aid tag off 1 kind
        .visitChildrenOfAccessed with
    | .ok st' => accessBytes aid tag kind (off + 1) n st'
    | .err st' e => .err st' e

/-- What holds of a byte before the accesses to `n` bytes from `off`, if `K`
holds after them. -/
private def pending (P : List Nat) (tag : Nat) (kind : MiriAccessKind)
    (K : Nat → List MiriTopoNode → List MiriTagEntry → Bool) (off n x : Nat)
    (T : List MiriTopoNode) (E : List MiriTagEntry) : Bool :=
  usable T tag && match accessByte T P tag kind (inside off n x) E with
    | none => false
    | some E' => K x T E'

private theorem Each.bytes {r : Nat → Nat} {s : Span} {tag : Nat}
    {kind : MiriAccessKind} {P : List Nat}
    {K : Nat → List MiriTopoNode → List MiriTagEntry → Bool}
    (hs : s ∈ spans) : ∀ (n off : Nat) {st : MiriTbState},
      off + n ≤ s.off + s.size →
      miriProtectedTagsOnAlloc s.aid st.frames = P.map r →
      Each spans r st s.aid (pending P tag kind K off n) →
      ∃ st', accessBytes s.aid (r tag) kind off n st = .ok st' ∧
        st'.frames = st.frames ∧ Each spans r st' s.aid K ∧
        SameElse s.aid st st'
  | 0, off, st, _, _, h => ⟨st, rfl, rfl, h.imp fun x T E hk => by
      unfold pending at hk
      rw [inside_none] at hk
      exact bool_and_right hk, fun _ _ => rfl⟩
  | n + 1, off, st, hin, hP, h => by
    have hsum : off + (n + 1) = off + 1 + n := by
      rw [Nat.add_assoc, Nat.add_comm 1 n]
    let ⟨st1, h1, hf1, heach, ho1⟩ := h.access (off := off) (size := 1)
      (tag := tag) (kind := kind) (P := P)
      (K' := pending P tag kind K (off + 1) n) hs
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) off)
        hin) hP
      (fun x T E hk => by
        have hu := bool_and_left hk
        refine ⟨hu, ?_⟩
        have hk := bool_and_right hk
        cases Nat.decEq off x with
        | isTrue he =>
          subst he
          have h0 : inside (off + 1) n off = false := inside_false fun h =>
            Nat.not_succ_le_self _ h.1
          rw [inside_first] at hk
          cases ha : accessByte T P tag kind true E with
          | none => rw [ha] at hk; cases hk
          | some E' =>
            rw [ha] at hk
            refine ⟨E', by rw [inside_first off 0]; exact ha, ?_⟩
            unfold pending
            rw [hu, h0]
            exact hk
        | isFalse hne =>
          rw [inside_rest hne] at hk
          refine ⟨E, by rw [inside_one hne]; rfl, ?_⟩
          unfold pending
          rw [hu]
          exact hk)
    let ⟨st2, h2, hf2, heach2, ho2⟩ := Each.bytes hs n (off + 1) (st := st1)
      (by rw [← hsum]; exact hin) (by rw [hf1]; exact hP) heach
    refine ⟨st2, ?_, hf2.trans hf1, heach2, ho1.trans ho2⟩
    unfold accessBytes
    rw [h1]
    exact h2

/-- The next access of the script succeeds byte by byte. -/
theorem Runs.bytes {i tag : Nat} {kind : MiriAccessKind}
    (h : Runs spans root tags st F (.access i tag kind :: ops))
    (hi : Nat.blt i spans.length = true) :
    ∃ st', accessBytes (spanAt spans i).aid
        (tagsFrom (root (spanAt spans i).aid) tags tag) kind
        (spanAt spans i).off (spanAt spans i).size st = .ok st' ∧
      Runs spans root tags st' F ops := by
  have hs := spanAt_mem spans i hi
  have hne := h.exists_ _ hs
  let ⟨st', hst, hf, heach, hsame⟩ := Each.bytes (tag := tag) (kind := kind)
    (P := guarded (bitAt (inAlloc (spanAt spans i).aid spans)) F)
    (K := fun x T E => run (inAlloc (spanAt spans i).aid spans)
      (withByte (spanAt spans i).aid x spans) ops F T E)
    hs (spanAt spans i).size (spanAt spans i).off (Nat.le_refl _)
    (by rw [h.frames, guarded_map hne])
    ((h.each _ hs).imp fun x T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      rw [here_self hne, has_self] at hE
      unfold pending
      cases ht : usable T tag with
      | false => rw [ht] at hE; cases hE
      | true =>
        rw [ht] at hE
        have hE : accessByte T
          (guarded (bitAt (inAlloc (spanAt spans i).aid spans)) F) tag kind
          (inside (spanAt spans i).off (spanAt spans i).size x) E = some E' :=
            hE
        rw [hE]
        exact hR)
  refine ⟨st', hst, Sim.one h hs (hf.trans h.frames) heach hsame
    fun here has T E hother hrun => ?_⟩
  let ⟨E', hE, hR⟩ := run_cons hrun
  dsimp only [Op.byte] at hE
  rw [hother i rfl] at hE
  cases hE
  exact hR

end Machine

/-! ## The state after a script -/

/-- The tree and the states of a byte after a script. -/
@[expose] def exec (here has : Nat → Bool) :
    List Op → List MiriFrameProtectors → List MiriTopoNode →
      List MiriTagEntry → Option (List MiriTopoNode × List MiriTagEntry)
  | [], _, T, E => some (T, E)
  | op :: ops, F, T, E =>
    match op.byte here has F T E with
    | none => none
    | some E' => exec here has ops (op.frames F) (op.tree here T) E'

/-- The frames after a script. -/
@[expose] def framesAfter :
    List Op → List MiriFrameProtectors → List MiriFrameProtectors
  | [], F => F
  | op :: ops, F => framesAfter ops (op.frames F)

@[expose] def sameList {α : Type} (same : α → α → Bool) :
    List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameList same xs ys
  | [], _ :: _ | _ :: _, [] => false

private theorem eq_of_sameList {α : Type} {same : α → α → Bool}
    (h : ∀ x y, same x y = true → x = y) :
    ∀ {xs ys : List α}, sameList same xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, hs => by
    rw [h x y (bool_and_left hs), eq_of_sameList h (bool_and_right hs)]
  | [], _ :: _, hs => nomatch hs
  | _ :: _, [], hs => nomatch hs

@[expose] def sameParent : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | none, some _ | some _, none => false

@[expose] def sameNode (a b : MiriTopoNode) : Bool :=
  Nat.beq a.tag b.tag && sameParent a.parent b.parent &&
    sameList Nat.beq a.children b.children

private theorem eq_of_sameNode (a b : MiriTopoNode)
    (h : sameNode a b = true) : a = b := by
  let ⟨t, p, c⟩ := a
  let ⟨t', p', c'⟩ := b
  have h1 : t = t' := nat_eq_of_beq (bool_and_left (bool_and_left h))
  have h2 : sameParent p p' = true := bool_and_right (bool_and_left h)
  have h2 : p = p' := by
    cases p with
    | none => cases p' with
      | none => rfl
      | some _ => cases h2
    | some _ => cases p' with
      | none => cases h2
      | some _ => rw [nat_eq_of_beq h2]
  have h3 : c = c' :=
    eq_of_sameList (fun _ _ h => nat_eq_of_beq h) (bool_and_right h)
  rw [h1, h2, h3]

@[expose] def permCode : MiriPerm → Nat
  | .cell => 0
  | .reservedFrz false => 1
  | .reservedFrz true => 2
  | .reservedIM => 3
  | .unique => 4
  | .frozen => 5
  | .disabled => 6

@[expose] def sifaCode : MiriSifa → Nat
  | .none => 0
  | .read => 1
  | .write => 2

@[expose] def sameEntry (a b : MiriTagEntry) : Bool :=
  Nat.beq a.tag b.tag && Nat.beq (permCode a.loc.perm) (permCode b.loc.perm) &&
    (a.loc.accessed == b.loc.accessed) &&
    Nat.beq (sifaCode a.loc.sifa) (sifaCode b.loc.sifa)

private theorem permCode_injective : ∀ p q : MiriPerm,
    permCode p = permCode q → p = q := by
  intro p q h
  cases p with
  | reservedFrz b =>
    cases q with
    | reservedFrz c => cases b <;> cases c <;> first | rfl | cases h
    | _ => cases b <;> cases h
  | _ =>
    cases q with
    | reservedFrz c => cases c <;> cases h
    | _ => first | rfl | cases h

private theorem eq_of_sameEntry (a b : MiriTagEntry)
    (h : sameEntry a b = true) : a = b := by
  let ⟨t, p, c, s⟩ := a
  let ⟨t', p', c', s'⟩ := b
  have h1 : t = t' :=
    nat_eq_of_beq (bool_and_left (bool_and_left (bool_and_left h)))
  have h2 : p = p' := permCode_injective p p'
    (nat_eq_of_beq (bool_and_right (bool_and_left (bool_and_left h))))
  have h3 : (c == c') = true := bool_and_right (bool_and_left h)
  have h3 : c = c' := by cases c <;> cases c' <;> first | rfl | cases h3
  have h4 : sifaCode s = sifaCode s' := nat_eq_of_beq (bool_and_right h)
  have h4 : s = s' := by cases s <;> cases s' <;> first | rfl | cases h4
  rw [h1, h2, h3, h4]

theorem exec_congr {here here' has has' : Nat → Bool}
    (h1 : ∀ i, here i = here' i) (h2 : ∀ i, has i = has' i) :
    ∀ (ops : List Op) (F : List MiriFrameProtectors) (T : List MiriTopoNode)
      (E : List MiriTagEntry), exec here has ops F T E = exec here' has' ops F T E
  | [], _, _, _ => rfl
  | op :: ops, F, T, E => by
    unfold exec
    rw [byte_congr h1 h2 op, tree_congr h1 op]
    cases op.byte here' has' F T E with
    | none => rfl
    | some _ => exact exec_congr h1 h2 ops _ _ _

/-- Whether a script gives a byte the tree `T` and the states `E`. -/
@[expose] def gives (after : Option (List MiriTopoNode × List MiriTagEntry))
    (T : List MiriTopoNode) (E : List MiriTagEntry) : Bool :=
  match after with
  | none => false
  | some (T', E') => sameList sameNode T' T && sameList sameEntry E' E

/-- A check that a byte has the tree and the states that the script `past`
gives it. The script may begin before the allocation of the byte does. -/
@[expose] def since (past : List Op) : Check where
  ok here has := gives (exec here has past [] rootTree rootEntries)
  congr h1 h2 T E := congrArg (gives · T E) (exec_congr h1 h2 past _ _ _)

private theorem exec_of_since {past : List Op} {here has : Nat → Bool}
    {T : List MiriTopoNode} {E : List MiriTagEntry}
    (h : (since past).ok here has T E = true) :
    exec here has past [] rootTree rootEntries = some (T, E) := by
  dsimp only [since, gives] at h
  cases he : exec here has past [] rootTree rootEntries with
  | none => rw [he] at h; cases h
  | some s =>
    rw [he] at h
    let ⟨T', E'⟩ := s
    rw [eq_of_sameList eq_of_sameNode (bool_and_left h),
      eq_of_sameList eq_of_sameEntry (bool_and_right h)]

/-- `op` with other numbers for the frames. -/
@[expose] def Op.renumber (σ : Nat → Nat) : Op → Op
  | .access i tag kind => .access i tag kind
  | .reborrow i parent new kind prot implicit =>
    .reborrow i parent new kind (prot.map σ) implicit
  | .enter fid => .enter (σ fid)
  | .exit fid => .exit (σ fid)
  | .forget m d => .forget m d
  | .check c => .check c

@[expose] def renumber (σ : Nat → Nat) (f : MiriFrameProtectors) :
    MiriFrameProtectors :=
  ⟨σ f.frameId, f.protectedTags⟩

section Renumber

variable {σ : Nat → Nat} {here has : Nat → Bool}

private theorem guarded_renumber (F : List MiriFrameProtectors) :
    guarded here (F.map (renumber σ)) = guarded here F := by
  unfold guarded
  exact foldl_map (s := id) (t := renumber σ) (fun _ _ => rfl) F []

private theorem find_renumber (hσ : Injective σ) (fid : Nat)
    (F : List MiriFrameProtectors) :
    miriFindFrame? (σ fid) (F.map (renumber σ)) =
      (miriFindFrame? fid F).map (renumber σ) :=
  foldl_map (s := Option.map (renumber σ)) (fun acc f => by
    have hf : Nat.beq (renumber σ f).frameId (σ fid) =
      Nat.beq f.frameId fid := hσ _ _
    rw [hf]
    cases Nat.beq f.frameId fid <;> rfl) F none

private theorem register_renumber (hσ : Injective σ) (i new : Nat)
    (prot : Option Nat) (F : List MiriFrameProtectors) :
    (miriRegisterProtectorOpt ⟨F.map (renumber σ), []⟩ (prot.map σ) i
        new).frames =
      (miriRegisterProtectorOpt ⟨F, []⟩ prot i new).frames.map
        (renumber σ) := by
  cases prot with
  | none => rfl
  | some fid =>
    dsimp only [miriRegisterProtectorOpt, Option.map]
    induction F with
    | nil => rfl
    | cons f F ih =>
      dsimp only [List.map]
      rw [ih]
      refine congrArg (· :: _) ?_
      have hf : Nat.beq (renumber σ f).frameId (σ fid) =
        Nat.beq f.frameId fid := hσ _ _
      rw [hf]
      cases Nat.beq f.frameId fid <;> rfl

private theorem end_renumber (hσ : Injective σ) (fid : Nat)
    (F : List MiriFrameProtectors) :
    (miriEndCall ⟨F.map (renumber σ), []⟩ (σ fid)).frames =
      (miriEndCall ⟨F, []⟩ fid).frames.map (renumber σ) :=
  foldl_map (s := List.map (renumber σ)) (fun acc f => by
    have hf : Nat.beq (renumber σ f).frameId (σ fid) =
      Nat.beq f.frameId fid := hσ _ _
    rw [hf]
    cases Nat.beq f.frameId fid with
    | true => rfl
    | false => exact (map_append _ acc [f]).symm) F []

private theorem frames_renumber (hσ : Injective σ) (op : Op)
    (F : List MiriFrameProtectors) :
    (op.renumber σ).frames (F.map (renumber σ)) =
      (op.frames F).map (renumber σ) := by
  cases op with
  | reborrow i parent new kind prot implicit =>
    exact register_renumber hσ i new prot F
  | exit fid => exact end_renumber hσ fid F
  | access _ _ _ | enter _ | forget _ _ | check _ => rfl

private theorem byte_renumber (hσ : Injective σ) (op : Op)
    (F : List MiriFrameProtectors) (T : List MiriTopoNode)
    (E : List MiriTagEntry) :
    (op.renumber σ).byte here has (F.map (renumber σ)) T E =
      op.byte here has F T E := by
  cases op with
  | access i tag kind =>
    dsimp only [Op.renumber, Op.byte]
    rw [guarded_renumber]
  | reborrow i parent new kind prot implicit =>
    have hp : miriIsProtectedOpt (prot.map σ) = miriIsProtectedOpt prot := by
      cases prot <;> rfl
    dsimp only [Op.renumber, Op.byte]
    rw [hp, register_renumber hσ, guarded_renumber]
  | exit fid =>
    dsimp only [Op.renumber, Op.byte]
    rw [find_renumber hσ, guarded_renumber]
    cases miriFindFrame? fid F <;> rfl
  | enter _ | forget _ _ | check _ => rfl

/-- The numbers of the frames do not matter. -/
private theorem run_renumber (hσ : Injective σ) {here has : List Bool} :
    ∀ (ops : List Op) (F : List MiriFrameProtectors) (T : List MiriTopoNode)
      (E : List MiriTagEntry),
      run here has (ops.map (Op.renumber σ)) (F.map (renumber σ)) T E =
        run here has ops F T E
  | [], _, _, _ => rfl
  | op :: ops, F, T, E => by
    have ht : (op.renumber σ).tree (bitAt here) T = op.tree (bitAt here) T := by
      cases op <;> rfl
    dsimp only [List.map]
    unfold run
    rw [byte_renumber hσ, frames_renumber hσ, ht]
    cases op.byte (bitAt here) (bitAt has) F T E with
    | none => rfl
    | some E' => exact run_renumber hσ ops _ _ _

end Renumber

section Since

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {st : MiriTbState} {F : List MiriFrameProtectors} {ops : List Op}

/-- Every byte is in the state that the script `past` gives it. -/
@[expose] def Since (spans : List Span) (root : AllocId → Nat)
    (tags : Nat → Nat) (st : MiriTbState) (F : List MiriFrameProtectors)
    (past : List Op) : Prop :=
  Sim spans root tags st F fun here has T E =>
    (since past).ok (bitAt here) (bitAt has) T E

/-- A check of the script holds for every byte. -/
theorem Runs.checked {past : List Op}
    (h : Runs spans root tags st F (.check (since past) :: ops)) :
    Since spans root tags st F past where
  frames := h.frames
  names := h.names
  exists_ := h.exists_
  each := fun s hs => (h.each s hs).imp fun x T E hrun => by
    let ⟨E', hE, _⟩ := run_cons hrun
    dsimp only [Op.byte] at hE
    cases hc : (since past).ok (bitAt (inAlloc s.aid spans))
        (bitAt (withByte s.aid x spans)) T E with
    | true => rfl
    | false => rw [hc] at hE; cases hE
  unknown := h.unknown

/-- Whether `ops` can follow the script `past` for a byte. The byte is in the
ranges `has` of the script `past` and in the ranges `has'` of the script
`ops`. -/
@[expose] def follows (here has : List Bool) (past : List Op)
    (here' has' : List Bool) (ops : List Op) : Bool :=
  match exec (bitAt here) (bitAt has) past [] rootTree rootEntries with
  | none => true
  | some (T, E) => run here' has' ops (framesAfter past []) T E

/-- An execution can go on with a script that follows `past`. The script may be
about other ranges `spans'` of the same allocations, and it gives the frames
other numbers. -/
theorem Since.runs {spans' : List Span} {past : List Op} {σ : Nat → Nat}
    (h : Since spans root tags st F past) (hσ : Injective σ)
    (hspans : ∀ s', s' ∈ spans' → ∃ s, s ∈ spans ∧ s.aid = s'.aid ∧
      s'.off + s'.size ≤ s.off + s.size)
    (hrun : ∀ s', s' ∈ spans' → ∀ x, follows (inAlloc s'.aid spans)
      (withByte s'.aid x spans) past (inAlloc s'.aid spans')
      (withByte s'.aid x spans') ops = true)
    (hF : (framesAfter past []).map (renumber σ) = F := by rfl)
    (hsame : F.map (frame spans' root tags) = F.map (frame spans root tags) :=
      by rfl) :
    Runs spans' root tags st F (ops.map (Op.renumber σ)) where
  frames := h.frames.trans hsame.symm
  names := h.names
  exists_ := fun s' hs' => by
    let ⟨s, hs, he, _⟩ := hspans s' hs'
    rw [← he]
    exact h.exists_ s hs
  each := fun s' hs' => by
    let ⟨s, hs, he, _⟩ := hspans s' hs'
    let ⟨len, T, f, k, A, g, h1, h2, h3, h4, h5⟩ := h.each s hs
    rw [he] at h1 h3 h4 h5
    refine ⟨len, T, f, k, A, g, h1, fun t' ht' ha => ?_, h3, h4, fun x => ?_⟩
    · let ⟨t, ht, he', hle⟩ := hspans t' ht'
      exact Nat.le_trans hle (h2 t ht (by rw [he', ha, he]))
    · have hf := hrun s' hs' x
      unfold follows at hf
      rw [exec_of_since (h5 x)] at hf
      rw [← hF]
      exact (run_renumber hσ ops _ _ _).trans hf
  unknown := h.unknown

end Since

/-! ## Constants -/

section Constants

private theorem keep_acc {α β : Type} {f : β → α → β} :
    ∀ {xs : List α} {acc : β}, (∀ x, x ∈ xs → ∀ b, f b x = b) →
      xs.foldl f acc = acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    rw [List.foldl_cons, h x (.head _) acc]
    exact keep_acc fun y hy => h y (.tail _ hy)

private theorem of_mem_map {α β : Type} {f : α → β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x, f x = y
  | x :: _, .head _ => ⟨x, rfl⟩
  | _ :: _, .tail _ h => of_mem_map h

private theorem other_frames {fid : Nat} :
    ∀ {F : List MiriFrameProtectors} {acc : Option MiriFrameProtectors},
      F.foldl (fun acc f => if Nat.beq f.frameId fid then some f else acc)
        acc = none →
      acc = none ∧ ∀ f, f ∈ F → Nat.beq f.frameId fid = false
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | f :: F, acc, h => by
    rw [List.foldl_cons] at h
    let ⟨h1, h2⟩ := other_frames h
    cases hf : Nat.beq f.frameId fid with
    | true => rw [hf] at h1; cases h1
    | false =>
      rw [hf] at h1
      exact ⟨h1, fun g hg => match hg with
        | .head _ => hf
        | .tail _ hg => h2 g hg⟩

/-- What a call does that reads its first argument, for a byte of the
argument. -/
private def readOps (implicit : Bool) : List Op :=
  [.reborrow 0 0 1 .shared (some 0) implicit, .access 0 1 .read, .exit 0]

private theorem read_runs : ∀ implicit here : Bool,
    run [true] [here] (readOps implicit) [⟨0, []⟩] rootTree rootEntries =
      true := fun implicit here => by
  cases implicit <;> cases here <;> rfl

/-- A call can read an allocation that no reborrow has reached, if no frame
protects a tag of it. -/
private theorem read_fresh {st : MiriTbState} {s : Span} {r n len fid : Nat}
    {implicit : Bool} {mem : MemoryState} {a : Allocation} (hr : r < n)
    (ht : TreeIs st s.aid [⟨r, none, []⟩]
      (fun _ => [⟨r, miriNewAccessed .unique .none⟩]) len)
    (hin : s.off + s.size ≤ len)
    (hfid : miriFindFrame? fid st.frames = none)
    (hprot : ∀ f, f ∈ st.frames → ∀ p, p ∈ f.protectedTags →
      Nat.beq p.1 s.aid = false)
    (hmem : miriFindAllocation s.aid mem.allocations = some a)
    (hlive : a.live = true) :
    ∃ st1 st2 st3 st4, miriBeginFrame st fid = .ok st1 ∧
      miriReborrowTagRanged mem st1 (some fid) s.aid n r .shared false .fnEntry
        implicit { isFreeze := true } s.off s.size = .ok (st2, n) ∧
      miriPerformRangedAccess st2 s.aid n s.off s.size .read
        .visitChildrenOfAccessed = .ok st3 ∧
      miriExitCallFrame mem st3 fid = .ok st4 ∧ SameElse s.aid st st4 := by
  let st1 : MiriTbState := ⟨⟨fid, []⟩ :: st.frames, st.allocTrees⟩
  let own : List MiriFrameProtectors := ⟨fid, [(s.aid, n)]⟩ :: st.frames
  have hother := (other_frames hfid).2
  have hreg : (miriRegisterProtectorOpt st1 (some fid) s.aid n).frames =
      own := by
    dsimp only [miriRegisterProtectorOpt, st1, List.map]
    rw [nat_beq_refl, ite_true_of rfl]
    refine congrArg (_ :: ·) ?_
    have h : ∀ F : List MiriFrameProtectors,
        (∀ f, f ∈ F → Nat.beq f.frameId fid = false) →
        F.map (fun f => if Nat.beq f.frameId fid then
          { frameId := f.frameId
            protectedTags := f.protectedTags ++ [(s.aid, n)] } else f) = F := by
      intro F
      induction F with
      | nil => exact fun _ => rfl
      | cons f F ih =>
        intro h
        dsimp only [List.map]
        rw [h f (.head _), ih fun g hg => h g (.tail _ hg)]
        rfl
    exact h _ hother
  have hown : miriProtectedTagsOnAlloc s.aid own =
      [1].map (tagsFrom r fun i => n + i) := by
    dsimp only [miriProtectedTagsOnAlloc, own, List.foldl_cons, List.foldl_nil]
    rw [nat_beq_refl, ite_true_of rfl]
    exact keep_acc fun f hf _ => keep_acc fun p hp _ => by
      rw [hprot f hf p hp]
      rfl
  have hfind : miriFindFrame? fid own = some ⟨fid, [(s.aid, n)]⟩ := by
    dsimp only [miriFindFrame?, own, List.foldl_cons]
    rw [nat_beq_refl, ite_true_of rfl]
    exact keep_acc fun f hf _ => by
      rw [hother f hf]
      rfl
  have hbegin : miriBeginFrame st fid = .ok st1 := by
    unfold miriBeginFrame
    rw [hfid]
  have touched : ∀ x, bitAt (withByte s.aid x [s]) 0 =
      inside s.off s.size x := fun x => by
    change (Nat.beq s.aid s.aid && inside s.off s.size x) = _
    rw [nat_beq_refl]
    rfl
  have h1 : Each [s] (tagsFrom r fun i => n + i) st1 s.aid fun x T E =>
      run [true] (withByte s.aid x [s]) (readOps implicit) [⟨0, []⟩] T E := by
    refine .root (tagsFrom_injective (add_injective n) (older hr)) rfl ht
      (fun t ht _ => ?_) fun x => read_runs implicit _
    cases ht with
    | head => exact hin
    | tail _ h => cases h
  have hbit : bitAt [true] 0 = true := rfl
  let ⟨inLoc, outLoc, made, hstates⟩ :=
    newStates_some .shared (miriIsProtectedOpt (some 0)) implicit
  let ⟨st2, hst2, hf2, h2, hsame2⟩ := h1.reborrow (parent := 0) (new := 1)
    (kind := .shared) (prot := some fid) (implicit := implicit) (P := [1])
    (K' := fun x T E => run [true] (withByte s.aid x [s])
      [.access 0 1 .read, .exit 0] [⟨0, [(0, 1)]⟩] T E) (.head _) hmem hlive
    (fun h => nomatch h)
    (by
      unfold miriCheckFrameOpt
      dsimp only [st1, miriFindFrame?, List.foldl_cons]
      rw [nat_beq_refl, ite_true_of rfl,
        keep_acc fun f hf _ => by rw [hother f hf]; rfl])
    hstates ((congrArg _ hreg).trans hown)
    (fun x T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      rw [hbit, touched] at hE
      cases hp : usable T 0 with
      | false => rw [hp] at hE; cases hE
      | true =>
        cases hn : (miriFindTopoNode? 1 T).isNone with
        | false => rw [hp, hn] at hE; cases hE
        | true =>
          rw [hp, hn, hstates] at hE
          have hE : (match
              accessByte T [1] 0 made (inside s.off s.size x) E with
            | none => none
            | some E' => some (reborrowed T 0 1 outLoc.sifa
                (if inside s.off s.size x then inLoc else outLoc) E')) =
              some E' := hE
          cases ha : accessByte T [1] 0 made (inside s.off s.size x) E with
          | none => rw [ha] at hE; cases hE
          | some E1 => rw [ha] at hE; cases hE; exact ⟨rfl, rfl, E1, rfl, hR⟩)
  have hf2 : st2.frames = own := hf2.trans hreg
  let ⟨st3, hst3, hf3, h3, hsame3⟩ := h2.access (tag := 1) (kind := .read)
    (P := [1])
    (K' := fun x T E => run [true] (withByte s.aid x [s]) [.exit 0]
      [⟨0, [(0, 1)]⟩] T E)
    (.head _) (Nat.le_refl _) (by rw [hf2]; exact hown)
    (fun x T E hrun => by
      let ⟨E', hE, hR⟩ := run_cons hrun
      dsimp only [Op.byte] at hE
      rw [hbit, touched] at hE
      cases ht : usable T 1 with
      | false => rw [ht] at hE; cases hE
      | true => rw [ht] at hE; exact ⟨rfl, E', hE, hR⟩)
  have hf3 : st3.frames = own := hf3.trans hf2
  let ⟨st4, hst4, _, _, hsame4⟩ := h3.release (tag := 1) (P := [1])
    (K' := fun _ _ _ => true) (by rw [hf3]; exact hown)
    (fun _ T E hrun => by
      let ⟨E', hE, _⟩ := run_cons hrun
      have hE : releaseByte (bitAt [true]) T [1] [(0, 1)] E = some E' := hE
      unfold releaseByte at hE
      rw [hbit] at hE
      cases ht : usable T 1 with
      | false => rw [ht] at hE; cases hE
      | true =>
        cases hr : entriesOf (releaseSegment T [1] 1 ⟨0, 0, E⟩) with
        | none => rw [ht, hr] at hE; cases hE
        | some E1 => exact ⟨rfl, E1, rfl, rfl⟩)
  refine ⟨st1, st2, st3, miriEndCall st4 fid, hbegin, hst2, hst3, ?_,
    (hsame2.trans hsame3).trans hsame4⟩
  unfold miriExitCallFrame
  rw [hf3, hfind]
  dsimp only [miriReleaseTagListForward, List.foldl_cons, List.foldl_nil]
  rw [hmem]
  dsimp only
  rw [hlive, ite_true_of rfl]
  have hst4 : miriReleaseOneProtector st3 s.aid n = .ok st4 := hst4
  rw [hst4]

/-- A call can read a new allocation that the script does not know, as the
evaluation of a constant makes it. Its root tag `r` is new too. That changes no
other tree. -/
theorem Runs.constant {spans : List Span} {root : AllocId → Nat}
    {tags : Nat → Nat} {st st' : MiriTbState} {F : List MiriFrameProtectors}
    {ops : List Op} {s : Span} {r n len fid : Nat} {implicit : Bool}
    {mem : MemoryState} {a : Allocation}
    (h : Runs spans root tags st F ops) (haid : s.aid ≠ 0)
    (hroot : root s.aid = 0) (hframes : st'.frames = st.frames) (hr : r < n)
    (ht : TreeIs st' s.aid [⟨r, none, []⟩]
      (fun _ => [⟨r, miriNewAccessed .unique .none⟩]) len)
    (hin : s.off + s.size ≤ len) (hfid : miriFindFrame? fid F = none)
    (hmem : miriFindAllocation s.aid mem.allocations = some a)
    (hlive : a.live = true) :
    ∃ st1 st2 st3 st4, miriBeginFrame st' fid = .ok st1 ∧
      miriReborrowTagRanged mem st1 (some fid) s.aid n r .shared false .fnEntry
        implicit { isFreeze := true } s.off s.size = .ok (st2, n) ∧
      miriPerformRangedAccess st2 s.aid n s.off s.size .read
        .visitChildrenOfAccessed = .ok st3 ∧
      miriExitCallFrame mem st3 fid = .ok st4 ∧ SameElse s.aid st' st4 := by
  have hframes := hframes.trans h.frames
  refine read_fresh hr ht hin (by rw [hframes, find_map, hfid]; rfl)
    (fun f hf p hp => ?_) hmem hlive
  rw [hframes] at hf
  have hnone : ∀ i, Nat.beq (spanAt spans i).aid s.aid = false := fun i => by
    cases hi : Nat.blt i spans.length with
    | true =>
      refine bool_eq_false_of_ne_true fun hb => ?_
      have hs := spanAt_mem spans i hi
      let ⟨_, _, _, _, _, _, ⟨_, hfound, _⟩, _⟩ := h.each _ hs
      rw [nat_eq_of_beq hb, h.unknown _ hroot] at hfound
      cases hfound
    | false =>
      have h0 : ∀ (spans : List Span) (i : Nat),
          Nat.blt i spans.length = false → (spanAt spans i).aid = 0 := by
        intro spans
        induction spans with
        | nil => exact fun _ _ => rfl
        | cons _ spans ih =>
          intro i hi
          cases i with
          | zero => cases hi
          | succ i => exact ih i hi
      rw [h0 spans i hi]
      exact beq_zero haid
  let ⟨g, hg⟩ := of_mem_map hf
  subst hg
  let ⟨q, hq⟩ := of_mem_map hp
  subst hq
  exact hnone q.1

end Constants

end Anneal.MiriTreeBorrows.Script

end
