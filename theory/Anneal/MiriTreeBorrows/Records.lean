-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.InitLemmas
public import Anneal.MirWp.TbFraming
public import Anneal.MirWp.TbReadSegments
public import Anneal.MiriTreeBorrows.Prune
public import Trusted.MirSemantics.RunEndTb

@[expose] public section

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-!
# A Borrow Tree Does Not Forget

The end of a watched run sees in the borrow trees for which bytes the run used a
pointer of its caller (`tbPointersKept`), and where a write ended a reference of
the caller, or an access went around one (`tbReadOnlyKept`). That is only right
if no later step takes such a record away. The machine changes the trees with
five functions, and each of them keeps all records (`Later`):

- `tbAccessMem`, for an access,
- `tbReborrowOnePtr`, which adds a tag,
- `miriBeginFrame` and `miriExitCallFrame`, for a call and its end, which can
  access memory again,
- `miriInitAllocTree`, for the tree of a new allocation.

Three parts of the argument have no theorem, but the definitions show them:

- The machine changes the trees in no other way.
- An allocation that gets a tree has none yet, because its id is new.
  `Later.newTree` needs that.
- A step leaves `callerMem` as it is, and in `run` it only sets flags
  (`tbEnterBody`). So the end of the run looks at the places and the tags that
  the caller had at the start.
-/

/-- What a tag has done or lost at a byte if its state there is `old` is so for
`new` too: there was an access through it, or it permits none any more. -/
def LocLater (old new : MiriLocState) : Prop :=
  (old.accessed = true → new.accessed = true) ∧
    (miriPermIsDisabled old.perm = true → miriPermIsDisabled new.perm = true)

/-- `loc` is the state of the tag `tag` at the byte `x` in `segs`. -/
def StateAt (segs : List MiriSegment) (tag x : Nat) (loc : MiriLocState) :
    Prop :=
  ∃ seg, seg ∈ segs ∧ seg.offset ≤ x ∧ x < seg.offset + seg.size ∧
    ∃ e, miriFindTagEntry? tag seg.entries = some e ∧ e.loc = loc

/-- Each tag below `next` that has a state at a byte in a tree of `old` has one
there in the tree of `new` for the same allocation. What it has done or lost
stays so. -/
def Later (next : Nat) (old new : MiriTbState) : Prop :=
  ∀ aid t, miriFindAllocTree? aid old.allocTrees = some t →
    ∃ t', miriFindAllocTree? aid new.allocTrees = some t' ∧
      ∀ tag x loc, tag < next → StateAt t.segments tag x loc →
        ∃ loc', StateAt t'.segments tag x loc' ∧ LocLater loc loc'

/-! ## The segments of a tree -/

private theorem LocLater.refl (loc : MiriLocState) : LocLater loc loc :=
  ⟨id, id⟩

/-- `Later` for the segments of one tree. -/
private def Kept (next : Nat) (old new : List MiriSegment) : Prop :=
  ∀ tag x loc, tag < next → StateAt old tag x loc →
    ∃ loc', StateAt new tag x loc' ∧ LocLater loc loc'

private theorem Kept.refl (next : Nat) (segs : List MiriSegment) :
    Kept next segs segs :=
  fun _ _ loc _ h => ⟨loc, h, .refl loc⟩

private theorem Kept.trans {next : Nat} {a b c : List MiriSegment}
    (first : Kept next a b) (second : Kept next b c) : Kept next a c :=
  fun tag x loc hn h =>
    let ⟨loc', h', hl⟩ := first tag x loc hn h
    let ⟨loc'', h'', hl'⟩ := second tag x loc' hn h'
    ⟨loc'', h'', fun h => hl'.1 (hl.1 h), fun h => hl'.2 (hl.2 h)⟩

theorem Later.refl (next : Nat) (st : MiriTbState) : Later next st st :=
  fun _ t h => ⟨t, h, Kept.refl next t.segments⟩

theorem Later.trans {next : Nat} {a b c : MiriTbState}
    (first : Later next a b) (second : Later next b c) : Later next a c :=
  fun aid t h =>
    let ⟨t', h', hk⟩ := first aid t h
    let ⟨t'', h'', hk'⟩ := second aid t' h'
    ⟨t'', h'', Kept.trans hk hk'⟩

private theorem Kept.append {next : Nat} {a a' b b' : List MiriSegment}
    (ha : Kept next a a') (hb : Kept next b b') :
    Kept next (a ++ b) (a' ++ b') := by
  intro tag x loc hn ⟨seg, hm, hs⟩
  cases Prune.mem_append hm with
  | inl hm =>
    let ⟨loc', ⟨seg', hm', hs'⟩, hl⟩ := ha tag x loc hn ⟨seg, hm, hs⟩
    exact ⟨loc', ⟨seg', List.mem_append_left _ hm', hs'⟩, hl⟩
  | inr hm =>
    let ⟨loc', ⟨seg', hm', hs'⟩, hl⟩ := hb tag x loc hn ⟨seg, hm, hs⟩
    exact ⟨loc', ⟨seg', List.mem_append_right _ hm', hs'⟩, hl⟩

/-- A fold that adds in every step what one segment becomes. -/
private theorem Kept.fold {β : Type} {next : Nat} (out : β → List MiriSegment)
    {step : β → MiriSegment → β}
    (h : ∀ done acc seg, Kept next done (out acc) →
      Kept next (done ++ [seg]) (out (step acc seg))) :
    ∀ (done segs : List MiriSegment) {acc : β}, Kept next done (out acc) →
      Kept next (done ++ segs) (out (segs.foldl step acc))
  | done, [], _, ha => by rw [List.append_nil]; exact ha
  | done, seg :: rest, acc, ha => by
    rw [List.append_cons]
    exact Kept.fold out h _ rest (h done acc seg ha)

private theorem Kept.map {next : Nat} {f : MiriSegment → MiriSegment}
    (h : ∀ seg, Kept next [seg] [f seg]) :
    ∀ segs, Kept next segs (segs.map f)
  | [] => .refl next []
  | seg :: rest => (h seg).append (Kept.map h rest)

/-- Each byte from `a` to `b` is in one of the segments. -/
private theorem tile_at {f : Nat → List MiriTagEntry} {x : Nat} :
    ∀ {segs : List MiriSegment} {a b : Nat}, Segments.Tiles f a segs b →
      a ≤ x → x < b → ∃ seg, seg ∈ segs ∧ seg.offset ≤ x ∧
        x < seg.offset + seg.size ∧ seg.entries = f x
  | [], _, _, h, h1, h2 =>
    absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.le_of_eq h.symm) h1))
      (Nat.lt_irrefl _)
  | seg :: _, a, _, h, h1, h2 => by
    cases Nat.lt_or_ge x (a + seg.size) with
    | inl hx =>
      exact ⟨seg, .head _, by rw [h.1]; exact h1, by rw [h.1]; exact hx,
        h.2.2.1 x h1 hx⟩
    | inr hx =>
      let ⟨seg', hm, hs⟩ := tile_at h.2.2.2 hx h2
      exact ⟨seg', .tail _ hm, hs⟩

/-- A split leaves every byte in a segment with the same entries. -/
private theorem Kept.split (next off size : Nat) (segs : List MiriSegment) :
    Kept next segs (miriSplitSegmentsAt off size segs) := by
  refine .fold id (fun _ _ seg h => h.append ?_) [] segs (.refl next [])
  intro tag x loc _ ⟨s, hm, h1, h2, e, he, hl⟩
  cases hm with
  | tail _ hm => cases hm
  | head =>
    have hpos : 0 < seg.size := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)
    have ht := Segments.Tiles.split (f := fun _ => seg.entries) off size
      (segs := [seg]) (acc := []) rfl True.intro
      ⟨rfl, hpos, fun _ _ _ => rfl, rfl⟩
    let ⟨s, hm, h1, h2, hs⟩ := tile_at ht.1 h1 h2
    exact ⟨loc, ⟨s, hm, h1, h2, e, by rw [hs]; exact he, hl⟩, .refl loc⟩

private theorem Kept.split_all (next : Nat) (spans : List MiriPreparedSpan)
    (segs : List MiriSegment) :
    Kept next segs (miriSplitSegmentsAll spans segs) :=
  Prune.foldl_inv (P := Kept next segs) (.refl next segs)
    fun _ sp _ h => h.trans (.split next sp.absOff sp.size _)

/-- One segment that gets other entries. -/
private theorem Kept.one {next : Nat} {seg : MiriSegment}
    {es : List MiriTagEntry}
    (h : ∀ tag e, tag < next → miriFindTagEntry? tag seg.entries = some e →
      ∃ e', miriFindTagEntry? tag es = some e' ∧ LocLater e.loc e'.loc) :
    Kept next [seg] [⟨seg.offset, seg.size, es⟩] := by
  intro tag x loc hn ⟨s, hm, h1, h2, e, he, hl⟩
  cases hm with
  | tail _ hm => cases hm
  | head =>
    let ⟨e', he', hl'⟩ := h tag e hn he
    rw [← hl]
    exact ⟨e'.loc, ⟨_, .head _, h1, h2, e', he', rfl⟩, hl'⟩

/-- One segment whose entries `f` changes, but not their tags. -/
private theorem Kept.entries {next : Nat} {seg : MiriSegment}
    {f : MiriTagEntry → MiriTagEntry} (tags : ∀ e, (f e).tag = e.tag)
    (h : ∀ e, miriFindTagEntry? e.tag seg.entries = some e →
      LocLater e.loc (f e).loc) :
    Kept next [seg] [⟨seg.offset, seg.size, seg.entries.map f⟩] :=
  .one fun tag e _ he => by
    have ht : e.tag = tag := (ReadTree.find_sound he).2
    have hf : miriFindTagEntry? tag (seg.entries.map f) =
        (miriFindTagEntry? tag seg.entries).map f :=
      Rename.foldl_map (s := Option.map f) (fun _ x => by
        rw [tags]
        cases Nat.beq x.tag tag <;> rfl) _ none
    exact ⟨f e, by rw [hf, he]; rfl, h e (by rw [ht]; exact he)⟩

/-! ## Accesses

An access that fails leaves a state too, and that one also keeps all records. So
the proofs need not know which accesses succeed. -/

/-- The state that an operation leaves, also if it fails. -/
private def stateOf {α : Type} : MiriTbResult α → α
  | .ok st => st
  | .err st _ => st

private theorem LocLater.access (tag : Nat) (loc : MiriLocState)
    (kind : MiriAccessKind) (rel : MiriRelatedness) (prot : Bool) :
    LocLater loc (stateOf (miriPerformLocAccess tag loc kind rel prot)) := by
  let ⟨perm, accessed, sifa⟩ := loc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases accessed with
    | false => cases h
    | true =>
      unfold miriPerformLocAccess
      dsimp only
      cases miriPerformPermAccess kind rel perm prot with
      | undefinedBehavior => rfl
      | impossibleProtectedReservedIM => rfl
      | transition perm' =>
        dsimp only
        cases prot && (true || !miriRelIsForeign rel) &&
          miriPermIsDisabled perm' <;> rfl
  · cases perm with
    | disabled =>
      cases kind <;> cases rel <;> cases prot <;> cases accessed <;> rfl
    | _ => cases h

/-- One segment in which one tag gets another state. -/
private theorem Kept.upsert {next : Nat} {seg : MiriSegment} {tag : Nat}
    {e : MiriTagEntry} {loc : MiriLocState}
    (he : miriFindTagEntry? tag seg.entries = some e)
    (h : LocLater e.loc loc) :
    Kept next [seg] [⟨seg.offset, seg.size,
      miriUpsertTagEntry ⟨tag, loc⟩ seg.entries⟩] := by
  have hs := ReadTree.find_sound (key := MiriTagEntry.tag) he
  have known : tag ∈ seg.entries.map MiriTagEntry.tag := by
    rw [← hs.2]
    exact ReadTree.tag_member hs.1
  rw [ReadTree.upsert ⟨tag, loc⟩ known]
  refine .entries (fun x => ?_) fun x hx => ?_
  · unfold ReadTree.update
    cases hb : Nat.beq x.tag tag with
    | true => exact (nat_eq_of_beq hb).symm
    | false => rfl
  · unfold ReadTree.update
    cases hb : Nat.beq x.tag tag with
    | true =>
      rw [nat_eq_of_beq hb, he] at hx
      cases hx
      exact h
    | false => exact .refl x.loc

private theorem Kept.events (next : Nat) (prot : List Nat)
    (kind : MiriAccessKind) (seg : MiriSegment)
    (events : List MiriTraversalEvent) :
    Kept next [seg]
      [stateOf (miriProcessSegmentEvents prot kind seg events)] := by
  refine Prune.foldl_inv (P := fun acc => Kept next [seg] [stateOf acc])
    (.refl next [seg]) fun acc ev _ ih => ?_
  cases acc with
  | err _ _ => exact ih
  | ok s =>
    dsimp only
    cases he : miriFindTagEntry? ev.tag s.entries with
    | none => exact ih
    | some e =>
      dsimp only
      have h := LocLater.access ev.tag e.loc kind ev.rel
        (miriNatListMem ev.tag prot)
      revert h
      cases miriPerformLocAccess ev.tag e.loc kind ev.rel
        (miriNatListMem ev.tag prot) <;> exact fun h => ih.trans (.upsert he h)

private theorem Kept.access (next : Nat) (tree : List MiriTopoNode)
    (prot : List Nat) (tag : Nat) (kind : MiriAccessKind)
    (mode : MiriVisitMode) (seg : MiriSegment) :
    Kept next [seg]
      [stateOf (miriPerformSegmentAccess tree prot tag kind mode seg)] := by
  unfold miriPerformSegmentAccess
  cases miriFindTopoNode? tag tree with
  | none => exact .refl next [seg]
  | some _ =>
    cases he : miriFindTagEntry? tag seg.entries with
    | none => exact .refl next [seg]
    | some e =>
      dsimp only
      have h := LocLater.access tag e.loc kind .localAccess
        (miriNatListMem tag prot)
      revert h
      cases miriPerformLocAccess tag e.loc kind .localAccess
        (miriNatListMem tag prot) with
      | err _ _ => exact fun h => .upsert he h
      | ok loc =>
        intro h
        dsimp only
        have h := (Kept.upsert (next := next) (loc := loc) he h).trans
          (.events next prot kind _
            ((miriTraverseSegmentEvents tree seg tag kind mode).drop 1))
        revert h
        cases miriProcessSegmentEvents prot kind _
          ((miriTraverseSegmentEvents tree seg tag kind mode).drop 1) with
        | err _ _ => exact id
        | ok _ => cases miriTreeHasMultipleRoots tree <;> exact id

/-- A tree that keeps all records of another one can take its place. -/
private theorem Later.replace {next : Nat} {st : MiriTbState}
    {frames : List MiriFrameProtectors} {t t' : MiriAllocTree}
    (h : miriFindAllocTree? t'.allocId st.allocTrees = some t)
    (hk : Kept next t.segments t'.segments) :
    Later next st ⟨frames, miriReplaceAllocTree t' st.allocTrees⟩ := by
  intro aid u hu
  cases hb : Nat.beq t'.allocId aid with
  | true =>
    have he := nat_eq_of_beq hb
    subst he
    rw [h] at hu
    cases hu
    exact ⟨t', Segments.find_replace_self rfl h, hk⟩
  | false =>
    exact ⟨u, (miriFindAllocTree?_miriReplaceAllocTree_ne aid t' _ hb).trans hu,
      Kept.refl next u.segments⟩

private theorem Later.of_eq {next : Nat} {st : MiriTbState}
    {r r' : MiriTbResult MiriTbState} (hr : r = r')
    (h : Later next st (stateOf r)) : Later next st (stateOf r') :=
  hr ▸ h

/-- What an access does after the last segment. -/
private theorem Later.accessed {next : Nat} {st st' : MiriTbState}
    {err : Option MiriTbError} {all : Bool} {err' : MiriTbError}
    (h : Later next st st') :
    Later next st (stateOf (match err with
      | some err => .err st' err
      | none => if all then .ok st' else .err st' err')) := by
  cases err with
  | some _ => exact h
  | none => cases all <;> exact h

/-- `Later.access`, but the access can fail. -/
private theorem Later.ranged (next : Nat) (st : MiriTbState) (aid : AllocId)
    (tag off size : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode) :
    Later next st
      (stateOf (miriPerformRangedAccess st aid tag off size kind mode)) := by
  unfold miriPerformRangedAccess
  cases hf : miriFindAllocTree? aid st.allocTrees with
  | none => exact .refl next st
  | some t =>
    dsimp only
    cases miriFindTopoNode? tag t.tree with
    | none => exact .refl next st
    | some _ =>
      refine .accessed (.replace hf ((Kept.split next off size _).trans
        (.fold (fun acc : List MiriSegment × Nat × Option MiriTbError => acc.1)
          (fun _ acc seg h => ?_) [] _ (.refl next []))))
      have skip := h.append (.refl next [seg])
      cases acc.2.2 with
      | some _ => exact skip
      | none =>
        cases miriSegmentOverlaps off size seg with
        | false => exact skip
        | true =>
          cases Nat.beq seg.offset (off + acc.2.1) with
          | false => exact skip
          | true =>
            have h := h.append (Kept.access next t.tree
              (miriProtectedTagsOnAlloc aid st.frames) tag kind mode seg)
            revert h
            cases miriPerformSegmentAccess t.tree _ tag kind mode seg <;>
              exact id

/-- An access keeps all records. -/
theorem Later.access {st st' : MiriTbState} {aid : AllocId}
    {tag off size : Nat} {kind : MiriAccessKind} {mode : MiriVisitMode}
    (next : Nat)
    (h : miriPerformRangedAccess st aid tag off size kind mode = .ok st') :
    Later next st st' :=
  .of_eq h (.ranged next st aid tag off size kind mode)

/-! ## Reborrows -/

/-- The accesses of a reborrow, which are through the parent of the new tag. -/
private theorem Later.parents (next : Nat) (aid : AllocId) (parent : Nat)
    (shared : Bool) :
    ∀ (spans : List MiriPreparedSpan) (st : MiriTbState), Later next st
      (stateOf (miriRunInsideParentAccesses st aid parent shared spans))
  | [], st => .refl next st
  | sp :: rest, st => by
    have ih := Later.parents next aid parent shared rest
    unfold miriRunInsideParentAccesses
    cases Nat.beq sp.size 0 with
    | true => exact ih st
    | false =>
      cases miriAssociatedAccess sp.perm with
      | none =>
        cases miriFindAllocTree? aid st.allocTrees with
        | none => exact .refl next st
        | some t =>
          dsimp only
          cases miriRangeIsCovered sp.absOff sp.size t.segments with
          | false => exact .refl next st
          | true => exact ih st
      | some kind =>
        dsimp only
        cases !miriKindIsRead kind && shared with
        | true => exact .refl next st
        | false =>
          have h := Later.ranged next st aid parent sp.absOff sp.size kind
            .visitChildrenOfAccessed
          revert h
          cases miriPerformRangedAccess st aid parent sp.absOff sp.size kind
            .visitChildrenOfAccessed with
          | err _ _ => exact id
          | ok st' => exact fun h => h.trans (ih st')

/-- Only the `sifa` of the ancestors changes, which is not part of a record. -/
private theorem Kept.weaken (next : Nat) (path : List Nat) (sifa : MiriSifa)
    (seg : MiriSegment) :
    Kept next [seg] [miriWeakenSegmentAncestors path sifa seg] := by
  refine .entries (fun e => ?_) fun e _ => ?_
  · cases miriNatListMem e.tag path <;> rfl
  · cases miriNatListMem e.tag path <;> exact .refl e.loc

/-- One segment that gets a state for a new tag. -/
private theorem Kept.snoc {next : Nat} {seg : MiriSegment} {e : MiriTagEntry}
    (fresh : next ≤ e.tag) :
    Kept next [seg] [⟨seg.offset, seg.size, seg.entries ++ [e]⟩] :=
  .one fun tag x hn hx => by
    have hne : Nat.beq e.tag tag = false := bool_eq_false_of_ne_true fun hb =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (nat_eq_of_beq hb ▸ fresh))
    refine ⟨x, ?_, .refl x.loc⟩
    rw [Prune.findEntry_snoc, hne]
    exact hx

/-- `Later.reborrow` for given spans, but the reborrow can fail. -/
private theorem Later.prepared {next new : Nat} (fresh : next ≤ new)
    (mem : MemoryState) (st : MiriTbState) (frame : Option Nat) (aid : AllocId)
    (parent : Nat) (spans : List MiriPreparedSpan) (outside : MiriLocState)
    (size : Nat) :
    Later next st (stateOf (miriReborrowPrepared mem st frame aid new parent
      spans outside size)) := by
  have hreg : Later next st (miriRegisterProtectorOpt st frame aid new) := by
    cases frame <;> exact .refl next st
  unfold miriReborrowPrepared
  cases miriCheckFrameOpt frame st.frames with
  | error _ => exact .refl next st
  | ok _ =>
    cases miriIsAllocLiveIn aid mem.allocations with
    | false => exact hreg
    | true =>
      cases miriFindAllocation aid mem.allocations with
      | none => exact hreg
      | some a =>
        cases miriFindAllocTree? aid st.allocTrees with
        | none => exact hreg
        | some t =>
          dsimp only
          cases miriFindTopoNode? new t.tree with
          | some _ => exact hreg
          | none =>
            cases miriFindTopoNode? parent t.tree with
            | none => exact hreg
            | some _ =>
              cases hr : miriRunInsideParentAccesses _ aid parent _ spans with
              | err _ _ =>
                exact hreg.trans (.of_eq hr (.parents next aid parent _ _ _))
              | ok st1 =>
                have h := hreg.trans
                  (.of_eq hr (.parents next aid parent _ _ _))
                dsimp only
                cases hf : miriFindAllocTree? aid st1.allocTrees with
                | none => exact h
                | some t1 =>
                  refine h.trans (.replace hf
                    ((Kept.split_all next spans _).trans
                      (.map (fun seg => ?_) _)))
                  exact (Kept.weaken next _ _ seg).trans (.snoc fresh)

/-- A new tag, whose number is not below `next`, keeps all records of others. -/
theorem Later.reborrow {mem : MemoryState} {st st' : MiriTbState}
    {frame : Option Nat} {aid : AllocId} {new parent tag : Nat}
    {kind : MiriRefKind} {isBox : Bool} {mode : MiriRetagMode}
    {writes : Bool} {facts : MiriTypeFacts} {off size next : Nat}
    (fresh : next ≤ new)
    (h : miriReborrowTagRanged mem st frame aid new parent kind isBox mode
      writes facts off size = .ok (st', tag)) :
    Later next st st' := by
  have hl : Later next st (stateOf (miriReborrowTagRanged mem st frame aid new
      parent kind isBox mode writes facts off size)).1 := by
    unfold miriReborrowTagRanged
    cases miriShouldRetag kind isBox mode facts with
    | false => exact .refl next st
    | true =>
      dsimp only
      cases miriModeMatchesProt mode (miriIsProtectedOpt frame) with
      | false => exact .refl next st
      | true =>
        cases miriNormalizeFreezeSpans size facts with
        | none => exact .refl next st
        | some spans =>
          dsimp only
          cases miriPrepareInsideSpans off new kind _ _ spans with
          | error _ => exact .refl next st
          | ok spans =>
            cases miriInitialOutsideLoc new _ _ with
            | error _ => exact .refl next st
            | ok outside =>
              dsimp only
              have h := Later.prepared fresh mem st frame aid parent
                (if Nat.beq size 0 then [] else spans) outside size
              revert h
              cases miriReborrowPrepared mem st frame aid new parent _ outside
                size <;> exact id
  rw [h] at hl
  exact hl

/-! ## Calls and allocations -/

/-- A call that begins keeps all records. -/
theorem Later.beginFrame {st st' : MiriTbState} {frame : Nat} (next : Nat)
    (h : miriBeginFrame st frame = .ok st') : Later next st st' := by
  refine .of_eq h ?_
  unfold miriBeginFrame
  cases miriFindFrame? frame st.frames <;> exact .refl next st

/-- What the release of a protector does after the last segment. -/
private theorem Later.released {next : Nat} {st st' : MiriTbState}
    {err : Option MiriTbError} (h : Later next st st') :
    Later next st (stateOf (match err with
      | none => .ok st'
      | some err => .err st' err)) := by
  cases err <;> exact h

/-- The release of a protector, which can access memory and can fail. -/
private theorem Later.release (next : Nat) (st : MiriTbState) (aid : AllocId)
    (tag : Nat) :
    Later next st (stateOf (miriReleaseOneProtector st aid tag)) := by
  unfold miriReleaseOneProtector
  cases hf : miriFindAllocTree? aid st.allocTrees with
  | none => exact .refl next st
  | some t =>
    dsimp only
    cases miriFindTopoNode? tag t.tree with
    | none => exact .refl next st
    | some _ =>
      refine .released (.replace hf
        (.fold (fun acc : List MiriSegment × Option MiriTbError => acc.1)
          (fun _ acc seg h => ?_) [] _ (.refl next [])))
      have skip := h.append (.refl next [seg])
      cases acc.2 with
      | some _ => exact skip
      | none =>
        cases miriFindTagEntry? tag seg.entries with
        | none => exact skip
        | some e =>
          dsimp only
          cases miriAssociatedAccess e.loc.perm with
          | none => exact skip
          | some kind =>
            dsimp only
            cases e.loc.accessed with
            | false => exact skip
            | true =>
              have h := h.append (Kept.access next t.tree
                (miriProtectedTagsOnAlloc aid st.frames) tag kind
                .skipChildrenOfAccessed seg)
              revert h
              cases miriPerformSegmentAccess t.tree _ tag kind
                .skipChildrenOfAccessed seg <;> exact id

private theorem Later.releases (next : Nat) (mem : MemoryState)
    (st : MiriTbState) (tags : List (AllocId × Nat)) :
    Later next st (stateOf (miriReleaseTagListForward mem st tags)) := by
  refine Prune.foldl_inv (P := fun acc => Later next st (stateOf acc))
    (.refl next st) fun acc pair _ ih => ?_
  cases acc with
  | err _ _ => exact ih
  | ok st1 =>
    cases miriFindAllocation pair.1 mem.allocations with
    | none => exact ih
    | some a =>
      dsimp only
      cases a.live with
      | false => exact ih
      | true => exact ih.trans (.release next st1 pair.1 pair.2)

/-- A call that ends keeps all records. -/
theorem Later.exitFrame {mem : MemoryState} {st st' : MiriTbState}
    {frame : Nat} (next : Nat)
    (h : miriExitCallFrame mem st frame = .ok st') : Later next st st' := by
  refine .of_eq h ?_
  unfold miriExitCallFrame
  cases miriFindFrame? frame st.frames with
  | none => exact .refl next st
  | some f =>
    have h := Later.releases next mem st f.protectedTags
    revert h
    dsimp only
    cases miriReleaseTagListForward mem st f.protectedTags <;> exact id

/-- The tree of a new allocation keeps all records of the others. -/
theorem Later.newTree {st : MiriTbState} {aid : AllocId} (root size next : Nat)
    (h : miriFindAllocTree? aid st.allocTrees = none) :
    Later next st (miriInitAllocTree st aid root size) := by
  intro other t ht
  refine ⟨t, ?_, Kept.refl next t.segments⟩
  dsimp only [miriInitAllocTree, miriUpsertAllocTree]
  rw [h]
  refine (SharedBorrow.fold_append _ none st.allocTrees _).trans ?_
  dsimp only [List.foldl]
  cases hb : Nat.beq aid other with
  | true => rw [nat_eq_of_beq hb, ht] at h; cases h
  | false => exact ht

/-! ## The machine -/

/-- `Later.access` for the machine. -/
theorem later_access {st st' : StateTb} {aid : Option AllocId}
    {tag : Option Nat} {off size : Nat} {kind : MiriAccessKind} (next : Nat)
    (h : tbAccessMem st aid tag off size kind = .ok st') :
    Later next st.tbState st'.tbState := by
  unfold tbAccessMem at h
  cases aid with
  | none => cases h; exact .refl next st.tbState
  | some aid =>
    cases tag with
    | none => cases h
    | some tag =>
      dsimp only at h
      cases hr : miriPerformRangedAccess st.tbState aid tag off size kind
          .visitChildrenOfAccessed with
      | err _ _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact .access next hr

/-- `Later.reborrow` for the machine, which counts its tags. -/
theorem later_reborrow {st st' : StateTb} {frame : Option Nat}
    {mode : MiriRetagMode} {writes : Bool} {kind : MiriRefKind} {isBox : Bool}
    {p : PtrVal} {from_ to : TbTagVal} {facts : MiriTypeFacts} {size : Nat}
    (h : tbReborrowOnePtr st frame mode writes kind isBox p from_ facts size =
      .ok (st', to)) :
    st.nextTag ≤ st'.nextTag ∧ Later st.nextTag st.tbState st'.tbState := by
  unfold tbReborrowOnePtr at h
  cases ha : p.allocId with
  | none =>
    rw [ha] at h
    cases h
    exact ⟨Nat.le_refl _, .refl _ _⟩
  | some aid =>
    rw [ha] at h
    dsimp only at h
    cases hp : tbExtractPtrTag? from_ with
    | none => rw [hp] at h; cases h
    | some parent =>
      rw [hp] at h
      dsimp only at h
      cases hr : miriReborrowTagRanged st.mem st.tbState frame aid st.nextTag
          parent kind isBox mode writes facts p.offsetBytes.toNat size with
      | err _ _ => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h
        cases h
        refine ⟨?_, .reborrow (Nat.le_refl _) hr⟩
        cases Nat.beq r.2 st.nextTag with
        | true => exact Nat.le_succ _
        | false => exact Nat.le_refl _

/-- If a run has used the tag `tag` for a byte that is not one of the `size`
bytes at `off`, then every later state shows it. -/
theorem used_beside {st st' : StateTb} {aid : AllocId} {t : MiriAllocTree}
    {next tag x off size : Nat} {loc : MiriLocState}
    (later : Later next st.tbState st'.tbState) (known : tag < next)
    (tree : miriFindAllocTree? aid st.tbState.allocTrees = some t)
    (state : StateAt t.segments tag x loc) (used : loc.accessed = true)
    (beside : x < off ∨ off + size ≤ x) :
    tbOnlyUsed st' aid off size tag = false := by
  let ⟨t', ht, hk⟩ := later aid t tree
  let ⟨loc', ⟨seg, hm, h1, h2, e, he, hl⟩, hl'⟩ := hk tag x loc known state
  unfold tbOnlyUsed
  rw [ht]
  refine bool_eq_false_of_ne_true fun hall => ?_
  have hs := Prune.all_mem hall hm
  rw [he] at hs
  dsimp only at hs
  rw [hl, hl'.1 used] at hs
  cases (bool_or_eq_true_iff _ _).mp hs with
  | inr hs => cases hs
  | inl hs =>
    have ho := (nat_ble_iff _ _).mp (bool_and_left hs)
    have hn := (nat_ble_iff _ _).mp (bool_and_right hs)
    cases beside with
    | inl hb =>
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (Nat.le_trans ho h1))
    | inr hb =>
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans hn hb))

/-- If a write has ended the reference with the tag `tag` at one of the `size`
bytes at `off`, then the caller cannot read them all through it in any later
state. So the end of a run sees that write (`tbReadOnlyKept`). -/
theorem ended_at {st st' : StateTb} {aid : AllocId} {t : MiriAllocTree}
    {next tag x off size : Nat} {loc : MiriLocState}
    (later : Later next st.tbState st'.tbState) (known : tag < next)
    (tree : miriFindAllocTree? aid st.tbState.allocTrees = some t)
    (state : StateAt t.segments tag x loc)
    (ended : miriPermIsDisabled loc.perm = true)
    (first : off ≤ x) (last : x < off + size) :
    tbReadable st' aid off size tag = false := by
  let ⟨t', ht, hk⟩ := later aid t tree
  let ⟨loc', ⟨seg, hm, h1, h2, e, he, hl⟩, hl'⟩ := hk tag x loc known state
  unfold tbReadable
  rw [ht]
  refine bool_eq_false_of_ne_true fun hall => ?_
  have hs := Prune.all_mem hall hm
  have ho : miriSegmentOverlaps off size seg = true := by
    refine Segments.overlaps_iff.mpr ⟨Nat.pos_of_ne_zero fun h => ?_,
      Nat.pos_of_ne_zero fun h => ?_, Nat.lt_of_le_of_lt h1 last,
      Nat.lt_of_le_of_lt first h2⟩
    · rw [h] at last
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le last first)
    · rw [h] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)
  rw [he, ho] at hs
  dsimp only at hs
  rw [hl, hl'.2 ended] at hs
  cases hs

private theorem entry_mem {tag : Nat} {es : List MiriTagEntry}
    {e : MiriTagEntry} (h : miriFindTagEntry? tag es = some e) :
    e ∈ es ∧ e.tag = tag := by
  have inv : ∀ e, miriFindTagEntry? tag es = some e → e ∈ es ∧ e.tag = tag := by
    refine Prune.foldl_inv
      (P := fun acc => ∀ e, acc = some e → e ∈ es ∧ e.tag = tag)
      (fun _ h => by cases h) fun acc e' hm ih e h => ?_
    cases hb : Nat.beq e'.tag tag with
    | false => rw [hb] at h; exact ih e h
    | true => rw [hb] at h; cases h; exact ⟨hm, nat_eq_of_beq hb⟩
  exact inv e h

/-- If a run has used the tag `other` for one of the `size` bytes at `off`, and
neither of `other` and `tag` was made from the other one, then the run did not
use these bytes only through `tag`, as every later state shows. So the end of a
run sees an access to the place of a mutable reference in memory that did not go
through the reference (`tbReadOnlyKept`). -/
theorem used_through_other {st st' : StateTb} {aid : AllocId}
    {t : MiriAllocTree} {next tag other x off size : Nat} {loc : MiriLocState}
    (later : Later next st.tbState st'.tbState) (known : other < next)
    (tree : miriFindAllocTree? aid st.tbState.allocTrees = some t)
    (state : StateAt t.segments other x loc) (used : loc.accessed = true)
    (apart : ∀ t', miriFindAllocTree? aid st'.tbState.allocTrees = some t' →
      miriNatListMem tag (miriAncestorPath t'.tree other) = false ∧
        miriNatListMem other (miriAncestorPath t'.tree tag) = false)
    (first : off ≤ x) (last : x < off + size) :
    tbOnlyThrough st' aid off size tag = false := by
  let ⟨t', ht, hk⟩ := later aid t tree
  let ⟨loc', ⟨seg, hm, h1, h2, e, he, hl⟩, hl'⟩ := hk other x loc known state
  let ⟨hmem, htag⟩ := entry_mem he
  unfold tbOnlyThrough
  rw [ht]
  refine bool_eq_false_of_ne_true fun hall => ?_
  have hs := Prune.all_mem hall hm
  have ho : miriSegmentOverlaps off size seg = true := by
    refine Segments.overlaps_iff.mpr ⟨Nat.pos_of_ne_zero fun h => ?_,
      Nat.pos_of_ne_zero fun h => ?_, Nat.lt_of_le_of_lt h1 last,
      Nat.lt_of_le_of_lt first h2⟩
    · rw [h] at last
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le last first)
    · rw [h] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)
  rw [ho] at hs
  have hs := Prune.all_mem hs hmem
  dsimp only at hs
  rw [hl, hl'.1 used, htag, (apart t' ht).1, (apart t' ht).2] at hs
  cases hs

end Anneal.MiriTreeBorrows

end
