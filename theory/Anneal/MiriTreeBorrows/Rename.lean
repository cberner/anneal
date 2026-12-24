-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Segments

public section

/-!
Renaming the tags of a borrow tree does not change what an operation does. So a
proof can use small numbers for the tags, and evaluate the operation with these.
-/

namespace Anneal.MiriTreeBorrows.Rename

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MiriTreeBorrows.Segments

/-- `r` maps different tags to different tags. -/
@[expose] def Injective (r : Nat → Nat) : Prop :=
  ∀ a b, Nat.beq (r a) (r b) = Nat.beq a b

@[expose] def node (r : Nat → Nat) (n : MiriTopoNode) : MiriTopoNode :=
  ⟨r n.tag, n.parent.map r, n.children.map r⟩

@[expose] def entry (r : Nat → Nat) (e : MiriTagEntry) : MiriTagEntry :=
  ⟨r e.tag, e.loc⟩

@[expose] def event (r : Nat → Nat) (e : MiriTraversalEvent) :
    MiriTraversalEvent :=
  ⟨r e.tag, e.rel⟩

variable {r : Nat → Nat}

theorem map_append {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (map_append f xs ys)

theorem foldl_map {α β γ δ : Type} {f : β → α → β} {g : δ → γ → δ}
    {s : β → δ} {t : α → γ} (h : ∀ b a, g (s b) (t a) = s (f b a)) :
    ∀ (xs : List α) (b : β), (xs.map t).foldl g (s b) = s (xs.foldl f b)
  | [], _ => rfl
  | x :: xs, b => by
    dsimp only [List.map, List.foldl]
    rw [h b x]
    exact foldl_map h xs (f b x)

private theorem ite_map {α β : Type} (f : α → β) (b : Bool) (x y : α) :
    f (if b then x else y) = if b then f x else f y := by
  cases b <;> rfl

theorem find (h : Injective r) (tag : Nat) (T : List MiriTopoNode) :
    miriFindTopoNode? (r tag) (T.map (node r)) =
      (miriFindTopoNode? tag T).map (node r) :=
  foldl_map (s := Option.map (node r)) (fun acc n => by
    have hb : Nat.beq (node r n).tag (r tag) = Nat.beq n.tag tag := h _ _
    rw [hb]
    cases Nat.beq n.tag tag <;> rfl) T none

theorem children (h : Injective r) (tag : Nat) (T : List MiriTopoNode) :
    miriChildrenOfTag (r tag) (T.map (node r)) =
      (miriChildrenOfTag tag T).map r := by
  unfold miriChildrenOfTag
  rw [find h]
  cases miriFindTopoNode? tag T <;> rfl

private theorem insert_nodes (h : Injective r) (parent new : Nat) :
    ∀ T : List MiriTopoNode,
      (T.map (node r)).map (fun n => if Nat.beq n.tag (r parent) then
          ({ tag := n.tag, parent := n.parent
             children := n.children ++ [r new] } : MiriTopoNode) else n) =
        (T.map (fun n => if Nat.beq n.tag parent then
          ({ tag := n.tag, parent := n.parent, children := n.children ++ [new] }
            : MiriTopoNode) else n)).map (node r)
  | [] => rfl
  | n :: T => by
    have hb : Nat.beq (node r n).tag (r parent) = Nat.beq n.tag parent := h _ _
    dsimp only [List.map]
    rw [insert_nodes h parent new T, hb]
    cases Nat.beq n.tag parent with
    | false => rfl
    | true =>
      refine congrArg (· :: _) ?_
      rw [ite_true_of rfl, ite_true_of rfl]
      unfold node
      rw [map_append]
      rfl

theorem insert (h : Injective r) (T : List MiriTopoNode) (parent new : Nat) :
    miriInsertChildTopo (T.map (node r)) (r parent) (r new) =
      (miriInsertChildTopo T parent new).map (node r) := by
  unfold miriInsertChildTopo
  rw [map_append]
  exact congrArg (· ++ _) (insert_nodes h parent new T)

theorem mem (h : Injective r) (x : Nat) (xs : List Nat) :
    miriNatListMem (r x) (xs.map r) = miriNatListMem x xs :=
  foldl_map (s := id) (fun acc y => by
    have hb := h x y
    rw [hb]
    rfl) xs false

theorem map_length {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (map_length f xs)

private theorem map_reverseAux {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs.map f).reverseAux (ys.map f) =
      (xs.reverseAux ys).map f
  | [], _ => rfl
  | x :: xs, ys => map_reverseAux f xs (x :: ys)

theorem map_reverse {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).reverse = xs.reverse.map f :=
  map_reverseAux f xs []

private theorem natFold_map {α β : Type} {s : α → β} {f : Nat → α → α}
    {g : Nat → β → β} (h : ∀ n a, g n (s a) = s (f n a)) (a : α) :
    ∀ n, natFold (s a) g n = s (natFold a f n)
  | 0 => rfl
  | n + 1 => (congrArg (g n) (natFold_map h a n)).trans (h n _)

/-- One step up from the last tag of a path. -/
@[expose] def climb (T : List MiriTopoNode) (acc : List Nat × Option Nat) :
    List Nat × Option Nat :=
  match acc.2 with
  | none => acc
  | some cur =>
    match miriFindTopoNode? cur T with
    | none => (cur :: acc.1, none)
    | some n => (cur :: acc.1, n.parent)

@[expose] def finish (pair : List Nat × Option Nat) : List Nat :=
  (match pair.2 with
    | none => pair.1
    | some rem => rem :: pair.1).reverse

theorem path_eq (T : List MiriTopoNode) (tag : Nat) :
    miriAncestorPath T tag =
      finish (natFold ([], some tag) (fun _ => climb T) T.length) := rfl

theorem path (h : Injective r) (T : List MiriTopoNode) (tag : Nat) :
    miriAncestorPath (T.map (node r)) (r tag) =
      (miriAncestorPath T tag).map r := by
  rw [path_eq, path_eq, map_length]
  have hs := natFold_map (f := fun _ => climb T)
    (g := fun _ => climb (T.map (node r)))
    (s := fun p : List Nat × Option Nat => (p.1.map r, p.2.map r))
    (fun _ p => by
      let ⟨xs, o⟩ := p
      cases o with
      | none => rfl
      | some cur =>
        dsimp only [climb, Option.map]
        rw [find h]
        cases miriFindTopoNode? cur T <;> rfl) ([], some tag) T.length
  have hs' : natFold ([], some (r tag)) (fun _ => climb (T.map (node r)))
      T.length = _ := hs
  rw [hs']
  unfold finish
  let ⟨xs, o⟩ := natFold ([], some tag) (fun _ => climb T) T.length
  cases o with
  | none => exact map_reverse r xs
  | some x => exact map_reverse r (x :: xs)

theorem filterOut (h : Injective r) (skip : Option Nat) (xs : List Nat) :
    filterOutOpt (skip.map r) (xs.map r) = (filterOutOpt skip xs).map r :=
  foldl_map (s := List.map r) (fun acc x => by
    cases skip with
    | none => exact (map_append r acc [x]).symm
    | some s =>
      have hb := h x s
      dsimp only [Option.map]
      rw [hb]
      cases Nat.beq x s with
      | true => rfl
      | false => exact (map_append r acc [x]).symm) xs []

theorem foreignRoots (h : Injective r) (T : List MiriTopoNode)
    (path : List Nat) (mode : MiriVisitMode) :
    miriInitialForeignRoots (T.map (node r)) (path.map r) mode =
      (miriInitialForeignRoots T path mode).map r :=
  congrArg Prod.fst (foldl_map
    (s := fun t : List Nat × Option Nat × Bool =>
      (t.1.map r, t.2.1.map r, t.2.2))
    (fun st cur => by
      let ⟨xs, last, first⟩ := st
      dsimp only
      rw [children h, map_reverse, filterOut h]
      cases (!first) || miriIsVisitChildren mode with
      | true =>
        rw [ite_true_of rfl, ite_true_of rfl, map_append]
        rfl
      | false =>
        rw [ite_false_of (fun h => nomatch h),
          ite_false_of (fun h => nomatch h), map_append]
        rfl) path ([], none, true))

theorem skipped (E : List MiriTagEntry) (kind : MiriAccessKind)
    (o n o' n' : Nat) :
    miriSkippedForeignNodes ⟨o', n', E.map (entry r)⟩ kind =
      (miriSkippedForeignNodes ⟨o, n, E⟩ kind).map r :=
  foldl_map (s := List.map r) (fun acc e => by
    have hl : miriSkipIfKnownNoop (entry r e).loc kind .foreignAccess =
        miriSkipIfKnownNoop e.loc kind .foreignAccess := rfl
    rw [hl]
    cases miriSkipIfKnownNoop e.loc kind .foreignAccess with
    | true => exact (map_append r acc [e.tag]).symm
    | false => rfl) E []

/-- One level of the postorder walk, with `walk` for the levels below. -/
@[expose] def visit (T : List MiriTopoNode) (skip : List Nat)
    (walk : Nat → List MiriTraversalEvent) (tag : Nat) :
    List MiriTraversalEvent :=
  if miriNatListMem tag skip then []
  else (miriChildrenOfTag tag T).reverse.foldl
      (fun acc c => acc ++ walk c) [] ++
    [{ tag := tag, rel := .foreignAccess }]

theorem postorder_eq (T : List MiriTopoNode) (skip : List Nat)
    (root : Nat) : miriForeignPostorder T skip root =
      natFold (fun _ => []) (fun _ => visit T skip) T.length root := rfl

private theorem visit_map (h : Injective r) (T : List MiriTopoNode)
    (skip : List Nat) {walk walk' : Nat → List MiriTraversalEvent}
    (hw : ∀ tag, walk' (r tag) = (walk tag).map (event r)) (tag : Nat) :
    visit (T.map (node r)) (skip.map r) walk' (r tag) =
      (visit T skip walk tag).map (event r) := by
  unfold visit
  rw [mem h, children h, map_reverse]
  have hf := foldl_map (s := List.map (event r)) (t := r)
    (f := fun acc c => acc ++ walk c) (g := fun acc c => acc ++ walk' c)
    (fun acc c => by rw [hw, map_append])
    (miriChildrenOfTag tag T).reverse []
  have hf' : ((miriChildrenOfTag tag T).reverse.map r).foldl
      (fun acc c => acc ++ walk' c) [] = _ := hf
  rw [hf']
  cases miriNatListMem tag skip with
  | true => rfl
  | false =>
    rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h),
      map_append]
    rfl

private theorem visit_fold_map (h : Injective r) (T : List MiriTopoNode)
    (skip : List Nat) : ∀ (n tag : Nat),
    natFold (fun _ => []) (fun _ => visit (T.map (node r)) (skip.map r)) n
        (r tag) =
      (natFold (fun _ => []) (fun _ => visit T skip) n tag).map (event r)
  | 0, _ => rfl
  | n + 1, tag => visit_map h T skip (visit_fold_map h T skip n) tag

theorem postorder (h : Injective r) (T : List MiriTopoNode) (skip : List Nat)
    (root : Nat) :
    miriForeignPostorder (T.map (node r)) (skip.map r) (r root) =
      (miriForeignPostorder T skip root).map (event r) := by
  rw [postorder_eq, postorder_eq, map_length]
  exact visit_fold_map h T skip T.length root

private theorem map_map_event (path : List Nat) :
    (path.map r).map (fun idx =>
        ({ tag := idx, rel := .localAccess } : MiriTraversalEvent)) =
      (path.map (fun idx =>
        ({ tag := idx, rel := .localAccess } : MiriTraversalEvent))).map
          (event r) := by
  induction path with
  | nil => rfl
  | cons x xs ih => exact congrArg (_ :: ·) ih

theorem traverse (h : Injective r) (T : List MiriTopoNode)
    (E : List MiriTagEntry) (o n o' n' tag : Nat) (kind : MiriAccessKind)
    (mode : MiriVisitMode) :
    miriTraverseSegmentEvents (T.map (node r)) ⟨o', n', E.map (entry r)⟩
        (r tag) kind mode =
      (miriTraverseSegmentEvents T ⟨o, n, E⟩ tag kind mode).map (event r) := by
  unfold miriTraverseSegmentEvents
  dsimp only
  rw [path h, foreignRoots h, skipped E kind o n, map_append, map_map_event]
  have hf := foldl_map (s := List.map (event r)) (t := r)
    (f := fun acc x =>
      acc ++ miriForeignPostorder T (miriSkippedForeignNodes ⟨o, n, E⟩ kind) x)
    (g := fun acc x => acc ++ miriForeignPostorder (T.map (node r))
      ((miriSkippedForeignNodes ⟨o, n, E⟩ kind).map r) x)
    (fun acc x => by rw [postorder h, map_append])
    (miriInitialForeignRoots T (miriAncestorPath T tag) mode) []
  have hf' : ((miriInitialForeignRoots T (miriAncestorPath T tag) mode).map
      r).foldl (fun acc x => acc ++ miriForeignPostorder (T.map (node r))
        ((miriSkippedForeignNodes ⟨o, n, E⟩ kind).map r) x) [] = _ := hf
  rw [hf']

theorem findEntry (h : Injective r) (tag : Nat) (E : List MiriTagEntry) :
    miriFindTagEntry? (r tag) (E.map (entry r)) =
      (miriFindTagEntry? tag E).map (entry r) :=
  foldl_map (s := Option.map (entry r)) (fun acc e => by
    have hb : Nat.beq (entry r e).tag (r tag) = Nat.beq e.tag tag := h _ _
    rw [hb]
    cases Nat.beq e.tag tag <;> rfl) E none

theorem upsert (h : Injective r) (e : MiriTagEntry) (E : List MiriTagEntry) :
    miriUpsertTagEntry (entry r e) (E.map (entry r)) =
      (miriUpsertTagEntry e E).map (entry r) := by
  unfold miriUpsertTagEntry
  have hf := foldl_map
    (s := fun p : Bool × List MiriTagEntry => (p.1, p.2.map (entry r)))
    (t := entry r)
    (f := fun acc x => if Nat.beq x.tag e.tag then (true, acc.2 ++ [e])
      else (acc.1, acc.2 ++ [x]))
    (g := fun acc x => if Nat.beq x.tag (entry r e).tag then
      (true, acc.2 ++ [entry r e]) else (acc.1, acc.2 ++ [x]))
    (fun acc x => by
      have hb : Nat.beq (entry r x).tag (entry r e).tag =
        Nat.beq x.tag e.tag := h _ _
      rw [hb]
      cases Nat.beq x.tag e.tag with
      | true =>
        exact congrArg (Prod.mk true) (map_append (entry r) acc.2 [e]).symm
      | false =>
        exact congrArg (Prod.mk acc.1) (map_append (entry r) acc.2 [x]).symm)
    E (false, [])
  dsimp only at hf
  dsimp only
  have hf' : (E.map (entry r)).foldl (fun acc x =>
      if Nat.beq x.tag (entry r e).tag then (true, acc.2 ++ [entry r e])
      else (acc.1, acc.2 ++ [x])) (false, []) = _ := hf
  rw [hf']
  cases (E.foldl (fun acc x => if Nat.beq x.tag e.tag then (true, acc.2 ++ [e])
      else (acc.1, acc.2 ++ [x])) (false, [])).1 with
  | true => rfl
  | false =>
    rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h),
      map_append]
    rfl

theorem multipleRoots (T : List MiriTopoNode) :
    miriTreeHasMultipleRoots (T.map (node r)) = miriTreeHasMultipleRoots T := by
  unfold miriTreeHasMultipleRoots
  refine congrArg (Nat.blt 1) ?_
  exact foldl_map (s := id) (fun acc n => by
    unfold node
    cases n.parent <;> rfl) T 0

theorem locAccess (tag tag' : Nat) (st st' : MiriLocState)
    (kind : MiriAccessKind) (rel : MiriRelatedness) (prot : Bool)
    (h : miriPerformLocAccess tag st kind rel prot = .ok st') :
    miriPerformLocAccess tag' st kind rel prot = .ok st' := by
  unfold miriPerformLocAccess at h
  unfold miriPerformLocAccess
  dsimp only at h
  dsimp only
  cases hp : miriPerformPermAccess kind rel st.perm prot with
  | undefinedBehavior => rw [hp] at h; cases h
  | impossibleProtectedReservedIM => rw [hp] at h; cases h
  | transition next =>
    rw [hp] at h
    dsimp only at h
    dsimp only
    cases hd : (prot && (st.accessed || !miriRelIsForeign rel) &&
        miriPermIsDisabled next) with
    | true => rw [hd] at h; cases h
    | false => rw [hd] at h; exact h

/-- One event of an access. -/
@[expose] def process (P : List Nat) (kind : MiriAccessKind)
    (acc : MiriTbResult MiriSegment) (ev : MiriTraversalEvent) :
    MiriTbResult MiriSegment :=
  match acc with
  | .err seg err => .err seg err
  | .ok seg =>
    match miriFindTagEntry? ev.tag seg.entries with
    | none => .err seg (.missingTag ev.tag)
    | some e =>
      match miriPerformLocAccess ev.tag e.loc kind ev.rel
          (miriNatListMem ev.tag P) with
      | .ok loc => .ok { seg with
          entries := miriUpsertTagEntry { tag := ev.tag, loc := loc }
            seg.entries }
      | .err loc err => .err { seg with
          entries := miriUpsertTagEntry { tag := ev.tag, loc := loc }
            seg.entries }
            err

theorem process_err (P : List Nat) (kind : MiriAccessKind)
    (seg : MiriSegment) (err : MiriTbError) :
    ∀ evs : List MiriTraversalEvent,
      evs.foldl (process P kind) (.err seg err) = .err seg err
  | [] => rfl
  | _ :: evs => process_err P kind seg err evs

private theorem process_one (h : Injective r) (P : List Nat)
    (kind : MiriAccessKind) (ev : MiriTraversalEvent) (o n o' n' : Nat)
    (E : List MiriTagEntry) (seg : MiriSegment)
    (he : process P kind (.ok ⟨o, n, E⟩) ev = .ok seg) :
    process (P.map r) kind (.ok ⟨o', n', E.map (entry r)⟩) (event r ev) =
      .ok ⟨o', n', seg.entries.map (entry r)⟩ := by
  unfold process at he
  unfold process
  dsimp only at he
  dsimp only
  have hfind : miriFindTagEntry? (event r ev).tag (E.map (entry r)) =
    (miriFindTagEntry? ev.tag E).map (entry r) := findEntry h _ _
  have hmem : miriNatListMem (event r ev).tag (P.map r) =
    miriNatListMem ev.tag P := mem h _ _
  rw [hfind, hmem]
  cases hf : miriFindTagEntry? ev.tag E with
  | none => rw [hf] at he; cases he
  | some e =>
    rw [hf] at he
    dsimp only [Option.map] at he
    dsimp only [Option.map]
    cases ha : miriPerformLocAccess ev.tag e.loc kind ev.rel
        (miriNatListMem ev.tag P) with
    | err loc err => rw [ha] at he; cases he
    | ok loc =>
      rw [ha] at he
      have ha' : miriPerformLocAccess (event r ev).tag (entry r e).loc kind
          (event r ev).rel (miriNatListMem ev.tag P) = .ok loc :=
        locAccess _ _ _ _ _ _ _ ha
      have hu : miriUpsertTagEntry { tag := (event r ev).tag, loc := loc }
        (E.map (entry r)) = _ := upsert h ⟨ev.tag, loc⟩ E
      rw [ha']
      dsimp only at he
      dsimp only
      rw [hu]
      cases he
      rfl

private theorem process_map (h : Injective r) (P : List Nat)
    (kind : MiriAccessKind) :
    ∀ (evs : List MiriTraversalEvent) (o n o' n' : Nat)
      (E : List MiriTagEntry) (seg : MiriSegment),
      evs.foldl (process P kind) (.ok ⟨o, n, E⟩) = .ok seg →
      (evs.map (event r)).foldl (process (P.map r) kind)
        (.ok ⟨o', n', E.map (entry r)⟩) =
          .ok ⟨o', n', seg.entries.map (entry r)⟩
  | [], _, _, _, _, _, _, he => by cases he; rfl
  | ev :: evs, o, n, o', n', E, seg, he => by
    dsimp only [List.map, List.foldl] at he
    dsimp only [List.map, List.foldl]
    cases hs : process P kind (.ok ⟨o, n, E⟩) ev with
    | err seg' err =>
      rw [hs, process_err] at he
      cases he
    | ok seg' =>
      rw [hs] at he
      rw [process_one h P kind ev o n o' n' E seg' hs]
      exact process_map h P kind evs seg'.offset seg'.size o' n' seg'.entries
        seg he

theorem segment_eq (T : List MiriTopoNode) (P : List Nat) (tag : Nat)
    (kind : MiriAccessKind) (mode : MiriVisitMode) (seg : MiriSegment) :
    miriPerformSegmentAccess T P tag kind mode seg =
      match miriFindTopoNode? tag T, miriFindTagEntry? tag seg.entries with
      | none, _ | _, none => .err seg (.missingTag tag)
      | some _, some e =>
        match miriPerformLocAccess tag e.loc kind .localAccess
            (miriNatListMem tag P) with
        | .err loc err => .err { seg with
            entries :=
              miriUpsertTagEntry { tag := tag, loc := loc } seg.entries }
              err
        | .ok loc =>
          match ((miriTraverseSegmentEvents T seg tag kind mode).drop 1).foldl
              (process P kind) (.ok ⟨seg.offset, seg.size,
                miriUpsertTagEntry ⟨tag, loc⟩ seg.entries⟩) with
          | .err seg' err => .err seg' err
          | .ok seg' =>
            if miriTreeHasMultipleRoots T then .err seg' (.multipleRoots tag)
            else .ok seg' := rfl

theorem map_drop {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).drop n = (xs.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => map_drop f n xs

/-- An access does the same to a renamed tree, in any segment. -/
theorem access (h : Injective r) {T : List MiriTopoNode} {P : List Nat}
    {tag o n : Nat} {kind : MiriAccessKind} {mode : MiriVisitMode}
    {E : List MiriTagEntry} {seg : MiriSegment}
    (he : miriPerformSegmentAccess T P tag kind mode ⟨o, n, E⟩ = .ok seg)
    (o' n' : Nat) :
    miriPerformSegmentAccess (T.map (node r)) (P.map r) (r tag) kind mode
        ⟨o', n', E.map (entry r)⟩ =
      .ok ⟨o', n', seg.entries.map (entry r)⟩ := by
  rw [segment_eq] at he
  rw [segment_eq]
  dsimp only at he
  dsimp only
  rw [find h, findEntry h, mem h, traverse h T E o n, map_drop, multipleRoots]
  cases hT : miriFindTopoNode? tag T with
  | none => rw [hT] at he; cases he
  | some t =>
    cases hE : miriFindTagEntry? tag E with
    | none => rw [hT, hE] at he; cases he
    | some e =>
      rw [hT, hE] at he
      dsimp only [Option.map] at he
      dsimp only [Option.map]
      cases ha : miriPerformLocAccess tag e.loc kind .localAccess
          (miriNatListMem tag P) with
      | err loc err => rw [ha] at he; cases he
      | ok loc =>
        rw [ha] at he
        have ha' : miriPerformLocAccess (r tag) (entry r e).loc kind
            .localAccess (miriNatListMem tag P) = .ok loc :=
          locAccess _ _ _ _ _ _ _ ha
        have hu : miriUpsertTagEntry { tag := r tag, loc := loc }
          (E.map (entry r)) = _ := upsert h ⟨tag, loc⟩ E
        rw [ha']
        dsimp only at he
        dsimp only
        rw [hu]
        cases hp : ((miriTraverseSegmentEvents T ⟨o, n, E⟩ tag kind
            mode).drop 1).foldl (process P kind) (.ok ⟨o, n,
              miriUpsertTagEntry { tag := tag, loc := loc } E⟩) with
        | err seg' err => rw [hp] at he; cases he
        | ok seg' =>
          rw [hp] at he
          rw [process_map h P kind _ _ _ o' n' _ _ hp]
          dsimp only at he
          dsimp only
          cases hm : miriTreeHasMultipleRoots T with
          | true => rw [hm] at he; cases he
          | false => rw [hm] at he; cases he; rfl

theorem release (h : Injective r) {T : List MiriTopoNode} {P : List Nat}
    {tag o n : Nat} {E : List MiriTagEntry} {seg : MiriSegment}
    (he : releaseSegment T P tag ⟨o, n, E⟩ = .ok seg) (o' n' : Nat) :
    releaseSegment (T.map (node r)) (P.map r) (r tag)
        ⟨o', n', E.map (entry r)⟩ =
      .ok ⟨o', n', seg.entries.map (entry r)⟩ := by
  unfold releaseSegment at he
  unfold releaseSegment
  dsimp only at he
  dsimp only
  rw [findEntry h]
  cases hE : miriFindTagEntry? tag E with
  | none => rw [hE] at he; cases he
  | some e =>
    rw [hE] at he
    dsimp only [Option.map, entry] at he
    dsimp only [Option.map, entry]
    cases hk : miriAssociatedAccess e.loc.perm with
    | none => rw [hk] at he; cases he; rfl
    | some kind =>
      rw [hk] at he
      dsimp only at he
      dsimp only
      cases ha : e.loc.accessed with
      | false => rw [ha] at he; cases he; rfl
      | true =>
        rw [ha] at he
        exact access h he o' n'

theorem reborrow (h : Injective r) (T : List MiriTopoNode) (parent new : Nat)
    (sifa : MiriSifa) (loc : MiriLocState) (E : List MiriTagEntry) :
    reborrowed (T.map (node r)) (r parent) (r new) sifa loc (E.map (entry r)) =
      (reborrowed T parent new sifa loc E).map (entry r) := by
  unfold reborrowed
  rw [map_append, path h]
  refine congrArg (· ++ [_]) ?_
  induction E with
  | nil => rfl
  | cons e E ih =>
    dsimp only [List.map] at ih
    dsimp only [List.map]
    rw [ih]
    refine congrArg (· :: _) ?_
    have hm : miriNatListMem (entry r e).tag ((miriAncestorPath T parent).map
      r) = miriNatListMem e.tag (miriAncestorPath T parent) := mem h _ _
    rw [hm]
    cases miriNatListMem e.tag (miriAncestorPath T parent) <;> rfl

end Anneal.MiriTreeBorrows.Rename

end
