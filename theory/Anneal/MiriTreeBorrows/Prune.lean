-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Rename

public section

/-!
Tags that the rest of a function does not use, and that no frame protects, do
not change what an operation does to the others. A borrow tree keeps them, so
the tree of a variable that a loop borrows grows with every iteration. A proof
can leave them out.
-/

namespace Anneal.MiriTreeBorrows.Prune

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MiriTreeBorrows.Segments Anneal.MiriTreeBorrows.Rename

/-! ## The tags that `k` keeps -/

@[expose] def cut (k : Nat → Bool) (n : MiriTopoNode) : MiriTopoNode :=
  ⟨n.tag, n.parent, n.children.filter k⟩

@[expose] def nodes (k : Nat → Bool) : List MiriTopoNode → List MiriTopoNode
  | [] => []
  | n :: A => if k n.tag then cut k n :: nodes k A else nodes k A

@[expose] def entries (k : Nat → Bool) (G : List MiriTagEntry) :
    List MiriTagEntry :=
  G.filter fun e => k e.tag

/-- The nodes of the tree `A` that `k` leaves out come with all of their
descendants, and the root is not one of them. -/
structure Junk (k : Nat → Bool) (A : List MiriTopoNode) : Prop where
  parent : ∀ n, n ∈ A → k n.tag = true → ∀ p, n.parent = some p → k p = true
  children : ∀ n, n ∈ A → k n.tag = false → ∀ c, c ∈ n.children → k c = false
  root : ∀ n, n ∈ A → k n.tag = false → n.parent ≠ none

/-- Every child in the tree `A` that `k` leaves out has a state. -/
@[expose] def Stated (k : Nat → Bool) (A : List MiriTopoNode)
    (G : List MiriTagEntry) : Prop :=
  ∀ n, n ∈ A → ∀ c, c ∈ n.children → k c = false →
    (miriFindTagEntry? c G).isSome = true

variable {k : Nat → Bool}

/-! ## Lists -/

theorem filter_true {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : p x = true) : (x :: xs).filter p = x :: xs.filter p := by
  change (match p x with
    | true => x :: xs.filter p
    | false => xs.filter p) = _
  rw [h]

theorem filter_false {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : p x = false) : (x :: xs).filter p = xs.filter p := by
  change (match p x with
    | true => x :: xs.filter p
    | false => xs.filter p) = _
  rw [h]

theorem filter_append {α : Type} (p : α → Bool) :
    ∀ xs ys : List α, (xs ++ ys).filter p = xs.filter p ++ ys.filter p
  | [], _ => rfl
  | x :: xs, ys => by
    have ih := filter_append p xs ys
    cases h : p x with
    | true =>
      rw [filter_true h]
      exact (filter_true h).trans (congrArg (x :: ·) ih)
    | false =>
      rw [filter_false h]
      exact (filter_false h).trans ih

theorem filter_reverseAux {α : Type} (p : α → Bool) :
    ∀ xs ys : List α, (xs.reverseAux ys).filter p =
      (xs.filter p).reverseAux (ys.filter p)
  | [], _ => rfl
  | x :: xs, ys => by
    have ih := filter_reverseAux p xs (x :: ys)
    cases h : p x with
    | true =>
      rw [filter_true h] at ih
      rw [filter_true h]
      exact ih
    | false =>
      rw [filter_false h] at ih
      rw [filter_false h]
      exact ih

theorem filter_reverse {α : Type} (p : α → Bool) (xs : List α) :
    xs.reverse.filter p = (xs.filter p).reverse :=
  filter_reverseAux p xs []

theorem mem_filter {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | y :: ys, h => by
    cases hy : p y with
    | true =>
      rw [filter_true hy] at h
      cases h with
      | head => exact ⟨.head _, hy⟩
      | tail _ h => exact ⟨.tail _ (mem_filter h).1, (mem_filter h).2⟩
    | false =>
      rw [filter_false hy] at h
      exact ⟨.tail _ (mem_filter h).1, (mem_filter h).2⟩

/-- A fold over the elements that `p` keeps, if the others do not change what
`s` sees. -/
theorem foldl_filter {α β γ : Type} {p : α → Bool} {f : β → α → β}
    {g : γ → α → γ} {s : β → γ} :
    ∀ {xs : List α} {b : β},
      (∀ b a, a ∈ xs → p a = true → g (s b) a = s (f b a)) →
      (∀ b a, a ∈ xs → p a = false → s (f b a) = s b) →
      (xs.filter p).foldl g (s b) = s (xs.foldl f b)
  | [], _, _, _ => rfl
  | x :: xs, b, h1, h0 => by
    have ih := foldl_filter (xs := xs) (b := f b x)
      (fun b a h => h1 b a (.tail _ h)) (fun b a h => h0 b a (.tail _ h))
    cases hx : p x with
    | true =>
      rw [filter_true hx, List.foldl_cons, List.foldl_cons,
        h1 b x (.head _) hx]
      exact ih
    | false =>
      rw [filter_false hx, List.foldl_cons, ← h0 b x (.head _) hx]
      exact ih

theorem foldl_nodes {β γ : Type} {f : β → MiriTopoNode → β}
    {g : γ → MiriTopoNode → γ} {s : β → γ} :
    ∀ {A : List MiriTopoNode} {b : β},
      (∀ b n, n ∈ A → k n.tag = true → g (s b) (cut k n) = s (f b n)) →
      (∀ b n, n ∈ A → k n.tag = false → s (f b n) = s b) →
      (nodes k A).foldl g (s b) = s (A.foldl f b)
  | [], _, _, _ => rfl
  | n :: A, b, h1, h0 => by
    have ih := foldl_nodes (A := A) (b := f b n)
      (fun b a h => h1 b a (.tail _ h)) (fun b a h => h0 b a (.tail _ h))
    unfold nodes
    cases hn : k n.tag with
    | true =>
      rw [ite_true_of rfl, List.foldl_cons, List.foldl_cons,
        h1 b n (.head _) hn]
      exact ih
    | false =>
      rw [ite_false_of (fun h => nomatch h), List.foldl_cons,
        ← h0 b n (.head _) hn]
      exact ih

private theorem ne_of_kept {x y : Nat} (hx : k x = true) (hy : k y = false) :
    Nat.beq y x = false :=
  bool_eq_false_of_ne_true fun h => by
    rw [nat_eq_of_beq h, hx] at hy
    cases hy

theorem mem_list {x : Nat} (hx : k x = true) (xs : List Nat) :
    miriNatListMem x (xs.filter k) = miriNatListMem x xs :=
  foldl_filter (s := id) (fun _ _ _ _ => rfl) fun b y _ hy => by
    have h : Nat.beq x y = false := bool_eq_false_of_ne_true fun h => by
      rw [← nat_eq_of_beq h, hx] at hy
      cases hy
    change (b || Nat.beq x y) = b
    rw [h, Bool.or_false]

/-! ## Trees -/

theorem find {x : Nat} (hx : k x = true) (A : List MiriTopoNode) :
    miriFindTopoNode? x (nodes k A) = (miriFindTopoNode? x A).map (cut k) :=
  foldl_nodes (s := Option.map (cut k)) (b := none)
    (fun acc n _ _ => by
      have h : Nat.beq (cut k n).tag x = Nat.beq n.tag x := rfl
      rw [h]
      cases Nat.beq n.tag x <;> rfl)
    (fun acc n _ hn => by rw [ne_of_kept hx hn]; rfl)

theorem children {x : Nat} (hx : k x = true) (A : List MiriTopoNode) :
    miriChildrenOfTag x (nodes k A) = (miriChildrenOfTag x A).filter k := by
  unfold miriChildrenOfTag
  rw [find hx]
  cases miriFindTopoNode? x A <;> rfl

private theorem find_mem_acc {x : Nat} {n : MiriTopoNode} :
    ∀ {A : List MiriTopoNode} {acc : Option MiriTopoNode},
      A.foldl (fun acc n => if Nat.beq n.tag x then some n else acc) acc =
        some n →
      acc = some n ∨ n ∈ A ∧ n.tag = x
  | [], _, h => .inl h
  | m :: A, acc, h => by
    rw [List.foldl_cons] at h
    cases find_mem_acc h with
    | inr h => exact .inr ⟨.tail _ h.1, h.2⟩
    | inl h =>
      cases hm : Nat.beq m.tag x with
      | true => rw [hm] at h; cases h; exact .inr ⟨.head _, nat_eq_of_beq hm⟩
      | false => rw [hm] at h; exact .inl h

/-- What `miriFindTopoNode?` finds is in the tree. -/
theorem find_mem {x : Nat} {n : MiriTopoNode} {A : List MiriTopoNode}
    (h : miriFindTopoNode? x A = some n) : n ∈ A ∧ n.tag = x := by
  cases find_mem_acc h with
  | inl h => cases h
  | inr h => exact h

/-- The children of a tag are those of a node. -/
theorem children_mem {x c : Nat} {A : List MiriTopoNode}
    (h : c ∈ miriChildrenOfTag x A) :
    ∃ n, n ∈ A ∧ n.tag = x ∧ c ∈ n.children := by
  unfold miriChildrenOfTag at h
  cases hf : miriFindTopoNode? x A with
  | none => rw [hf] at h; cases h
  | some n =>
    rw [hf] at h
    exact ⟨n, (find_mem hf).1, (find_mem hf).2, h⟩

/-- The path up from a tag, in at most `m` steps. -/
@[expose] def climbs (T : List MiriTopoNode) (x m : Nat) :
    List Nat × Option Nat :=
  natFold ([], some x) (fun _ => climb T) m

theorem climbs_keep {A : List MiriTopoNode} (h : Junk k A) {x : Nat}
    (hx : k x = true) : ∀ m, climbs (nodes k A) x m = climbs A x m ∧
      (∀ y, y ∈ (climbs A x m).1 → k y = true) ∧
      ∀ y, (climbs A x m).2 = some y → k y = true
  | 0 => ⟨rfl, (fun _ h => nomatch h), fun y hy => by cases hy; exact hx⟩
  | m + 1 => by
    let ⟨h1, h2, h3⟩ := climbs_keep h hx m
    have hs : ∀ T, climbs T x (m + 1) = climb T (climbs T x m) := fun _ => rfl
    rw [hs, hs, h1]
    cases hc : climbs A x m with
    | mk xs o =>
      rw [hc] at h2 h3
      cases o with
      | none => exact ⟨rfl, h2, h3⟩
      | some cur =>
        have hcur := h3 cur rfl
        have hk : ∀ y, y ∈ cur :: xs → k y = true := fun y hy => by
          cases hy with
          | head => exact hcur
          | tail _ hy => exact h2 y hy
        dsimp only [climb]
        rw [find hcur]
        cases hf : miriFindTopoNode? cur A with
        | none => exact ⟨rfl, hk, fun _ h => nomatch h⟩
        | some n =>
          refine ⟨rfl, hk, fun y hy => ?_⟩
          let ⟨hn, ht⟩ := find_mem hf
          exact h.parent n hn (by rw [ht]; exact hcur) y hy

/-- The path up from `x` ends at a root within the number of nodes. -/
@[expose] def rooted (T : List MiriTopoNode) (x : Nat) : Bool :=
  (climbs T x T.length).2.isNone

theorem climbs_more {T : List MiriTopoNode} {x m : Nat}
    (h : (climbs T x m).2 = none) :
    ∀ j, climbs T x (m + j) = climbs T x m
  | 0 => rfl
  | j + 1 => by
    have hs : climbs T x (m + (j + 1)) = climb T (climbs T x (m + j)) := rfl
    rw [hs, climbs_more h j]
    cases hc : climbs T x m with
    | mk xs o =>
      rw [hc] at h
      have h : o = none := h
      rw [h]
      rfl

theorem nodes_length : ∀ A : List MiriTopoNode, (nodes k A).length ≤ A.length
  | [] => Nat.le_refl _
  | n :: A => by
    unfold nodes
    cases k n.tag with
    | true => exact Nat.succ_le_succ (nodes_length A)
    | false => exact Nat.le_succ_of_le (nodes_length A)

private theorem mem_reverseAux {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs.reverseAux ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => .inr h
  | y :: xs, ys, h => by
    cases mem_reverseAux (xs := xs) (ys := y :: ys) h with
    | inl h => exact .inl (.tail _ h)
    | inr h =>
      cases h with
      | head => exact .inl (.head _)
      | tail _ h => exact .inr h

/-- The path up from a tag that `k` keeps. -/
theorem path {A : List MiriTopoNode} (h : Junk k A) {x : Nat}
    (hx : k x = true) (hr : rooted (nodes k A) x = true) :
    miriAncestorPath A x = miriAncestorPath (nodes k A) x ∧
      ∀ y, y ∈ miriAncestorPath A x → k y = true := by
  let ⟨h1, h2, h3⟩ := climbs_keep h hx A.length
  have hn : (climbs (nodes k A) x (nodes k A).length).2 = none := by
    unfold rooted at hr
    cases ho : (climbs (nodes k A) x (nodes k A).length).2 with
    | none => rfl
    | some _ => rw [ho] at hr; cases hr
  have he : climbs A x A.length = climbs (nodes k A) x (nodes k A).length := by
    rw [← h1]
    have hl := climbs_more hn (A.length - (nodes k A).length)
    rw [Nat.add_sub_of_le (nodes_length A)] at hl
    exact hl
  rw [path_eq, path_eq]
  refine ⟨congrArg finish he, fun y hy => ?_⟩
  have hy : y ∈ finish (climbs A x A.length) := hy
  have hn' : (climbs A x A.length).2 = none := by rw [he]; exact hn
  unfold finish at hy
  rw [hn'] at hy
  cases mem_reverseAux hy with
  | inl hy => exact h2 y hy
  | inr hy => cases hy

/-! ## Where an access goes -/

theorem foldl_same {α β γ : Type} {f : β → α → β} {g : γ → α → γ} {s : β → γ} :
    ∀ {xs : List α} {b : β}, (∀ b a, a ∈ xs → g (s b) a = s (f b a)) →
      xs.foldl g (s b) = s (xs.foldl f b)
  | [], _, _ => rfl
  | x :: xs, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b x (.head _)]
    exact foldl_same fun b a ha => h b a (.tail _ ha)

theorem foldl_inv {α β : Type} {f : β → α → β} {P : β → Prop} :
    ∀ {xs : List α} {b : β}, P b → (∀ b a, a ∈ xs → P b → P (f b a)) →
      P (xs.foldl f b)
  | [], _, h, _ => h
  | x :: xs, b, h, hs =>
    foldl_inv (xs := xs) (hs b x (.head _) h) fun b a ha => hs b a (.tail _ ha)

theorem mem_reverse {α : Type} {x : α} {xs : List α} (h : x ∈ xs.reverse) :
    x ∈ xs := by
  cases mem_reverseAux h with
  | inl h => exact h
  | inr h => cases h

theorem mem_append {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: _, _, .tail _ h =>
    match mem_append h with
    | .inl h => .inl (.tail _ h)
    | .inr h => .inr h

private theorem filterOut_filter (skip : Option Nat) (xs : List Nat) :
    filterOutOpt skip (xs.filter k) = (filterOutOpt skip xs).filter k :=
  foldl_filter (s := List.filter k) (b := [])
    (fun b x _ hx => by
      have happ : (b ++ [x]).filter k = b.filter k ++ [x] := by
        rw [filter_append, filter_true hx]
        rfl
      cases skip with
      | none => exact happ.symm
      | some s =>
        dsimp only
        cases Nat.beq x s with
        | true => rfl
        | false => exact happ.symm)
    (fun b x _ hx => by
      have happ : (b ++ [x]).filter k = b.filter k := by
        rw [filter_append, filter_false hx]
        exact List.append_nil _
      cases skip with
      | none => exact happ
      | some s =>
        dsimp only
        cases Nat.beq x s with
        | true => rfl
        | false => exact happ)

private theorem mem_filterOut {skip : Option Nat} {x : Nat} {xs : List Nat}
    (h : x ∈ filterOutOpt skip xs) : x ∈ xs := by
  refine foldl_inv (P := fun acc => x ∈ acc → x ∈ xs) (b := [])
    (fun h => nomatch h) (fun acc a ha ih h => ?_) h
  have happ : x ∈ acc ++ [a] → x ∈ xs := fun h => by
    cases mem_append h with
    | inl h => exact ih h
    | inr h =>
      cases h with
      | head => exact ha
      | tail _ h => cases h
  cases skip with
  | none => exact happ h
  | some s =>
    dsimp only at h
    cases hs : Nat.beq a s with
    | true => rw [hs] at h; exact ih h
    | false => rw [hs] at h; exact happ h

theorem foreignRoots {A : List MiriTopoNode} {path : List Nat}
    (hpath : ∀ x, x ∈ path → k x = true) (mode : MiriVisitMode) :
    miriInitialForeignRoots (nodes k A) path mode =
      (miriInitialForeignRoots A path mode).filter k :=
  congrArg Prod.fst (foldl_same
    (s := fun t : List Nat × Option Nat × Bool =>
      (t.1.filter k, t.2.1, t.2.2)) (b := ([], none, true))
    (fun st x hx => by
      let ⟨xs, last, first⟩ := st
      dsimp only
      rw [children (hpath x hx), ← filter_reverse, filterOut_filter]
      cases (!first) || miriIsVisitChildren mode with
      | true =>
        rw [ite_true_of rfl, ite_true_of rfl, filter_append]
      | false =>
        rw [ite_false_of (fun h => nomatch h),
          ite_false_of (fun h => nomatch h), filter_append]
        rfl))

theorem foreignRoots_mem {A : List MiriTopoNode} {path : List Nat}
    {mode : MiriVisitMode} {y : Nat}
    (h : y ∈ miriInitialForeignRoots A path mode) :
    ∃ x, x ∈ path ∧ y ∈ miriChildrenOfTag x A := by
  refine foldl_inv (P := fun t : List Nat × Option Nat × Bool => y ∈ t.1 →
    ∃ x, x ∈ path ∧ y ∈ miriChildrenOfTag x A) (b := ([], none, true))
    (fun h => nomatch h) (fun st x hx ih h => ?_) h
  cases mem_append h with
  | inl h => exact ih h
  | inr h =>
    cases hv : ((!st.2.2) || miriIsVisitChildren mode) with
    | true =>
      rw [hv] at h
      exact ⟨x, hx, mem_reverse (mem_filterOut h)⟩
    | false => rw [hv] at h; cases h

theorem skipped (G : List MiriTagEntry) (kind : MiriAccessKind)
    (o n o' n' : Nat) :
    miriSkippedForeignNodes ⟨o', n', entries k G⟩ kind =
      (miriSkippedForeignNodes ⟨o, n, G⟩ kind).filter k :=
  foldl_filter (s := List.filter k) (b := [])
    (fun b e _ he => by
      cases miriSkipIfKnownNoop e.loc kind .foreignAccess with
      | true =>
        rw [ite_true_of rfl, ite_true_of rfl, filter_append, filter_true he]
        rfl
      | false => rfl)
    (fun b e _ he => by
      cases miriSkipIfKnownNoop e.loc kind .foreignAccess with
      | true =>
        rw [ite_true_of rfl, filter_append, filter_false he]
        exact List.append_nil _
      | false => rfl)

/-- The postorder walk down from a tag, at most `m` levels deep. -/
@[expose] def walk (T : List MiriTopoNode) (skip : List Nat) (m : Nat) :
    Nat → List MiriTraversalEvent :=
  natFold (fun _ => []) (fun _ => visit T skip) m

@[expose] def keepEvent (k : Nat → Bool) (ev : MiriTraversalEvent) : Bool :=
  k ev.tag

private theorem walk_junk {A : List MiriTopoNode} (h : Junk k A)
    (skip : List Nat) : ∀ (m x : Nat), k x = false →
      (walk A skip m x).filter (keepEvent k) = []
  | 0, _, _ => rfl
  | m + 1, x, hx => by
    change (visit A skip (walk A skip m) x).filter (keepEvent k) = []
    unfold visit
    cases miriNatListMem x skip with
    | true => rfl
    | false =>
      rw [ite_false_of (fun h => nomatch h), filter_append]
      have hself : [({ tag := x, rel := .foreignAccess } :
          MiriTraversalEvent)].filter (keepEvent k) = [] := filter_false hx
      rw [hself, List.append_nil]
      refine foldl_inv (P := fun evs : List MiriTraversalEvent =>
        evs.filter (keepEvent k) = []) rfl fun b c hc ih => ?_
      let ⟨n, hn, ht, hc⟩ := children_mem (mem_reverse hc)
      rw [filter_append, ih, walk_junk h skip m c (h.children n hn
        (by rw [ht]; exact hx) c hc)]
      rfl

private theorem walk_keep {A : List MiriTopoNode} (h : Junk k A)
    (skip : List Nat) : ∀ (m x : Nat), k x = true →
      walk (nodes k A) (skip.filter k) m x =
        (walk A skip m x).filter (keepEvent k)
  | 0, _, _ => rfl
  | m + 1, x, hx => by
    change visit (nodes k A) (skip.filter k)
        (walk (nodes k A) (skip.filter k) m) x =
      (visit A skip (walk A skip m) x).filter (keepEvent k)
    unfold visit
    rw [mem_list hx, children hx, ← filter_reverse]
    cases miriNatListMem x skip with
    | true => rfl
    | false =>
      rw [ite_false_of (fun h => nomatch h),
        ite_false_of (fun h => nomatch h), filter_append]
      have hself : [({ tag := x, rel := .foreignAccess } :
          MiriTraversalEvent)].filter (keepEvent k) =
            [{ tag := x, rel := .foreignAccess }] := filter_true hx
      rw [hself]
      refine congrArg (· ++ _) ?_
      exact foldl_filter (s := List.filter (keepEvent k)) (b := [])
        (fun b c _ hc => by rw [filter_append, walk_keep h skip m c hc])
        (fun b c _ hc => by
          rw [filter_append, walk_junk h skip m c hc, List.append_nil])

/-- A walk makes foreign accesses only, to its start and to children. -/
private theorem walk_mem {A : List MiriTopoNode} {skip : List Nat} :
    ∀ (m x : Nat) {ev : MiriTraversalEvent}, ev ∈ walk A skip m x →
      ev.rel = .foreignAccess ∧
        (ev.tag = x ∨ ∃ n, n ∈ A ∧ ev.tag ∈ n.children)
  | 0, _, _, h => nomatch h
  | m + 1, x, ev, h => by
    have h : ev ∈ visit A skip (walk A skip m) x := h
    unfold visit at h
    cases hs : miriNatListMem x skip with
    | true => rw [hs] at h; cases h
    | false =>
      rw [hs, ite_false_of (fun h => nomatch h)] at h
      cases mem_append h with
      | inr h =>
        cases h with
        | head => exact ⟨rfl, .inl rfl⟩
        | tail _ h => cases h
      | inl h =>
        refine foldl_inv (P := fun evs => ev ∈ evs → ev.rel = .foreignAccess ∧
          (ev.tag = x ∨ ∃ n, n ∈ A ∧ ev.tag ∈ n.children)) (b := [])
          (fun h => nomatch h) (fun b c hc ih h => ?_) h
        cases mem_append h with
        | inl h => exact ih h
        | inr h =>
          let ⟨n, hn, _, hc⟩ := children_mem (mem_reverse hc)
          let ⟨hr, ht⟩ := walk_mem m c h
          refine ⟨hr, .inr ?_⟩
          cases ht with
          | inl ht => exact ⟨n, hn, by rw [ht]; exact hc⟩
          | inr ht => exact ht

/-! ## Depth -/

@[expose] def has (x : Nat) (T : List MiriTopoNode) : Bool :=
  (miriFindTopoNode? x T).isSome

/-- Every child comes after its parent, and no tag occurs twice. So no walk down
is deeper than the number of nodes. -/
@[expose] def shaped : List MiriTopoNode → Bool
  | [] => true
  | n :: T => n.children.all (fun c => has c T) && !has n.tag T && shaped T

private theorem find_acc (x : Nat) : ∀ (T : List MiriTopoNode)
    (acc : Option MiriTopoNode),
    T.foldl (fun acc n => if Nat.beq n.tag x then some n else acc) acc =
      match miriFindTopoNode? x T with
      | some n => some n
      | none => acc
  | [], _ => rfl
  | n :: T, acc => by
    unfold miriFindTopoNode?
    rw [List.foldl_cons, List.foldl_cons]
    refine (find_acc x T _).trans ((congrArg (fun o => match o with
      | some n => some n
      | none => acc) (find_acc x T _)).trans ?_).symm
    cases miriFindTopoNode? x T with
    | some _ => rfl
    | none => cases Nat.beq n.tag x <;> rfl

theorem find_cons (x : Nat) (n : MiriTopoNode) (T : List MiriTopoNode) :
    miriFindTopoNode? x (n :: T) =
      match miriFindTopoNode? x T with
      | some n => some n
      | none => if Nat.beq n.tag x then some n else none := by
  exact Eq.trans rfl (find_acc x T _)

theorem has_cons (x : Nat) (n : MiriTopoNode) (T : List MiriTopoNode) :
    has x (n :: T) = (has x T || Nat.beq n.tag x) := by
  unfold has
  rw [find_cons]
  cases miriFindTopoNode? x T with
  | some _ => rfl
  | none => cases Nat.beq n.tag x <;> rfl

theorem all_mem {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, xs.all p = true → x ∈ xs → p x = true
  | _ :: _, h, .head _ => bool_and_left h
  | _ :: _, h, .tail _ hx => all_mem (bool_and_right h) hx

/-- A child of a node is a node. -/
theorem shaped_child {n : MiriTopoNode} {c : Nat} :
    ∀ {T : List MiriTopoNode}, shaped T = true → n ∈ T → c ∈ n.children →
      has c T = true
  | m :: T, h, hn, hc => by
    rw [has_cons]
    cases hn with
    | head =>
      rw [all_mem (p := fun c => has c T)
        (bool_and_left (bool_and_left h)) hc]
      rfl
    | tail _ hn => rw [shaped_child (bool_and_right h) hn hc]; rfl

private theorem visit_congr {T : List MiriTopoNode} {skip : List Nat}
    {w w' : Nat → List MiriTraversalEvent} {x : Nat}
    (h : ∀ c, c ∈ miriChildrenOfTag x T → w c = w' c) :
    visit T skip w x = visit T skip w' x := by
  unfold visit
  cases miriNatListMem x skip with
  | true => rfl
  | false =>
    rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h)]
    refine congrArg (· ++ _) ?_
    exact foldl_same (s := id) fun b c hc => by
      rw [h c (mem_reverse hc)]
      rfl

private theorem walk_fuel {T : List MiriTopoNode} {skip : List Nat} :
    ∀ S : List MiriTopoNode, shaped S = true →
      (∀ x, has x S = true → miriChildrenOfTag x T = miriChildrenOfTag x S) →
      ∀ x, has x S = true → ∀ m, S.length ≤ m →
        walk T skip m x = walk T skip S.length x
  | [], _, _, _, hx, _, _ => by cases hx
  | n :: S, hs, hT, x, hx, m, hm => by
    have below : ∀ y, has y S = true →
        miriChildrenOfTag y (n :: S) = miriChildrenOfTag y S := fun y hy => by
      unfold miriChildrenOfTag
      rw [find_cons]
      unfold has at hy
      cases hf : miriFindTopoNode? y S with
      | none => rw [hf] at hy; cases hy
      | some _ => rfl
    have ih := walk_fuel (T := T) (skip := skip) S (bool_and_right hs)
      fun y hy => (hT y (by rw [has_cons, hy]; rfl)).trans (below y hy)
    have hlen : (n :: S).length = S.length + 1 := rfl
    cases hy : has x S with
    | true =>
      rw [ih x hy m (Nat.le_trans (Nat.le_succ _) hm),
        ih x hy (n :: S).length (Nat.le_succ _)]
    | false =>
      cases m with
      | zero => cases hm
      | succ m =>
        rw [hlen]
        refine visit_congr fun c hc => ih c ?_ m (Nat.le_of_succ_le_succ hm)
        rw [hT x hx] at hc
        let ⟨p, hp, ht, hc⟩ := children_mem hc
        cases hp with
        | head =>
          exact all_mem (p := fun c => has c S)
            (bool_and_left (bool_and_left hs)) hc
        | tail _ hp => exact shaped_child (bool_and_right hs) hp hc

/-- A walk deeper than the number of nodes finds nothing more. -/
theorem walk_deep {T : List MiriTopoNode} (h : shaped T = true)
    (skip : List Nat) {x : Nat} (hx : has x T = true) {m : Nat}
    (hm : T.length ≤ m) :
    walk T skip m x = miriForeignPostorder T skip x :=
  walk_fuel T h (fun _ _ => rfl) x hx m hm

/-! ## An access -/

private theorem mem_filter_of {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → p x = true → x ∈ xs.filter p
  | _ :: _, .head _, hx => by rw [filter_true hx]; exact .head _
  | y :: ys, .tail _ h, hx => by
    cases hy : p y with
    | true => rw [filter_true hy]; exact .tail _ (mem_filter_of h hx)
    | false => rw [filter_false hy]; exact mem_filter_of h hx

theorem mem_nodes {n : MiriTopoNode} (hn : k n.tag = true) :
    ∀ {A : List MiriTopoNode}, n ∈ A → cut k n ∈ nodes k A
  | _ :: _, .head _ => by
    unfold nodes
    rw [hn]
    exact .head _
  | m :: A, .tail _ h => by
    unfold nodes
    cases k m.tag with
    | true => exact .tail _ (mem_nodes hn h)
    | false => exact mem_nodes hn h

/-- The events of an access that `k` keeps. The others are foreign accesses of
tags that have a state. -/
theorem traverse {A : List MiriTopoNode} (h : Junk k A) {x : Nat}
    (hx : k x = true) (hr : rooted (nodes k A) x = true)
    (hs : shaped (nodes k A) = true) {G : List MiriTagEntry}
    (hG : Stated k A G) (kind : MiriAccessKind) (mode : MiriVisitMode)
    (o n o' n' : Nat) :
    (miriTraverseSegmentEvents (nodes k A) ⟨o', n', entries k G⟩ x kind
        mode).drop 1 =
      ((miriTraverseSegmentEvents A ⟨o, n, G⟩ x kind mode).drop 1).filter
        (keepEvent k) ∧
      ∀ ev, ev ∈ (miriTraverseSegmentEvents A ⟨o, n, G⟩ x kind mode).drop 1 →
        k ev.tag = false → ev.rel = .foreignAccess ∧
          (miriFindTagEntry? ev.tag G).isSome = true := by
  let ⟨hp, hpk⟩ := path h hx hr
  unfold miriTraverseSegmentEvents
  dsimp only
  rw [← hp, foreignRoots hpk, skipped G kind o n]
  have hlocal : ∀ ys : List Nat, (∀ y, y ∈ ys → k y = true) →
      (ys.map fun idx =>
        ({ tag := idx, rel := .localAccess } : MiriTraversalEvent)).filter
          (keepEvent k) = ys.map fun idx =>
            { tag := idx, rel := .localAccess } := fun ys => by
    induction ys with
    | nil => exact fun _ => rfl
    | cons y ys ih =>
      intro h
      have hy : keepEvent k { tag := y, rel := .localAccess } = true :=
        h y (.head _)
      exact (filter_true hy).trans
        (congrArg (_ :: ·) (ih fun z hz => h z (.tail _ hz)))
  have hforeign : ((miriInitialForeignRoots A (miriAncestorPath A x)
      mode).filter k).foldl (fun acc r => acc ++ miriForeignPostorder
        (nodes k A) ((miriSkippedForeignNodes ⟨o, n, G⟩ kind).filter k) r) [] =
      ((miriInitialForeignRoots A (miriAncestorPath A x) mode).foldl
        (fun acc r => acc ++ miriForeignPostorder A
          (miriSkippedForeignNodes ⟨o, n, G⟩ kind) r) []).filter
            (keepEvent k) :=
    foldl_filter (s := List.filter (keepEvent k)) (b := [])
      (fun b r hr hk => by
        let ⟨y, hy, hc⟩ := foreignRoots_mem hr
        let ⟨p, hp, ht, hc⟩ := children_mem hc
        have hin : has r (nodes k A) = true :=
          shaped_child hs (mem_nodes (by rw [ht]; exact hpk y hy) hp)
            (mem_filter_of hc hk)
        rw [filter_append, ← walk_deep hs _ hin (nodes_length A),
          walk_keep h _ _ r hk]
        rfl)
      (fun b r _ hk => by
        rw [filter_append]
        exact (congrArg (_ ++ ·) (walk_junk h _ _ r hk)).trans
          (List.append_nil _))
  rw [hforeign]
  have hmem : ∀ ev, ev ∈ (miriInitialForeignRoots A (miriAncestorPath A x)
      mode).foldl (fun acc r => acc ++ miriForeignPostorder A
        (miriSkippedForeignNodes ⟨o, n, G⟩ kind) r) [] →
      k ev.tag = false → ev.rel = .foreignAccess ∧
        (miriFindTagEntry? ev.tag G).isSome = true := fun ev hev hk =>
    foldl_inv (P := fun evs => ev ∈ evs → ev.rel = .foreignAccess ∧
        (miriFindTagEntry? ev.tag G).isSome = true) (b := [])
      (fun h => nomatch h) (fun b r hr ih hev => by
        cases mem_append hev with
        | inl hev => exact ih hev
        | inr hev =>
          let ⟨hrel, ht⟩ := walk_mem _ _ hev
          refine ⟨hrel, ?_⟩
          cases ht with
          | inl ht =>
            let ⟨_, _, hc⟩ := foreignRoots_mem hr
            let ⟨p, hp, _, hc⟩ := children_mem hc
            exact hG p hp _ (by rw [ht]; exact hc) hk
          | inr ht =>
            let ⟨p, hp, hc⟩ := ht
            exact hG p hp _ hc hk) hev
  cases hpath : miriAncestorPath A x with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons y ys =>
    rw [hpath] at hpk hmem
    refine ⟨?_, fun ev hev hk => ?_⟩
    · refine Eq.trans ?_ (filter_append _ _ _).symm
      exact congrArg (· ++ _) (hlocal ys fun z hz => hpk z (.tail _ hz)).symm
    · cases mem_append (xs := ys.map _) hev with
      | inr hev => exact hmem ev hev hk
      | inl hev =>
        have hkept : ∀ zs : List Nat, (∀ z, z ∈ zs → k z = true) →
            ev ∈ zs.map (fun idx =>
              ({ tag := idx, rel := .localAccess } : MiriTraversalEvent)) →
            k ev.tag = true := fun zs => by
          induction zs with
          | nil => exact fun _ h => nomatch h
          | cons z zs ih =>
            intro h hev
            cases hev with
            | head => exact h z (.head _)
            | tail _ hev => exact ih (fun w hw => h w (.tail _ hw)) hev
        rw [hkept ys (fun z hz => hpk z (.tail _ hz)) hev] at hk
        cases hk

theorem multipleRoots {A : List MiriTopoNode} (h : Junk k A) :
    miriTreeHasMultipleRoots (nodes k A) = miriTreeHasMultipleRoots A := by
  unfold miriTreeHasMultipleRoots
  refine congrArg (Nat.blt 1) ?_
  exact foldl_nodes (s := id) (fun _ _ _ _ => rfl) fun b n hn hk => by
    cases hp : n.parent with
    | none => exact absurd hp (h.root n hn hk)
    | some _ => rfl

theorem findEntry {x : Nat} (hx : k x = true) (G : List MiriTagEntry) :
    miriFindTagEntry? x (entries k G) = miriFindTagEntry? x G :=
  foldl_filter (s := id) (b := none) (fun _ _ _ _ => rfl) fun b e _ he => by
    rw [ne_of_kept hx he]
    rfl

private theorem foldl_snoc {α β : Type} (f : β → α → β) (x : α) :
    ∀ (xs : List α) (b : β), (xs ++ [x]).foldl f b = f (xs.foldl f b) x
  | [], _ => rfl
  | y :: ys, b => foldl_snoc f x ys (f b y)

theorem findEntry_snoc (x : Nat) (G : List MiriTagEntry) (e : MiriTagEntry) :
    miriFindTagEntry? x (G ++ [e]) =
      if Nat.beq e.tag x then some e else miriFindTagEntry? x G :=
  foldl_snoc _ _ _ _

theorem entries_true {e : MiriTagEntry} (h : k e.tag = true)
    (G : List MiriTagEntry) : entries k (e :: G) = e :: entries k G :=
  filter_true (p := fun e : MiriTagEntry => k e.tag) h

theorem entries_false {e : MiriTagEntry} (h : k e.tag = false)
    (G : List MiriTagEntry) : entries k (e :: G) = entries k G :=
  filter_false (p := fun e : MiriTagEntry => k e.tag) h

theorem entries_append (G H : List MiriTagEntry) :
    entries k (G ++ H) = entries k G ++ entries k H :=
  filter_append _ G H

theorem entries_snoc_true {e : MiriTagEntry} (h : k e.tag = true)
    (G : List MiriTagEntry) : entries k (G ++ [e]) = entries k G ++ [e] :=
  (entries_append G [e]).trans (congrArg (_ ++ ·) (entries_true h []))

theorem entries_snoc_false {e : MiriTagEntry} (h : k e.tag = false)
    (G : List MiriTagEntry) : entries k (G ++ [e]) = entries k G :=
  (entries_append G [e]).trans ((congrArg (_ ++ ·)
    (entries_false h [])).trans (List.append_nil _))

/-- What `miriUpsertTagEntry` does with one more entry. -/
private def put (e : MiriTagEntry) (acc : Bool × List MiriTagEntry)
    (x : MiriTagEntry) : Bool × List MiriTagEntry :=
  if Nat.beq x.tag e.tag then (true, acc.2 ++ [e]) else (acc.1, acc.2 ++ [x])

private theorem upsert_eq (e : MiriTagEntry) (G : List MiriTagEntry) :
    miriUpsertTagEntry e G =
      if (G.foldl (put e) (false, [])).1 then (G.foldl (put e) (false, [])).2
      else (G.foldl (put e) (false, [])).2 ++ [e] := rfl

private theorem upsert_junk {e : MiriTagEntry} (he : k e.tag = false)
    (G : List MiriTagEntry) :
    entries k (miriUpsertTagEntry e G) = entries k G := by
  have hfold : ∀ (G : List MiriTagEntry) (acc : Bool × List MiriTagEntry),
      entries k (G.foldl (put e) acc).2 = entries k acc.2 ++ entries k G := by
    intro G
    induction G with
    | nil => exact fun _ => (List.append_nil _).symm
    | cons x G ih =>
      intro acc
      rw [List.foldl_cons, ih]
      unfold put
      cases hx : Nat.beq x.tag e.tag with
      | true =>
        have hk : k x.tag = false := by rw [nat_eq_of_beq hx]; exact he
        rw [ite_true_of rfl, entries_snoc_false he, entries_false hk]
      | false =>
        rw [ite_false_of (fun h => nomatch h), entries_append,
          List.append_assoc]
        exact congrArg (_ ++ ·) (entries_append [x] G).symm
  rw [upsert_eq]
  have h := hfold G (false, [])
  cases (G.foldl (put e) (false, [])).1 with
  | true => exact h
  | false =>
    rw [ite_false_of (fun h => nomatch h), entries_snoc_false he]
    exact h

private theorem upsert_keep {e : MiriTagEntry} (he : k e.tag = true)
    (G : List MiriTagEntry) :
    entries k (miriUpsertTagEntry e G) =
      miriUpsertTagEntry e (entries k G) := by
  have hfold : (entries k G).foldl (put e) (false, []) =
      ((G.foldl (put e) (false, [])).1,
        entries k (G.foldl (put e) (false, [])).2) :=
    foldl_filter (s := fun p : Bool × List MiriTagEntry =>
        (p.1, entries k p.2)) (b := (false, []))
      (fun acc x _ hx => by
        unfold put
        cases Nat.beq x.tag e.tag with
        | true =>
          rw [ite_true_of rfl, ite_true_of rfl]
          exact congrArg (Prod.mk true) (entries_snoc_true he acc.2).symm
        | false =>
          rw [ite_false_of (fun h => nomatch h),
            ite_false_of (fun h => nomatch h)]
          exact congrArg (Prod.mk acc.1) (entries_snoc_true hx acc.2).symm)
      (fun acc x _ hx => by
        unfold put
        rw [ne_of_kept he hx, ite_false_of (fun h => nomatch h)]
        exact congrArg (Prod.mk acc.1) (entries_snoc_false hx acc.2))
  rw [upsert_eq, upsert_eq, hfold]
  cases (G.foldl (put e) (false, [])).1 with
  | true => rfl
  | false =>
    rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h)]
    exact entries_snoc_true he _

/-- An update leaves every tag with a state. -/
private theorem upsert_some {e : MiriTagEntry} {x : Nat}
    {G : List MiriTagEntry} (h : (miriFindTagEntry? x G).isSome = true) :
    (miriFindTagEntry? x (miriUpsertTagEntry e G)).isSome = true := by
  have hsnoc : ∀ (G : List MiriTagEntry) (y : MiriTagEntry),
      (miriFindTagEntry? x (G ++ [y])).isSome =
        (Nat.beq y.tag x || (miriFindTagEntry? x G).isSome) := fun G y => by
    rw [findEntry_snoc]
    cases Nat.beq y.tag x <;> rfl
  have hacc : ∀ (G : List MiriTagEntry) (acc : Option MiriTagEntry),
      (G.foldl (fun acc e => if Nat.beq e.tag x then some e else acc)
        acc).isSome = (acc.isSome || (miriFindTagEntry? x G).isSome) := by
    intro G
    induction G with
    | nil => exact fun acc => (Bool.or_false _).symm
    | cons y G ih =>
      intro acc
      have h1 : miriFindTagEntry? x (y :: G) =
        G.foldl (fun acc e => if Nat.beq e.tag x then some e else acc)
          (if Nat.beq y.tag x then some y else none) := rfl
      rw [List.foldl_cons, ih, h1, ih]
      cases Nat.beq y.tag x <;> cases acc <;> rfl
  have hfold : ∀ (G : List MiriTagEntry) (acc : Bool × List MiriTagEntry),
      ((miriFindTagEntry? x acc.2).isSome ||
        (miriFindTagEntry? x G).isSome) = true →
      (miriFindTagEntry? x (G.foldl (put e) acc).2).isSome = true := by
    intro G
    induction G with
    | nil => exact fun acc h => (Bool.or_false _).symm.trans h
    | cons y G ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      have h1 : (miriFindTagEntry? x (y :: G)).isSome =
          (Nat.beq y.tag x || (miriFindTagEntry? x G).isSome) := by
        refine (hacc G _).trans ?_
        dsimp only
        cases Nat.beq y.tag x <;> rfl
      rw [h1] at h
      unfold put
      cases hy : Nat.beq y.tag e.tag with
      | true =>
        rw [ite_true_of rfl, hsnoc, ← nat_eq_of_beq hy]
        cases hb : Nat.beq y.tag x with
        | true => rfl
        | false => rw [hb] at h; exact h
      | false =>
        rw [ite_false_of (fun h => nomatch h), hsnoc]
        cases hb : Nat.beq y.tag x with
        | true => rfl
        | false => rw [hb] at h; exact h
  have h := hfold G (false, []) h
  rw [upsert_eq]
  cases (G.foldl (put e) (false, [])).1 with
  | true => exact h
  | false =>
    rw [ite_false_of (fun h => nomatch h), hsnoc, h]
    exact Bool.or_true _

/-- A foreign access of a tag that no frame protects succeeds. -/
private theorem foreign_ok (tag : Nat) (st : MiriLocState)
    (kind : MiriAccessKind) :
    ∃ st', miriPerformLocAccess tag st kind .foreignAccess false = .ok st' := by
  let ⟨perm, _, _⟩ := st
  cases kind <;> cases perm <;> exact ⟨_, rfl⟩

private theorem not_mem {x : Nat} {P : List Nat}
    (hP : ∀ y, y ∈ P → k y = true) (hx : k x = false) :
    miriNatListMem x P = false :=
  foldl_inv (P := fun b => b = false) rfl fun b y hy hb => by
    rw [hb, bool_eq_false_of_ne_true (b := Nat.beq x y) fun h => by
      rw [nat_eq_of_beq h, hP y hy] at hx
      cases hx]
    rfl

private theorem process_keep {P : List Nat} (hP : ∀ y, y ∈ P → k y = true)
    (kind : MiriAccessKind) (o' n' : Nat) :
    ∀ (evs : List MiriTraversalEvent) (G : List MiriTagEntry)
      (seg : MiriSegment),
      (∀ ev, ev ∈ evs → k ev.tag = false → ev.rel = .foreignAccess ∧
        (miriFindTagEntry? ev.tag G).isSome = true) →
      (evs.filter (keepEvent k)).foldl (process P kind)
        (.ok ⟨o', n', entries k G⟩) = .ok seg →
      ∃ G', (∀ o n, evs.foldl (process P kind) (.ok ⟨o, n, G⟩) =
          .ok ⟨o, n, G'⟩) ∧
        entries k G' = seg.entries ∧
        ∀ x, (miriFindTagEntry? x G).isSome = true →
          (miriFindTagEntry? x G').isSome = true
  | [], G, _, _, he => by
    cases he
    exact ⟨G, fun _ _ => rfl, rfl, fun _ h => h⟩
  | ev :: evs, G, seg, hev, he => by
    cases hk : k ev.tag with
    | false =>
      have he : (evs.filter (keepEvent k)).foldl (process P kind)
          (.ok ⟨o', n', entries k G⟩) = .ok seg := by
        rw [filter_false (p := keepEvent k) hk] at he
        exact he
      let ⟨hrel, hsome⟩ := hev ev (.head _) hk
      cases hf : miriFindTagEntry? ev.tag G with
      | none => rw [hf] at hsome; cases hsome
      | some e =>
        let ⟨loc, hloc⟩ := foreign_ok ev.tag e.loc kind
        have hstep : ∀ o n, process P kind (.ok ⟨o, n, G⟩) ev =
            .ok ⟨o, n, miriUpsertTagEntry ⟨ev.tag, loc⟩ G⟩ := fun o n => by
          unfold process
          dsimp only
          rw [hf]
          dsimp only
          rw [hrel, not_mem hP hk, hloc]
        let ⟨G', h1, h2, h3⟩ := process_keep hP kind o' n' evs
          (miriUpsertTagEntry ⟨ev.tag, loc⟩ G) seg
          (fun ev' h' hk' => ⟨(hev ev' (.tail _ h') hk').1,
            upsert_some (hev ev' (.tail _ h') hk').2⟩)
          (by rw [upsert_junk (e := ⟨ev.tag, loc⟩) hk]; exact he)
        exact ⟨G', fun o n => by rw [List.foldl_cons, hstep]; exact h1 o n, h2,
          fun x hx => h3 x (upsert_some hx)⟩
    | true =>
      rw [filter_true (p := keepEvent k) hk, List.foldl_cons] at he
      have hstep : ∀ (o n : Nat) (G : List MiriTagEntry),
          process P kind (.ok ⟨o, n, G⟩) ev =
            match miriFindTagEntry? ev.tag G with
            | none => .err ⟨o, n, G⟩ (.missingTag ev.tag)
            | some e =>
              match miriPerformLocAccess ev.tag e.loc kind ev.rel
                  (miriNatListMem ev.tag P) with
              | .ok loc => .ok ⟨o, n, miriUpsertTagEntry ⟨ev.tag, loc⟩ G⟩
              | .err loc err =>
                .err ⟨o, n, miriUpsertTagEntry ⟨ev.tag, loc⟩ G⟩ err :=
        fun _ _ _ => rfl
      rw [hstep, findEntry hk] at he
      cases hf : miriFindTagEntry? ev.tag G with
      | none =>
        rw [hf] at he
        dsimp only at he
        rw [process_err] at he
        cases he
      | some e =>
        rw [hf] at he
        dsimp only at he
        cases hl : miriPerformLocAccess ev.tag e.loc kind ev.rel
            (miriNatListMem ev.tag P) with
        | err loc err =>
          rw [hl] at he
          dsimp only at he
          rw [process_err] at he
          cases he
        | ok loc =>
          rw [hl] at he
          dsimp only at he
          rw [← upsert_keep (e := ⟨ev.tag, loc⟩) hk] at he
          let ⟨G', h1, h2, h3⟩ := process_keep hP kind o' n' evs
            (miriUpsertTagEntry ⟨ev.tag, loc⟩ G) seg
            (fun ev' h' hk' => ⟨(hev ev' (.tail _ h') hk').1,
              upsert_some (hev ev' (.tail _ h') hk').2⟩) he
          refine ⟨G', fun o n => ?_, h2, fun x hx => h3 x (upsert_some hx)⟩
          rw [List.foldl_cons, hstep, hf]
          dsimp only
          rw [hl]
          exact h1 o n

/-- An access of a tag that `k` keeps does the same to the tags that it keeps,
whatever else is in the tree. -/
theorem access {A : List MiriTopoNode} (h : Junk k A) {P : List Nat}
    (hP : ∀ y, y ∈ P → k y = true) {x : Nat} (hx : k x = true)
    (hr : rooted (nodes k A) x = true) (hs : shaped (nodes k A) = true)
    {G : List MiriTagEntry} (hG : Stated k A G) {kind : MiriAccessKind}
    {mode : MiriVisitMode} {o n : Nat} {seg : MiriSegment}
    (he : miriPerformSegmentAccess (nodes k A) P x kind mode
      ⟨o, n, entries k G⟩ = .ok seg) :
    ∃ G', (∀ o n, miriPerformSegmentAccess A P x kind mode ⟨o, n, G⟩ =
        .ok ⟨o, n, G'⟩) ∧ entries k G' = seg.entries ∧ Stated k A G' := by
  rw [segment_eq] at he
  dsimp only at he
  rw [find hx, findEntry hx, multipleRoots h] at he
  cases hT : miriFindTopoNode? x A with
  | none => rw [hT] at he; cases he
  | some t =>
    cases hE : miriFindTagEntry? x G with
    | none => rw [hT, hE] at he; cases he
    | some e =>
      rw [hT, hE] at he
      dsimp only [Option.map] at he
      cases ha : miriPerformLocAccess x e.loc kind .localAccess
          (miriNatListMem x P) with
      | err loc err => rw [ha] at he; cases he
      | ok loc =>
        rw [ha] at he
        dsimp only at he
        let ⟨ht, hev⟩ := traverse h hx hr hs hG kind mode 0 0 o n
        rw [ht, ← upsert_keep (e := ⟨x, loc⟩) hx] at he
        cases hp : (((miriTraverseSegmentEvents A ⟨0, 0, G⟩ x kind
            mode).drop 1).filter (keepEvent k)).foldl (process P kind)
              (.ok ⟨o, n, entries k (miriUpsertTagEntry ⟨x, loc⟩ G)⟩) with
        | err seg' err => rw [hp] at he; cases he
        | ok seg' =>
          rw [hp] at he
          dsimp only at he
          cases hm : miriTreeHasMultipleRoots A with
          | true => rw [hm] at he; cases he
          | false =>
            rw [hm] at he
            cases he
            let ⟨G', h1, h2, h3⟩ := process_keep hP kind o n _ _ _
              (fun ev hev' hk => ⟨(hev ev hev' hk).1,
                upsert_some (hev ev hev' hk).2⟩) hp
            refine ⟨G', fun o n => ?_, h2, fun n hn c hc hk =>
              h3 c (upsert_some (hG n hn c hc hk))⟩
            rw [segment_eq]
            dsimp only
            rw [hT, hE]
            dsimp only
            rw [ha]
            dsimp only
            have ht : miriTraverseSegmentEvents A ⟨o, n, G⟩ x kind mode =
              miriTraverseSegmentEvents A ⟨0, 0, G⟩ x kind mode := rfl
            rw [ht, h1 o n]
            dsimp only
            rw [hm]
            rfl

/-- The same for the release of a protected tag. -/
theorem release {A : List MiriTopoNode} (h : Junk k A) {P : List Nat}
    (hP : ∀ y, y ∈ P → k y = true) {x : Nat} (hx : k x = true)
    (hr : rooted (nodes k A) x = true) (hs : shaped (nodes k A) = true)
    {G : List MiriTagEntry} (hG : Stated k A G) {o n : Nat} {seg : MiriSegment}
    (he : releaseSegment (nodes k A) P x ⟨o, n, entries k G⟩ = .ok seg) :
    ∃ G', (∀ o n, releaseSegment A P x ⟨o, n, G⟩ = .ok ⟨o, n, G'⟩) ∧
      entries k G' = seg.entries ∧ Stated k A G' := by
  unfold releaseSegment at he
  dsimp only at he
  rw [findEntry hx] at he
  have hstay : (∀ o n, releaseSegment A P x ⟨o, n, G⟩ = .ok ⟨o, n, G⟩) →
      seg = ⟨o, n, entries k G⟩ →
      ∃ G', (∀ o n, releaseSegment A P x ⟨o, n, G⟩ = .ok ⟨o, n, G'⟩) ∧
        entries k G' = seg.entries ∧ Stated k A G' := fun h1 h2 =>
    ⟨G, h1, by rw [h2], hG⟩
  cases hE : miriFindTagEntry? x G with
  | none => rw [hE] at he; cases he
  | some e =>
    rw [hE] at he
    dsimp only at he
    cases hk : miriAssociatedAccess e.loc.perm with
    | none =>
      rw [hk] at he
      cases he
      refine hstay (fun o n => ?_) rfl
      unfold releaseSegment
      dsimp only
      rw [hE]
      dsimp only
      rw [hk]
    | some kind =>
      rw [hk] at he
      dsimp only at he
      cases ha : e.loc.accessed with
      | false =>
        rw [ha] at he
        cases he
        refine hstay (fun o n => ?_) rfl
        unfold releaseSegment
        dsimp only
        rw [hE]
        dsimp only
        rw [hk]
        dsimp only
        rw [ha]
        rfl
      | true =>
        rw [ha] at he
        let ⟨G', h1, h2, h3⟩ := access h hP hx hr hs hG he
        refine ⟨G', fun o n => ?_, h2, h3⟩
        unfold releaseSegment
        dsimp only
        rw [hE]
        dsimp only
        rw [hk]
        dsimp only
        rw [ha]
        exact h1 o n

/-! ## A new tag -/

theorem nodes_append : ∀ A B : List MiriTopoNode,
    nodes k (A ++ B) = nodes k A ++ nodes k B
  | [], _ => rfl
  | n :: A, B => by
    change (if k n.tag then cut k n :: nodes k (A ++ B)
      else nodes k (A ++ B)) = (if k n.tag then cut k n :: nodes k A
      else nodes k A) ++ nodes k B
    rw [nodes_append A B]
    cases k n.tag <;> rfl

/-- The nodes of the tree with one more child of `parent`. -/
private def grow (parent new : Nat) (n : MiriTopoNode) : MiriTopoNode :=
  if Nat.beq n.tag parent then
    { tag := n.tag, parent := n.parent, children := n.children ++ [new] }
  else n

private theorem insert_eq (A : List MiriTopoNode) (parent new : Nat) :
    miriInsertChildTopo A parent new =
      A.map (grow parent new) ++ [⟨new, some parent, []⟩] := rfl

private theorem grow_tag (parent new : Nat) (n : MiriTopoNode) :
    (grow parent new n).tag = n.tag := by
  unfold grow
  cases Nat.beq n.tag parent <;> rfl

private theorem grow_parent (parent new : Nat) (n : MiriTopoNode) :
    (grow parent new n).parent = n.parent := by
  unfold grow
  cases Nat.beq n.tag parent <;> rfl

theorem insert {parent new : Nat} (hn : k new = true) (A : List MiriTopoNode) :
    nodes k (miriInsertChildTopo A parent new) =
      miriInsertChildTopo (nodes k A) parent new := by
  rw [insert_eq, insert_eq, nodes_append]
  have hnew : nodes k [⟨new, some parent, []⟩] = [⟨new, some parent, []⟩] := by
    change (if k new then _ else _) = _
    rw [hn]
    rfl
  rw [hnew]
  refine congrArg (· ++ _) ?_
  induction A with
  | nil => rfl
  | cons n A ih =>
    change (if k (grow parent new n).tag then
        cut k (grow parent new n) :: nodes k (A.map (grow parent new))
      else nodes k (A.map (grow parent new))) =
      (if k n.tag then cut k n :: nodes k A else nodes k A).map
        (grow parent new)
    rw [ih, grow_tag]
    cases k n.tag with
    | false => rfl
    | true =>
      refine congrArg (· :: _) ?_
      unfold grow cut
      dsimp only
      cases Nat.beq n.tag parent with
      | false => rfl
      | true =>
        refine congrArg (MiriTopoNode.mk n.tag n.parent) ?_
        change (n.children ++ [new]).filter k = n.children.filter k ++ [new]
        rw [filter_append, filter_true hn]
        rfl

private theorem mem_map {α β : Type} {f : α → β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h => let ⟨x, hx, hy⟩ := mem_map h; ⟨x, .tail _ hx, hy⟩

/-- The nodes of the tree with a new tag are the old ones, of which `parent` has
one more child, and the new one. -/
private theorem mem_insert {A : List MiriTopoNode} {parent new : Nat}
    {n : MiriTopoNode} (h : n ∈ miriInsertChildTopo A parent new) :
    (∃ m, m ∈ A ∧ n.tag = m.tag ∧ n.parent = m.parent ∧
      ∀ c, c ∈ n.children → c ∈ m.children ∨ c = new ∧ m.tag = parent) ∨
    n = ⟨new, some parent, []⟩ := by
  rw [insert_eq] at h
  cases mem_append h with
  | inr h =>
    cases h with
    | head => exact .inr rfl
    | tail _ h => cases h
  | inl h =>
    let ⟨m, hm, hn⟩ := mem_map h
    subst hn
    refine .inl ⟨m, hm, grow_tag _ _ _, grow_parent _ _ _, fun c hc => ?_⟩
    unfold grow at hc
    cases hb : Nat.beq m.tag parent with
    | false => rw [hb] at hc; exact .inl hc
    | true =>
      rw [hb] at hc
      cases mem_append hc with
      | inl hc => exact .inl hc
      | inr hc =>
        cases hc with
        | head => exact .inr ⟨rfl, nat_eq_of_beq hb⟩
        | tail _ hc => cases hc

theorem has_of_mem {n : MiriTopoNode} : ∀ {A : List MiriTopoNode},
    n ∈ A → has n.tag A = true
  | _ :: _, .head _ => by rw [has_cons, nat_beq_refl, Bool.or_true]
  | _ :: _, .tail _ h => by rw [has_cons, has_of_mem h]; rfl

private theorem mem_of_has {x : Nat} {A : List MiriTopoNode}
    (h : has x A = true) : ∃ n, n ∈ A ∧ n.tag = x := by
  unfold has at h
  cases hf : miriFindTopoNode? x A with
  | none => rw [hf] at h; cases h
  | some n => exact ⟨n, find_mem hf⟩

private theorem mem_map_of {α β : Type} (f : α → β) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map_of f h)

theorem Junk.insert {A : List MiriTopoNode} (h : Junk k A) {parent new : Nat}
    (hp : k parent = true) (hn : k new = true) :
    Junk k (miriInsertChildTopo A parent new) where
  parent n hin hk p hpar := by
    cases mem_insert hin with
    | inl hm =>
      let ⟨m, hm, ht, hq, _⟩ := hm
      rw [ht] at hk
      rw [hq] at hpar
      exact h.parent m hm hk p hpar
    | inr hm => rw [hm] at hpar; cases hpar; exact hp
  children n hin hk c hc := by
    cases mem_insert hin with
    | inl hm =>
      let ⟨m, hm, ht, _, hch⟩ := hm
      rw [ht] at hk
      cases hch c hc with
      | inl hc => exact h.children m hm hk c hc
      | inr hc => rw [hc.2, hp] at hk; cases hk
    | inr hm => rw [hm] at hc; cases hc
  root n hin hk := by
    cases mem_insert hin with
    | inl hm =>
      let ⟨m, hm, ht, hq, _⟩ := hm
      rw [ht] at hk
      rw [hq]
      exact h.root m hm hk
    | inr hm =>
      rw [hm] at hk
      exact absurd hn (by rw [hk]; exact fun h => nomatch h)

private theorem find_map_tag (x : Nat) {f : MiriTagEntry → MiriTagEntry}
    (hf : ∀ e, (f e).tag = e.tag) (G : List MiriTagEntry) :
    (miriFindTagEntry? x (G.map f)).isSome =
      (miriFindTagEntry? x G).isSome := by
  have h : miriFindTagEntry? x (G.map f) = (miriFindTagEntry? x G).map f :=
    foldl_map (s := Option.map f) (fun acc e => by
      rw [hf]
      cases Nat.beq e.tag x <;> rfl) G none
  rw [h]
  cases miriFindTagEntry? x G <;> rfl

private theorem entries_map {f : MiriTagEntry → MiriTagEntry}
    (hf : ∀ e, (f e).tag = e.tag) (G : List MiriTagEntry) :
    entries k (G.map f) = (entries k G).map f := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    have hm : (e :: G).map f = f e :: G.map f := rfl
    rw [hm]
    cases he : k e.tag with
    | true =>
      rw [entries_true he, entries_true (by rw [hf]; exact he), ih]
      rfl
    | false => rw [entries_false he, entries_false (by rw [hf]; exact he), ih]

/-- The states after a reborrow through a tag that `k` keeps. -/
theorem reborrow {A : List MiriTopoNode} (h : Junk k A) {parent new : Nat}
    (hp : k parent = true) (hn : k new = true)
    (hr : rooted (nodes k A) parent = true) (sifa : MiriSifa)
    (loc : MiriLocState) (G : List MiriTagEntry) :
    entries k (reborrowed A parent new sifa loc G) =
      reborrowed (nodes k A) parent new sifa loc (entries k G) := by
  unfold reborrowed
  rw [entries_snoc_true hn, (path h hp hr).1]
  exact congrArg (· ++ _) (entries_map (fun e => by
    cases miriNatListMem e.tag (miriAncestorPath (nodes k A) parent) <;> rfl) G)

theorem Stated.reborrow {A : List MiriTopoNode} {parent new : Nat}
    (hn : k new = true) {G : List MiriTagEntry} (h : Stated k A G)
    (sifa : MiriSifa) (loc : MiriLocState) :
    Stated k (miriInsertChildTopo A parent new)
      (reborrowed A parent new sifa loc G) := fun n hin c hc hk => by
  have hold : (miriFindTagEntry? c G).isSome = true := by
    cases mem_insert hin with
    | inl hm =>
      let ⟨m, hm, _, _, hch⟩ := hm
      cases hch c hc with
      | inl hc => exact h m hm c hc hk
      | inr hc => rw [hc.1, hn] at hk; cases hk
    | inr hm => rw [hm] at hc; cases hc
  unfold reborrowed
  rw [findEntry_snoc]
  cases Nat.beq new c with
  | true => rfl
  | false =>
    refine (find_map_tag c (fun e => ?_) G).trans hold
    cases miriNatListMem e.tag (miriAncestorPath A parent) <;> rfl

/-! ## Tags that become unused -/

theorem filter_filter (p q : Nat → Bool) : ∀ xs : List Nat,
    (xs.filter p).filter q = xs.filter fun x => p x && q x
  | [] => rfl
  | x :: xs => by
    have ih := filter_filter p q xs
    cases hp : p x with
    | false =>
      rw [filter_false hp, ih]
      exact (filter_false (p := fun x => p x && q x)
        (by rw [hp]; rfl)).symm
    | true =>
      rw [filter_true hp]
      cases hq : q x with
      | true =>
        rw [filter_true hq, ih]
        exact (filter_true (p := fun x => p x && q x)
          (by rw [hp, hq]; rfl)).symm
      | false =>
        rw [filter_false hq, ih]
        exact (filter_false (p := fun x => p x && q x)
          (by rw [hp, hq]; rfl)).symm

theorem nodes_nodes (p q : Nat → Bool) : ∀ A : List MiriTopoNode,
    nodes (fun x => p x && q x) A = nodes q (nodes p A)
  | [] => rfl
  | n :: A => by
    have ih := nodes_nodes p q A
    change (if p n.tag && q n.tag then cut (fun x => p x && q x) n ::
        nodes (fun x => p x && q x) A else nodes (fun x => p x && q x) A) =
      nodes q (if p n.tag then cut p n :: nodes p A else nodes p A)
    rw [ih]
    cases p n.tag with
    | false => rfl
    | true =>
      change _ = (if q n.tag then cut q (cut p n) :: nodes q (nodes p A)
        else nodes q (nodes p A))
      cases q n.tag with
      | false => rfl
      | true =>
        refine congrArg (· :: _) ?_
        exact congrArg (MiriTopoNode.mk n.tag n.parent)
          (filter_filter p q n.children).symm

theorem entries_entries (p q : Nat → Bool) : ∀ G : List MiriTagEntry,
    entries (fun x => p x && q x) G = entries q (entries p G)
  | [] => rfl
  | e :: G => by
    have ih := entries_entries p q G
    cases hp : p e.tag with
    | false =>
      rw [entries_false hp, ← ih]
      exact entries_false (by rw [hp]; rfl) G
    | true =>
      rw [entries_true hp]
      cases hq : q e.tag with
      | true =>
        rw [entries_true hq, ← ih]
        exact entries_true (by rw [hp, hq]; rfl) G
      | false =>
        rw [entries_false hq, ← ih]
        exact entries_false (by rw [hp, hq]; rfl) G

/-- The tags that are not in the list `D`. -/
@[expose] def without (D : List Nat) (x : Nat) : Bool := !miriNatListMem x D

section Names

variable {r : Nat → Nat}

private theorem filter_map (hr : Injective r) (D : List Nat) :
    ∀ xs : List Nat, (xs.map r).filter (without (D.map r)) =
      (xs.filter (without D)).map r
  | [] => rfl
  | x :: xs => by
    have ih := filter_map hr D xs
    have hx : without (D.map r) (r x) = without D x :=
      congrArg Bool.not (Rename.mem hr x D)
    cases hd : without D x with
    | true =>
      rw [hd] at hx
      rw [filter_true hd]
      exact (filter_true hx).trans (congrArg (_ :: ·) ih)
    | false =>
      rw [hd] at hx
      rw [filter_false hd]
      exact (filter_false hx).trans ih

theorem nodes_map (hr : Injective r) (D : List Nat) :
    ∀ T : List MiriTopoNode, nodes (without (D.map r)) (T.map (node r)) =
      (nodes (without D) T).map (node r)
  | [] => rfl
  | n :: T => by
    have ih := nodes_map hr D T
    have hx : without (D.map r) (node r n).tag = without D n.tag :=
      congrArg Bool.not (Rename.mem hr n.tag D)
    change (if without (D.map r) (node r n).tag then
        cut (without (D.map r)) (node r n) ::
          nodes (without (D.map r)) (T.map (node r))
      else nodes (without (D.map r)) (T.map (node r))) =
      (if without D n.tag then cut (without D) n :: nodes (without D) T
      else nodes (without D) T).map (node r)
    rw [hx, ih]
    cases without D n.tag with
    | false => rfl
    | true =>
      refine congrArg (· :: _) ?_
      exact congrArg (MiriTopoNode.mk (r n.tag) (n.parent.map r))
        (filter_map hr D n.children)

theorem entries_rename (hr : Injective r) (D : List Nat) :
    ∀ E : List MiriTagEntry, entries (without (D.map r)) (E.map (entry r)) =
      (entries (without D) E).map (entry r)
  | [] => rfl
  | e :: E => by
    have ih := entries_rename hr D E
    have hx : without (D.map r) (entry r e).tag = without D e.tag :=
      congrArg Bool.not (Rename.mem hr e.tag D)
    cases hd : without D e.tag with
    | true =>
      rw [hd] at hx
      rw [entries_true hd]
      exact (entries_true hx _).trans (congrArg (_ :: ·) ih)
    | false =>
      rw [hd] at hx
      rw [entries_false hd]
      exact (entries_false hx _).trans ih

/-- The nodes `D` of `T` come with all of their descendants, and the root is not
one of them. -/
@[expose] def closed (D : List Nat) (T : List MiriTopoNode) : Bool :=
  T.all fun n =>
    if without D n.tag then n.parent.all (without D)
    else n.parent.isSome && n.children.all fun c => !without D c

private theorem natMem {x : Nat} {xs : List Nat}
    (h : miriNatListMem x xs = true) : x ∈ xs := by
  have hinv : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc y => acc || Nat.beq x y) b = true →
        b = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun _ h => .inl h
    | cons y ys ih =>
      intro b h
      cases ih _ h with
      | inr h => exact .inr (.tail _ h)
      | inl h =>
        cases (bool_or_eq_true_iff _ _).mp h with
        | inl h => exact .inl h
        | inr h =>
          rw [nat_eq_of_beq h]
          exact .inr (.head _)
  cases hinv xs false h with
  | inl h => cases h
  | inr h => exact h

/-- The tags `D` can be left out, too. -/
theorem Junk.more (hr : Injective r) {A : List MiriTopoNode}
    (h : Junk k A) {T : List MiriTopoNode} (hT : nodes k A = T.map (node r))
    {D : List Nat} (hD : closed D T = true) :
    Junk (fun x => k x && without (D.map r) x) A := by
  have hw : ∀ i, without (D.map r) (r i) = without D i := fun i =>
    congrArg Bool.not (Rename.mem hr i D)
  have hnode : ∀ n, n ∈ A → k n.tag = true → ∃ t, t ∈ T ∧
      r t.tag = n.tag ∧ t.parent.map r = n.parent ∧
      t.children.map r = n.children.filter k := fun n hn hk => by
    have hin := mem_nodes hk hn
    rw [hT] at hin
    let ⟨t, ht, he⟩ := mem_map hin
    exact ⟨t, ht, congrArg MiriTopoNode.tag he, congrArg MiriTopoNode.parent he,
      congrArg MiriTopoNode.children he⟩
  have hall : ∀ t, t ∈ T → (if without D t.tag then
      t.parent.all (without D) else t.parent.isSome &&
        t.children.all fun c => !without D c) = true := fun t ht =>
    all_mem (p := fun n : MiriTopoNode => if without D n.tag then
      n.parent.all (without D) else n.parent.isSome &&
        n.children.all fun c => !without D c) hD ht
  exact {
    parent := fun n hn hk p hp => by
      have hk1 := bool_and_left hk
      have hk2 := bool_and_right hk
      rw [h.parent n hn hk1 p hp]
      let ⟨t, ht, htag, hpar, _⟩ := hnode n hn hk1
      have := hall t ht
      rw [← hw, htag, hk2, ite_true_of rfl] at this
      rw [hp] at hpar
      cases hq : t.parent with
      | none => rw [hq] at hpar; cases hpar
      | some q =>
        rw [hq] at hpar this
        cases hpar
        exact (hw q).trans this
    children := fun n hn hk c hc => by
      cases hk1 : k n.tag with
      | false => rw [h.children n hn hk1 c hc]; rfl
      | true =>
        rw [hk1] at hk
        cases hkc : k c with
        | false => rfl
        | true =>
          let ⟨t, ht, htag, _, hch⟩ := hnode n hn hk1
          have := hall t ht
          have hk : without (D.map r) n.tag = false := hk
          rw [← hw, htag, hk, ite_false_of (fun h => nomatch h)] at this
          have hin := mem_filter_of hc hkc
          rw [← hch] at hin
          let ⟨i, hi, he⟩ := mem_map hin
          rw [← he]
          exact (hw i).trans (bool_not_true_eq_false
            (all_mem (p := fun c => !without D c) (bool_and_right this) hi))
    root := fun n hn hk => by
      cases hk1 : k n.tag with
      | false => exact h.root n hn hk1
      | true =>
        rw [hk1] at hk
        let ⟨t, ht, htag, hpar, _⟩ := hnode n hn hk1
        have := hall t ht
        have hk : without (D.map r) n.tag = false := hk
        rw [← hw, htag, hk, ite_false_of (fun h => nomatch h)] at this
        have := bool_and_left this
        rw [← hpar]
        cases hq : t.parent with
        | none => rw [hq] at this; cases this
        | some _ => exact fun h => nomatch h }

theorem Stated.more (hr : Injective r) {A : List MiriTopoNode}
    {G : List MiriTagEntry} (h : Stated k A G) {E : List MiriTagEntry}
    (hE : entries k G = E.map (entry r)) {D : List Nat}
    (hD : (D.all fun i => (miriFindTagEntry? i E).isSome) = true) :
    Stated (fun x => k x && without (D.map r) x) A G := fun n hn c hc hk => by
  cases hkc : k c with
  | false => exact h n hn c hc hkc
  | true =>
    have hk : (k c && without (D.map r) c) = false := hk
    rw [hkc] at hk
    let ⟨i, hi, he⟩ := mem_map (natMem (bool_not_false_eq_true
      (b := miriNatListMem c (D.map r)) hk))
    have := all_mem (p := fun i => (miriFindTagEntry? i E).isSome) hD hi
    rw [← findEntry hkc, hE, ← he, Rename.findEntry hr]
    cases hf : miriFindTagEntry? i E with
    | none => rw [hf] at this; cases this
    | some _ => rfl

theorem has_map (hr : Injective r) (x : Nat) (T : List MiriTopoNode) :
    has (r x) (T.map (node r)) = has x T := by
  unfold has
  rw [Rename.find hr]
  cases miriFindTopoNode? x T <;> rfl

theorem climbs_map (hr : Injective r) (T : List MiriTopoNode) (x : Nat) :
    ∀ m, climbs (T.map (node r)) (r x) m =
      ((climbs T x m).1.map r, (climbs T x m).2.map r)
  | 0 => rfl
  | m + 1 => by
    have hs : ∀ (T : List MiriTopoNode) (x : Nat),
        climbs T x (m + 1) = climb T (climbs T x m) := fun _ _ => rfl
    rw [hs, hs, climbs_map hr T x m]
    cases climbs T x m with
    | mk xs o =>
      cases o with
      | none => rfl
      | some cur =>
        dsimp only [climb, Option.map]
        rw [Rename.find hr]
        cases miriFindTopoNode? cur T <;> rfl

theorem rooted_map (hr : Injective r) (T : List MiriTopoNode) (x : Nat) :
    rooted (T.map (node r)) (r x) = rooted T x := by
  unfold rooted
  rw [map_length, climbs_map hr]
  cases (climbs T x T.length).2 <;> rfl

private theorem all_map {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ xs : List α, (xs.map f).all p = xs.all fun x => p (f x)
  | [] => rfl
  | x :: xs => congrArg (p (f x) && ·) (all_map f p xs)

private theorem all_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) :
    ∀ xs : List α, xs.all p = xs.all q
  | [] => rfl
  | x :: xs => by
    change (p x && xs.all p) = (q x && xs.all q)
    rw [h x, all_congr h xs]

theorem shaped_map (hr : Injective r) :
    ∀ T : List MiriTopoNode, shaped (T.map (node r)) = shaped T
  | [] => rfl
  | n :: T => by
    change ((n.children.map r).all (fun c => has c (T.map (node r))) &&
      !has (r n.tag) (T.map (node r)) && shaped (T.map (node r))) = _
    rw [shaped_map hr T, has_map hr, all_map,
      all_congr (fun c => has_map hr c T)]
    rfl

/-! ## What a proof sees -/

/-- A proof uses the tree `T` instead of `A`. It has the tags that `k` keeps,
and `r` gives their names in `A`. No number names a tag that `k` leaves out. -/
structure Sees (r : Nat → Nat) (T : List MiriTopoNode) (k : Nat → Bool)
    (A : List MiriTopoNode) : Prop where
  names : Injective r
  nodes : nodes k A = T.map (node r)
  junk : Junk k A
  kept : ∀ i, k (r i) = true

/-- The states `E` of a byte are those in `G` of the tags in the proof. -/
structure SeesStates (r : Nat → Nat) (k : Nat → Bool) (A : List MiriTopoNode)
    (E G : List MiriTagEntry) : Prop where
  entries : entries k G = E.map (entry r)
  stated : Stated k A G

/-- The tree is one that `miriInsertChildTopo` makes, and it has `x`. -/
@[expose] def usable (T : List MiriTopoNode) (x : Nat) : Bool :=
  has x T && rooted T x && shaped T

variable {T : List MiriTopoNode} {A : List MiriTopoNode}
  {E G : List MiriTagEntry}

theorem Sees.has (h : Sees r T k A) (i : Nat) :
    Prune.has (r i) A = Prune.has i T := by
  rw [← has_map h.names i T, ← h.nodes]
  unfold Prune.has
  rw [find (h.kept i)]
  cases miriFindTopoNode? (r i) A <;> rfl

private theorem Sees.usable (h : Sees r T k A) {x : Nat}
    (hu : usable T x = true) : k (r x) = true ∧
      rooted (Prune.nodes k A) (r x) = true ∧
        shaped (Prune.nodes k A) = true := by
  have h1 := bool_and_left hu
  rw [h.nodes, rooted_map h.names, shaped_map h.names]
  exact ⟨h.kept x, bool_and_right h1, bool_and_right hu⟩

private theorem Sees.all_kept (h : Sees r T k A) (P : List Nat) :
    ∀ y, y ∈ P.map r → k y = true := fun y hy => by
  let ⟨i, _, he⟩ := mem_map hy
  rw [← he]
  exact h.kept i

/-- An access that is permitted in the proof is permitted. -/
theorem Sees.access (h : Sees r T k A) {P : List Nat} {x : Nat}
    (hu : usable T x = true)
    (hs : SeesStates r k A E G) {kind : MiriAccessKind} {mode : MiriVisitMode}
    {seg : MiriSegment}
    (he : miriPerformSegmentAccess T P x kind mode ⟨0, 0, E⟩ = .ok seg) :
    ∃ G', (∀ o n, miriPerformSegmentAccess A (P.map r) (r x) kind mode
        ⟨o, n, G⟩ = .ok ⟨o, n, G'⟩) ∧ SeesStates r k A seg.entries G' := by
  let ⟨hx, hr, hsh⟩ := h.usable hu
  have he := Rename.access h.names he 0 0
  rw [← h.nodes, ← hs.entries] at he
  let ⟨G', h1, h2, h3⟩ :=
    Prune.access h.junk (h.all_kept P) hx hr hsh hs.stated he
  exact ⟨G', h1, h2, h3⟩

theorem Sees.release (h : Sees r T k A) {P : List Nat} {x : Nat}
    (hu : usable T x = true)
    (hs : SeesStates r k A E G) {seg : MiriSegment}
    (he : releaseSegment T P x ⟨0, 0, E⟩ = .ok seg) :
    ∃ G', (∀ o n, releaseSegment A (P.map r) (r x) ⟨o, n, G⟩ =
        .ok ⟨o, n, G'⟩) ∧ SeesStates r k A seg.entries G' := by
  let ⟨hx, hr, hsh⟩ := h.usable hu
  have he := Rename.release h.names he 0 0
  rw [← h.nodes, ← hs.entries] at he
  let ⟨G', h1, h2, h3⟩ :=
    Prune.release h.junk (h.all_kept P) hx hr hsh hs.stated he
  exact ⟨G', h1, h2, h3⟩

theorem Sees.insert (h : Sees r T k A) (parent new : Nat) :
    Sees r (miriInsertChildTopo T parent new) k
      (miriInsertChildTopo A (r parent) (r new)) where
  names := h.names
  nodes := by rw [Prune.insert (h.kept new), h.nodes, Rename.insert h.names]
  junk := h.junk.insert (h.kept parent) (h.kept new)
  kept := h.kept

theorem SeesStates.reborrow (h : Sees r T k A) (hs : SeesStates r k A E G)
    {parent : Nat} (hu : Prune.usable T parent = true) (new : Nat)
    (sifa : MiriSifa) (loc : MiriLocState) :
    SeesStates r k (miriInsertChildTopo A (r parent) (r new))
      (reborrowed T parent new sifa loc E)
      (reborrowed A (r parent) (r new) sifa loc G) := by
  let ⟨hp, hr, _⟩ := h.usable hu
  refine ⟨?_, hs.stated.reborrow (h.kept new) sifa loc⟩
  rw [Prune.reborrow h.junk hp (h.kept new) hr, h.nodes, hs.entries,
    Rename.reborrow h.names]

/-- What the names of the tags in `T` are does not matter for others. -/
theorem nodes_names {r' : Nat → Nat} : ∀ {T : List MiriTopoNode},
    (∀ n, n ∈ T → r' n.tag = r n.tag ∧ n.parent.map r' = n.parent.map r ∧
      n.children.map r' = n.children.map r) →
    T.map (node r') = T.map (node r)
  | [], _ => rfl
  | n :: T, h => by
    let ⟨h1, h2, h3⟩ := h n (.head _)
    have ih := nodes_names fun m hm => h m (.tail _ hm)
    change node r' n :: T.map (node r') = node r n :: T.map (node r)
    rw [ih]
    unfold node
    rw [h1, h2, h3]

/-! ## Numbers that a proof uses again -/

/-- The tags of `T` above `m`. -/
@[expose] def above (m : Nat) (T : List MiriTopoNode) : List Nat :=
  (T.map (·.tag)).filter fun i => Nat.blt m i

/-- The tags of `T` above `m` are at most `m + d`, and leaving them out also
leaves out every mention of them. -/
@[expose] def forgettable (m d : Nat) (T : List MiriTopoNode)
    (E : List MiriTagEntry) : Bool :=
  closed (above m T) T &&
  (above m T).all (fun i => Nat.blt m i && Nat.ble i (m + d) &&
    (miriFindTagEntry? i E).isSome) &&
  (nodes (without (above m T)) T).all (fun n => Nat.ble n.tag m &&
    n.parent.all (Nat.ble · m) && n.children.all (Nat.ble · m)) &&
  (entries (without (above m T)) E).all fun e => Nat.ble e.tag m

/-- The names after `d` numbers from `m` on are not used any more. Number `m`
stands for the tag after them. -/
@[expose] def skip (m d : Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  if Nat.blt i m then r i else r (i + d)

theorem skip_injective {m d : Nat} (h : Injective r) :
    Injective (skip m d r) := fun a b => by
  have hlow : ∀ {i}, Nat.blt i m = true → skip m d r i = r i := fun hi => by
    unfold skip
    rw [hi, ite_true_of rfl]
  have hhigh : ∀ {i}, Nat.blt i m = false → skip m d r i = r (i + d) :=
    fun hi => by
      unfold skip
      rw [hi, ite_false_of (fun h => nomatch h)]
  have hne : ∀ {i j}, Nat.blt i m = true → Nat.blt j m = false →
      Nat.beq i (j + d) = false ∧ Nat.beq i j = false := fun hi hj => by
    have hi := (nat_blt_iff _ _).mp hi
    have hj := (nat_blt_false_iff _ _).mp hj
    exact ⟨bool_eq_false_of_ne_true fun h => by
        rw [nat_eq_of_beq h] at hi
        exact absurd (Nat.lt_of_lt_of_le hi (Nat.le_trans hj
          (Nat.le_add_right _ d))) (Nat.lt_irrefl _),
      bool_eq_false_of_ne_true fun h => by
        rw [nat_eq_of_beq h] at hi
        exact absurd (Nat.lt_of_lt_of_le hi hj) (Nat.lt_irrefl _)⟩
  have hsymm : ∀ i j, Nat.beq i j = Nat.beq j i := fun i j => by
    cases hb : Nat.beq j i with
    | true => rw [nat_eq_of_beq hb]; exact nat_beq_refl _
    | false =>
      refine bool_eq_false_of_ne_true fun h => ?_
      rw [nat_eq_of_beq h, nat_beq_refl] at hb
      cases hb
  cases ha : Nat.blt a m with
  | true =>
    cases hb : Nat.blt b m with
    | true => rw [hlow ha, hlow hb]; exact h a b
    | false =>
      rw [hlow ha, hhigh hb, h, (hne ha hb).1, (hne ha hb).2]
  | false =>
    cases hb : Nat.blt b m with
    | true =>
      rw [hhigh ha, hlow hb, h, hsymm, (hne hb ha).1, hsymm, (hne hb ha).2]
    | false =>
      rw [hhigh ha, hhigh hb, h]
      cases hab : Nat.beq a b with
      | true => rw [nat_eq_of_beq hab]; exact nat_beq_refl _
      | false =>
        refine bool_eq_false_of_ne_true fun h => ?_
        rw [Nat.add_right_cancel (nat_eq_of_beq h), nat_beq_refl] at hab
        cases hab

/-- A proof can go on without the tags above `m`. -/
theorem Sees.forget (h : Sees r T k A) {m d : Nat} {E : List MiriTagEntry}
    (hf : forgettable m d T E = true) {r' : Nat → Nat}
    (hr' : ∀ i, r' i = skip (m + 1) d r i) :
    Sees r' (Prune.nodes (without (above m T)) T)
      (fun x => k x && without ((above m T).map r) x) A where
  names a b := by rw [hr', hr']; exact skip_injective h.names a b
  nodes := by
    rw [nodes_nodes, h.nodes, nodes_map h.names]
    refine (nodes_names fun n hn => ?_).symm
    have hle := all_mem (p := fun n : MiriTopoNode => Nat.ble n.tag m &&
      n.parent.all (Nat.ble · m) && n.children.all (Nat.ble · m))
      (bool_and_right (bool_and_left hf)) hn
    have hlow : ∀ i, Nat.ble i m = true → r' i = r i := fun i hi => by
      rw [hr']
      unfold skip
      rw [show Nat.blt i (m + 1) = true from hi, ite_true_of rfl]
    refine ⟨hlow _ (bool_and_left (bool_and_left hle)), ?_, ?_⟩
    · have hp := bool_and_right (bool_and_left hle)
      cases hq : n.parent with
      | none => rfl
      | some p => rw [hq] at hp; exact congrArg some (hlow p hp)
    · have hc := bool_and_right hle
      have hmap : ∀ xs : List Nat, xs.all (Nat.ble · m) = true →
          xs.map r' = xs.map r := fun xs => by
        induction xs with
        | nil => exact fun _ => rfl
        | cons x xs ih =>
          intro h
          change r' x :: xs.map r' = r x :: xs.map r
          rw [hlow x (bool_and_left h), ih (bool_and_right h)]
      exact hmap _ hc
  junk := h.junk.more h.names h.nodes
    (bool_and_left (bool_and_left (bool_and_left hf)))
  kept i := by
    have hD := bool_and_right (bool_and_left (bool_and_left hf))
    have hout : ∀ j, (Nat.blt m j && Nat.ble j (m + d)) = false →
        without ((above m T).map r) (r j) = true := fun j hj => by
      have hw : without ((above m T).map r) (r j) = without (above m T) j :=
        congrArg Bool.not (Rename.mem h.names j _)
      rw [hw]
      unfold without
      cases hm : miriNatListMem j (above m T) with
      | false => rfl
      | true =>
        have := bool_and_left (all_mem (p := fun i => Nat.blt m i &&
          Nat.ble i (m + d) && (miriFindTagEntry? i E).isSome) hD (natMem hm))
        rw [hj] at this
        cases this
    change (k (r' i) && without ((above m T).map r) (r' i)) = true
    rw [hr']
    unfold skip
    have hle : Nat.blt i (m + 1) = Nat.ble i m := rfl
    rw [hle]
    cases hi : Nat.ble i m with
    | true =>
      rw [ite_true_of rfl, h.kept, hout i]
      · rfl
      · rw [nat_blt_false ((nat_ble_iff _ _).mp hi)]
        rfl
    | false =>
      rw [ite_false_of (fun h => nomatch h), h.kept, hout (i + d)]
      · rfl
      · rw [nat_ble_false (Nat.add_lt_add_right
          ((nat_ble_false_iff _ _).mp hi) d), Bool.and_false]

theorem SeesStates.forget (h : Sees r T k A) (hs : SeesStates r k A E G)
    {m d : Nat} (hf : forgettable m d T E = true) {r' : Nat → Nat}
    (hr' : ∀ i, r' i = skip (m + 1) d r i) :
    SeesStates r' (fun x => k x && without ((above m T).map r) x) A
      (Prune.entries (without (above m T)) E) G where
  entries := by
    rw [entries_entries, hs.entries, entries_rename h.names]
    have hle := bool_and_right hf
    have hmap : ∀ E : List MiriTagEntry, (E.all fun e => Nat.ble e.tag m) =
        true → E.map (entry r) = E.map (entry r') := fun E => by
      induction E with
      | nil => exact fun _ => rfl
      | cons e E ih =>
        intro h
        change entry r e :: E.map (entry r) = entry r' e :: E.map (entry r')
        rw [ih (bool_and_right h)]
        refine congrArg (· :: _) ?_
        unfold entry
        rw [hr']
        unfold skip
        have hle : Nat.blt e.tag (m + 1) = true :=
          bool_and_left (a := Nat.ble e.tag m) h
        rw [hle, ite_true_of rfl]
    exact hmap _ hle
  stated := hs.stated.more h.names hs.entries (by
    have hall : ∀ xs : List Nat, (xs.all fun i => Nat.blt m i &&
        Nat.ble i (m + d) && (miriFindTagEntry? i E).isSome) = true →
        (xs.all fun i => (miriFindTagEntry? i E).isSome) = true := fun xs => by
      induction xs with
      | nil => exact fun _ => rfl
      | cons x xs ih =>
        intro h
        change ((miriFindTagEntry? x E).isSome && xs.all _) = true
        rw [ih (bool_and_right h)]
        exact (Bool.and_true _).trans (bool_and_right (bool_and_left h))
    exact hall _ (bool_and_right (bool_and_left (bool_and_left hf))))

end Names

end Anneal.MiriTreeBorrows.Prune

end
