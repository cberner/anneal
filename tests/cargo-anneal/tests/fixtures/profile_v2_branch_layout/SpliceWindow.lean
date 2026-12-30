-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceGroups
import SpliceArrays

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

-- As the splice moves up, the rows of untouched siblings move from
-- the outside lists into the current subtree. A new key has a lower
-- witness in the old subtree whenever there is a left sibling. The
-- upper witness can lie in a later subtree, past a stale separator.
structure Window (c : Config) (old rows earlier later : List Entry) : Prop where
  kept : ∀ x, x ∈ old → x ∈ rows
  added : ∀ x, x ∈ rows → x ∈ old ∨
    (earlier ≠ [] → ∃ y, y ∈ old ∧ c.lt y.1 x.1) ∧
    (∀ y, y ∈ later → c.lt x.1 y.1)

variable {c : Config} {d : Directory} {s : Store} {h : Nat} {t : View}
  {f : Slot} {pins : List Page} {old rows earlier later l r : List Entry}
  {tag : Option Bytes} {hi : List Bytes} {k : Bytes}

theorem Window.start {g : Gap} {b : Batch} (input : b.Inputs d s)
    (gap : Cursor b d s g) :
    Window b.c (g.left ++ g.right) g.buffer g.earlier g.later := by
  let ⟨_, _, eq, first, before, _⟩ := gap
  have asc := input.sizes.2.2.1
  rw [eq, Gap.buffer, List.append_assoc] at asc
  constructor
  · intro x m
    cases List.mem_append.mp m with
    | inl left => exact List.mem_append_left _ (List.mem_append_left _ left)
    | inr right => exact List.mem_append_right _ right
  · intro x m
    cases List.mem_append.mp m with
    | inr right => exact .inl (List.mem_append_right _ right)
    | inl left =>
      cases List.mem_append.mp left with
      | inl prev => exact .inl (List.mem_append_left _ prev)
      | inr add =>
        refine .inr ⟨?_, before x add⟩
        intro prior
        obtain ⟨y, m⟩ := List.exists_mem_of_ne_nil _ (fun e => prior (first e))
        exact ⟨y, List.mem_append_left _ m,
          MapProof.across asc m (List.mem_append_left _ add)⟩

theorem Window.widen (w : Window c old rows (earlier ++ l) (r ++ later)) :
    Window c (l ++ old ++ r) (l ++ rows ++ r) earlier later := by
  constructor
  · intro x m
    cases List.mem_append.mp m with
    | inr endAt => exact List.mem_append_right _ endAt
    | inl pre =>
      apply List.mem_append_left
      exact List.mem_append.mpr ((List.mem_append.mp pre).imp id (w.kept _))
  · intro x m
    cases List.mem_append.mp m with
    | inr endAt => exact .inl (List.mem_append_right _ endAt)
    | inl pre =>
      cases List.mem_append.mp pre with
      | inl left =>
        exact .inl (List.mem_append_left _ (List.mem_append_left _ left))
      | inr mid =>
        cases w.added x mid with
        | inl was =>
          exact .inl (List.mem_append_left _ (List.mem_append_right _ was))
        | inr fresh =>
          refine .inr ⟨?_, fun y m => fresh.2 y (List.mem_append_right _ m)⟩
          intro prior
          let ⟨y, was, lt⟩ := fresh.1 fun e =>
            prior (List.append_eq_nil_iff.mp e).1
          exact ⟨y, List.mem_append_left _ (List.mem_append_right _ was), lt⟩

theorem Window.lower (w : Window c old rows earlier later) (tr : Transitive c)
    (prior : earlier ≠ []) (low : ∀ x, x ∈ old → c.lt k x.1) :
    ∀ x, x ∈ rows → c.lt k x.1 := by
  intro x m
  cases w.added x m with
  | inl was => exact low _ was
  | inr fresh =>
    let ⟨y, was, lt⟩ := fresh.1 prior
    exact tr _ _ _ (low _ was) lt

theorem Window.before (w : Window c old rows earlier later)
    {y : Entry} (m : y ∈ later)
    (high : ∀ x, x ∈ old → c.lt x.1 y.1) :
    ∀ x, x ∈ rows → c.lt x.1 y.1 := by
  intro x found
  exact (w.added x found).elim (high x) fun fresh => fresh.2 _ m

-- To patch a separator we need the actual maximum. To leave it in
-- place we need only show every replacement row routes to its left.
def Edge (c : Config) (old rows : List Entry) (hi : List Bytes)
    (tag : Option Bytes) :=
  ∀ k, hi.head? = some k → Upper c old k →
    Upper c rows (tag.getD k) ∧
      (tag = none ∨ ∃ x, x ∈ rows ∧ x.1 = tag.getD k)

theorem Carry.patch (carry : Carry c old rows tag) :
    Edge c old rows hi tag := by
  intro k _ high
  cases tag with
  | none => exact ⟨carry _ high, .inl rfl⟩
  | some key => exact ⟨carry.1, .inr carry.2⟩

theorem Carry.redirect {cmp : Compare} (carry : Carry c old rows tag)
    (ord : KeyOrder c cmp)
    (route : ∀ j k, tag = some j → hi.head? = some k → j = k ∨ c.lt j k) :
    Edge c old rows hi none := by
  intro k bound high
  refine ⟨?_, .inl rfl⟩
  change Upper c rows k
  cases tag with
  | none => exact carry _ high
  | some j =>
    cases route j k rfl bound with
    | inl eq => exact eq ▸ carry.1
    | inr lt => exact fun x m => .inr (across ord (carry.1 x m) lt)

theorem rowsLive {vs : List View} (live : Spec.live vs) (someView : vs ≠ []) :
    contents vs ≠ [] := by
  let ⟨v, m⟩ := List.exists_mem_of_ne_nil _ someView
  let ⟨x, found⟩ := List.exists_mem_of_ne_nil _ (live v m)
  exact List.ne_nil_of_mem (memberRows m found)

theorem leftOf (tr : Transitive c) {a b : Bytes}
    (lt : c.lt a b) (high : b = k ∨ c.lt b k) : c.lt a k := by
  cases high with
  | inl eq => exact eq ▸ lt
  | inr upper => exact tr _ _ _ lt upper

-- If the parent still has a right sibling of the replaced child,
-- its maximum is unchanged. Otherwise a new maximum also bounds all
-- the untouched children on the left and must be passed up again.
theorem Carry.parent (carry : Carry c f.v.rows rows tag)
    (tr : Transitive c) (slot : f.Open c d pins h t)
    (w : Window c f.v.rows rows (earlier ++ contents f.l)
      (contents f.r ++ later)) :
    Carry c t.rows (f.surround rows) (lifted tag f.hi) := by
  have asc := slot.asc
  rw [slot.rows] at asc ⊢
  unfold Slot.surround at asc ⊢
  cases eq : f.hi with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero
      (slot.right.trans (congrArg List.length eq))
    rw [empty, show contents [] = [] from rfl, List.append_nil] at asc ⊢
    rw [List.append_nil, lifted]
    cases tag with
    | none =>
      intro k high x m
      cases List.mem_append.mp m with
      | inl left => exact high _ (List.mem_append_left _ left)
      | inr mid =>
        exact carry k (fun _ found =>
          high _ (List.mem_append_right _ found)) x mid
    | some k =>
      let ⟨high, x, mem, same⟩ := carry
      refine ⟨?_, x, List.mem_append_right _ mem, same⟩
      intro y m
      cases List.mem_append.mp m with
      | inl left =>
        let ⟨z, old⟩ := List.exists_mem_of_ne_nil _ slot.child.rows
        exact .inr (leftOf tr (MapProof.across asc left old)
          (high z (w.kept z old)))
      | inr mid => exact high y mid
  | cons key ks =>
    have live : Spec.live f.r := fun u m =>
      slot.live u (Slot.other (List.mem_append_right _ m))
    have many : f.r ≠ [] := by
      have size := slot.right
      rw [eq] at size
      intro empty
      rw [empty] at size
      cases size
    let ⟨y, found⟩ := List.exists_mem_of_ne_nil _ (rowsLive live many)
    have laterRow := w.before (List.mem_append_left _ found) fun x m =>
      MapProof.across asc (List.mem_append_right _ m) found
    intro k high x m
    cases List.mem_append.mp m with
    | inr right => exact high _ (List.mem_append_right _ right)
    | inl pre =>
      cases List.mem_append.mp pre with
      | inl left =>
        exact high _ (List.mem_append_left _ (List.mem_append_left _ left))
      | inr mid =>
        exact .inr (leftOf tr (laterRow x mid)
          (high y (List.mem_append_right _ found)))

end TreeEdit.Flush
