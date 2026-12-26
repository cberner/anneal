-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InPlaceSpec
import FlowSequence
import RedirectEqual

namespace TreeFlow.InPlace
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

theorem hit {c : Config} {p : Page} {page key value k prev : Bytes} {i : Nat}
    (tag : page.head? = some 1) (len : value.length ≤ prev.length) :
    Hit c p page key value i k prev := by
  cases page with
  | nil => contradiction
  | cons x page =>
    cases tag
    have pos := Nat.succ_pos page.length
    refine .call rfl (.call rfl (.jump rfl (.call rfl (.check rfl pos (.jump rfl
      (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.yes rfl len (.trim [2, 4, 23] ?_))))))))))))))))))
    exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.jump rfl (.done rfl rfl)))))))

theorem follow (a : Branch) (key value : Bytes) (i : Nat) (child : Page)
    (tag : a.page.head? = some 2) : Follow a key value i child := by
  cases a with
  | mk c p page ps ks =>
    cases page with
    | nil => contradiction
    | cons x page =>
      cases tag
      have pos := Nat.succ_pos page.length
      refine .call rfl (.call rfl (.jump rfl (.call rfl (.check rfl pos (.jump rfl
        (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.call rfl (.jump rfl (.jump rfl
        (.trim [2, 59, 60, 65] ?_)))))))))))))))
      exact .call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))

variable {c : Config} {d : Directory} {s : Store} {p : Page} {l r : List Entry}
  {k prev v page : Bytes}

theorem prepare (support : Supported c) (base : Present c s d)
    (found : d p = some (.leaf (l ++ (k, prev) :: r)))
    (width : LeafEdit.accepts c.valueWidth v) (len : v.length ≤ prev.length) :
    Prepared c d (Path.requests v (.hit p page l r k prev)) := by
  let xs := l ++ (k, prev) :: r
  have valid : leaf c s p xs := base _ _ found
  let ⟨_, _, _, _, fits, _, ok, _⟩ := valid
  rw [Path.requests]
  by_cases same : v.length = prev.length
  · rw [ite_eq_left same]
    exact ⟨⟨.inr rfl, ok, rfl, found, same⟩, trivial⟩
  rw [ite_eq_right same]
  let ⟨buf, saved, extent, _⟩ := leafBuffer support valid
  have cap := (LeafEdit.positions valid saved).2.2.1
  have small : leafSize c xs < 4294967296 := by
    rw [LeafEdit.size_eq]
    cases eq : c.valueWidth with
    | none => rw [eq] at fits; exact fits
    | some w =>
      rw [eq] at fits
      have mem : prev ∈ xs.map Prod.snd := by
        unfold xs
        rw [List.map_append, List.map_cons]
        exact List.mem_append_right _ (.head _)
      exact False.elim (same ((width _ eq).trans (fits _ mem).symm))
  rw [extent] at cap
  exact ⟨⟨found, width, Nat.add_le_add cap len,
    Nat.add_lt_add_of_lt_of_le small len⟩, trivial⟩

def Preserves (d : Directory) (rs : List Request) :=
  ∀ p ps ks, d p = some (.branch ps ks) →
    final d rs p = some (.branch ps ks)

theorem preserve (found : d p = some (.leaf (l ++ (k, prev) :: r))) :
    Preserves d (Path.requests v (.hit p page l r k prev)) := by
  intro q ps ks was
  have ne : q ≠ p := by
    intro same
    rw [same, found] at was
    cases was
  rw [Path.requests]
  by_cases same : v.length = prev.length
  · rw [ite_eq_left same]
    exact (away _ _ ne).trans was
  rw [ite_eq_right same]
  exact (away _ _ ne).trans was

end TreeFlow.InPlace

namespace TreeFlow.InPlace
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

variable {c : Config} {d : Directory} {s : Store} {own : Page → Prop}

theorem path (pages : PageLog.Law) (support : Supported c) (free : Disjoint d)
    (base : Present c s d) (key v : Bytes) (width : LeafEdit.accepts c.valueWidth v)
    (t : Path) (ok : t.Open d s own v) :
    t.Returned c key v ∧ Prepared c d (t.requests v) ∧ Preserves d (t.requests v) := by
  induction t with
  | hit p page l r k prev =>
    let ⟨_, saved, found, len⟩ := ok
    have fields := leafFields pages support free base found saved
    exact ⟨⟨(entry fields atIndex).1, hit fields.header.kind len⟩,
      prepare support base found width len, preserve found⟩
  | child p page ps ks i t ih =>
    let ⟨_, saved, found, pos, next⟩ := ok
    let a : Branch := ⟨c, p, page, ps, ks⟩
    have read : a.Access := access pages support free base found saved
    let ⟨_, _, _, reader, _⟩ := read
    let ⟨hi, valid, same⟩ := currentChild base found pos
    let ⟨steps, done, held⟩ := ih next
    have original := held _ _ _ found
    refine ⟨⟨read, follow a _ _ _ _ reader.fields.header.kind, steps⟩,
      preparedAppend done ⟨⟨original, hi, valid⟩, trivial⟩, ?_⟩
    intro q qs ms was
    rw [Path.requests, finalAppend, final, final, PageLog.advance, expected, same]
    rcases comparePages q p with atRoot | atRoot
    · rw [atRoot, here]
      rw [atRoot, found] at was
      exact was
    rw [away _ _ atRoot]
    exact held _ _ _ was

theorem law (pages : PageLog.Law) : Law := by
  intro c d s own key v t support free base width ok
  let ⟨calls, ready, hold⟩ := path pages support free base key v width t ok
  exact ⟨calls, verified pages support free base ready, hold⟩

end TreeFlow.InPlace
