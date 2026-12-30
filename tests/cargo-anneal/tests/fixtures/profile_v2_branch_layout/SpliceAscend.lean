-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplicePartition
import SpliceSpine

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

variable {c : Config} {d e : Directory} {cmp : Compare} {f : Slot} {t : View}
  {h : Nat} {pins : List Page} {a : Frame} {rows earlier later : List Entry}
  {xs : List Arm} {x : Arm} {tag : Option Bytes}

theorem shortcut (align : Aligned a f) (slot : f.Open c d pins h t)
    (routes : ∀ k j, a.routes k j = true ↔ k = j ∨ c.lt k j)
    (eq : (a.routeAt xs).2 = some (x, tag)) :
    xs = [x] ∧ tag = lifted x.k f.hi ∧
    ∀ j k, x.k = some j → f.hi.head? = some k → j = k ∨ c.lt j k := by
  match xs with
  | [] => cases eq
  | _ :: _ :: _ => cases eq
  | [y] =>
    rw [Frame.routeAt, Frame.decideOne, align.stored slot] at eq
    cases hi : f.hi with
    | nil =>
      rw [hi] at eq
      cases eq
      exact ⟨rfl, rfl, fun _ _ _ bad => nomatch bad⟩
    | cons k rest =>
      rw [hi] at eq
      cases bound : y.k with
      | none =>
        rw [bound] at eq
        cases eq
        exact ⟨rfl, rfl, fun _ _ bad _ => nomatch bound.symm.trans bad⟩
      | some j =>
        rw [bound] at eq
        dsimp only [List.head?] at eq
        cases route : a.routes j k with
        | false => rw [route] at eq; cases eq
        | true =>
          rw [route] at eq
          cases eq
          refine ⟨rfl, rfl, ?_⟩
          intro b l key stored
          cases Option.some.inj (bound.symm.trans key)
          cases stored
          exact (routes _ _).mp route

theorem redirect (align : Aligned a f) (slot : f.Open c d pins h t)
    (ord : KeyOrder c cmp) (kept : f.Kept c e [] h)
    (w : Window c f.v.rows rows
      (earlier ++ contents f.l) (contents f.r ++ later))
    (made : Group c e h [x] rows) (edge : Edge c f.v.rows rows f.hi none)
    (wrote : e ((a.redir x).returned a.own) =
      some (Node.branch (a.p.a.ps.set a.p.i x.p) a.p.a.ks)) :
    Group c e (h + 1) (a.direct x tag).nodes (f.surround rows) := by
  have forest := made.replace ord slot kept w edge
  have high : patched none f.hi = f.hi := by cases f.hi <;> rfl
  rw [high] at forest
  have length : (f.l.map View.root).length = a.p.i :=
    (List.length_map _).trans align.slot
  rw [← align.links, ← align.bounds, Slot.pages, Slot.views,
    List.map_append, List.map_cons, List.set_append_right _ _
    (Nat.le_of_eq length), length, Nat.sub_self] at wrote
  change Forest _ _ _ _ (_ ++ [_] ++ _) (f.lo ++ [] ++ _) _ at forest
  rw [List.append_nil, List.append_assoc] at forest
  exact single _ (forest.branch wrote (fun m => nomatch m))

theorem ascendOne (ord : KeyOrder c cmp) (align : Aligned a f)
    (slot : f.Open c d pins h t)
    (routes : ∀ k j, a.routes k j = true ↔ k = j ∨ c.lt k j)
    (config : a.p.c = c) (valid : a.p.Valid)
    (compact : Repack.Compact c xs) (applied : Applied e a xs)
    (kept : f.Kept c e [] h)
    (runs : ∀ xs, 2 ≤ xs.length → FillBounds.BranchRun c xs)
    (w : Window c f.v.rows rows
      (earlier ++ contents f.l) (contents f.r ++ later))
    (made : Group c e h xs rows)
    (bound : Carry c f.v.rows rows (Level.right xs).k) :
    let out := (a.action xs).nodes
    Group c e (h + 1) out (f.surround rows) ∧
      Carry c t.rows (f.surround rows) (Level.right out).k := by
  have parent := bound.parent ord.trans slot w
  unfold Frame.action
  unfold Applied at applied
  cases eq : (a.routeAt xs).2 with
  | some pair =>
    obtain ⟨x, tag⟩ := pair
    rw [eq] at applied
    obtain ⟨rfl, rfl, fits⟩ := shortcut align slot routes eq
    exact ⟨redirect align slot ord kept w made (bound.redirect ord fits)
      applied, parent⟩
  | none =>
    rw [eq] at applied
    subst c
    let ⟨ps, ks, last⟩ := align.children slot made.live
    have forest : Group a.p.c e h (Repack.children a.p xs)
        (f.surround rows) := by
      rw [Group, ps, ks]
      exact made.replace ord slot kept w bound.patch
    let ⟨next, key⟩ := promote (gs := a.supply) ord.trans
      (runs _ (Repack.formed valid compact).2) forest applied
    rw [last] at key
    exact ⟨next, key.symm ▸ parent⟩

-- Read ancestors in the same order as ascendPath. The tree gets one
-- level taller per saved frame. An unbounded last slot passes the
-- maximum onward even when the frame redirects just one child.
theorem ascend {H i : Nat} {s : Store} {top v : View} {path fs : List Frame}
    {log : List Request} {ids : List Page}
    (ord : KeyOrder c cmp) (init : Starts c d s H top)
    (saved : Saved c s H top h v fs earlier later)
    (openPath : Open c d s fs) (inside : Inside ids v (visited fs))
    (protect : Cascade.Protect d log ids)
    (runs : ∀ xs, 2 ≤ xs.length → FillBounds.BranchRun c xs)
    (compact : Repack.Compact c xs) (stages : Stages c fs xs)
    (written : Published (final d log) fs xs)
    (w : Window c v.rows rows earlier later)
    (made : Group c (final d log) h xs rows)
    (bound : Carry c v.rows rows (Level.right xs).k) :
    Group c (final d log) H (ascendPath path fs i xs).nodes
      (earlier ++ rows ++ later) := by
  induction saved generalizing i xs rows with
  | root =>
    rw [List.nil_append, List.append_nil]
    exact made
  | @child a h t fs earlier later l v r up parent slot links contentsEq below
      part old routes ih =>
    have safe := (up.focus init).1
    obtain ⟨lo, hi, align, opened⟩ := atSlot ord init.1 safe
      (openPath a (.head _)).2 parent slot links contentsEq below part old
    let f : Slot := ⟨l, v, r, lo, hi⟩
    have within : Inside ids f.v (t.root :: visited fs) := by
      rw [parent]; exact inside
    let ⟨kept, next⟩ := siblings ord init.1.2.2 opened protect within
    let ⟨eq, valid, _, small, rest⟩ := stages
    let ⟨group, tag⟩ := ascendOne ord align opened routes eq valid compact
      written.1 kept runs w made bound
    have wider : Window c t.rows (f.surround rows) earlier later := by
      rw [contentsEq]
      exact w.widen
    have result := ih (i := i + 1) (fun a m => openPath a (.tail _ m)) next
      small rest written.2 wider group tag
    change Group c _ H (ascendPath path fs (i + 1) (a.action xs).nodes).nodes
      (earlier ++ contents l ++ rows ++ (contents r ++ later))
    simp only [Slot.surround, f, List.append_assoc] at result ⊢
    exact result

end TreeEdit.Flush
