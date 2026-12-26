-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeUnique

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade

-- A recursive result must avoid the live pages its caller can still
-- overwrite or retire. Add one parent and, for a merge, its neighbor.
def Reserved (d : Directory) (pins : List Page) :=
  ∀ p, p ∈ pins → Held d p

def Clear (pins : List Page) (t : View) :=
  ∀ p, p ∈ t.pages → p ∉ pins

structure Safe (c : Config) (d : Directory) (pins : List Page)
    (h : Nat) (t : View) : Prop where
  image : Image c d h t
  free : Clear pins t
  rows : t.rows ≠ []

def At (c : Config) (d : Directory) (pins : List Page) (h : Nat)
    (p : Page) (xs : List Entry) :=
  ∃ t, t.root = p ∧ t.rows = xs ∧ Safe c d pins h t

-- A child result and a pending branch both describe an ordered forest.
-- Keeping page numbers and keys as separate indices lets the proof check
-- the exact arrays fed to each branch builder.
def Forest (c : Config) (d : Directory) (pins : List Page) (h : Nat)
    (ps : List Page) (ks : List Bytes) (xs : List Entry) :=
  ∃ vs, vs.map View.root = ps ∧ Partition c vs ks ∧ contents vs = xs ∧
    ∀ v, v ∈ vs → Safe c d pins h v

variable {c : Config} {d e : Directory} {s : Store} {h : Nat}
  {pins rest ps : List Page} {p q : Page} {t : View} {ks : List Bytes}
  {xs : List Entry} {out : Option Node} {rs : List Request}

theorem Reserved.cons (r : Reserved d pins) (a : Held d p) :
    Reserved d (p :: pins) := by
  intro q m
  cases m with
  | head => exact a
  | tail _ mem => exact r q mem

theorem Reserved.fresh (r : Reserved d pins) (f : Fresh d p) : p ∉ pins :=
  fun m => (r p m).ne f rfl

theorem Reserved.keep (r : Reserved d pins) (f : Fresh d p) :
    Reserved (put d p out) pins := by
  intro q m
  let ⟨nd, atQ⟩ := r q m
  exact ⟨nd, (away d _ ((r q m).ne f)).trans atQ⟩

theorem Safe.move (a : Safe c d pins h t)
    (same : ∀ p, p ∈ t.pages → e p = d p)
    (free : Clear rest t) : Safe c e rest h t :=
  ⟨a.image.frame same, free, a.rows⟩

theorem Safe.pin (a : Safe c d pins h t) (no : p ∉ t.pages) :
    Safe c d (p :: pins) h t := by
  refine ⟨a.image, ?_, a.rows⟩
  intro q m bad
  cases bad with
  | head => exact no m
  | tail _ mem => exact a.free _ m mem

theorem Safe.unpin (a : Safe c d (p :: pins) h t) :
    Safe c (put d p out) pins h t := by
  refine a.move ?_ (fun q m bad => a.free q m (.tail _ bad))
  intro q m
  exact away d _ (fun eq => a.free q m (List.mem_cons.mpr (.inl eq)))

theorem Safe.fresh (a : Safe c d pins h t) (f : Fresh d p) :
    Safe c (put d p out) pins h t :=
  (a.pin (fun m => (a.image.tracked _ m).ne f rfl)).unpin

theorem At.stored {cmp : Compare} (a : At c d pins h p xs)
    (order : KeyOrder c cmp) (base : RemovePath.Inputs c d s) :
    Stored c d s h p xs := by
  obtain ⟨t, rfl, rfl, ok⟩ := a
  exact ok.image.stored order base

theorem At.leaf (loc : d p = some (.leaf xs)) (off : p ∉ pins) (live : xs ≠ []) :
    At c d pins 0 p xs := by
  refine ⟨⟨p, [], xs⟩, rfl, rfl, ⟨⟨rfl, loc⟩, ?_, live⟩⟩
  intro q mem
  cases List.eq_of_mem_singleton mem
  exact off

theorem At.single (a : At c d pins h p xs) : Forest c d pins h [p] [] xs := by
  obtain ⟨t, rfl, rfl, ok⟩ := a
  refine ⟨[t], rfl, .last _, Tree.contents_one _, ?_⟩
  intro v mem
  cases List.eq_of_mem_singleton mem
  exact ok

theorem Forest.only (a : Forest c d pins h [p] ks xs) : At c d pins h p xs := by
  let ⟨vs, roots, part, rows, all⟩ := a
  cases part with
  | last v => exact ⟨v, (List.cons.inj roots).1, (Tree.contents_one v).symm.trans rows,
      all v (.head _)⟩
  | next _ _ next =>
    obtain ⟨_, _, rfl⟩ := firstChild next
    cases roots

theorem Forest.unpin (a : Forest c d (p :: pins) h ps ks xs) :
    Forest c (put d p out) pins h ps ks xs := by
  let ⟨vs, roots, part, rows, all⟩ := a
  exact ⟨vs, roots, part, rows, fun v mem => (all v mem).unpin⟩

theorem Forest.fresh (a : Forest c d pins h ps ks xs) (f : Fresh d p) :
    Forest c (put d p out) pins h ps ks xs := by
  let ⟨vs, roots, part, rows, all⟩ := a
  exact ⟨vs, roots, part, rows, fun v mem => (all v mem).fresh f⟩

theorem Forest.branch (a : Forest c d pins h ps ks xs)
    (root : d p = some (.branch ps ks)) (off : p ∉ pins) :
    At c d pins (h + 1) p xs := by
  obtain ⟨vs, rfl, part, rfl, all⟩ := a
  refine ⟨assemble p vs, rfl, rfl, ⟨⟨vs, ks, root, part, rfl, rfl,
    fun v mem => (all v mem).image⟩, ?_, ?_⟩⟩
  · intro q mem
    cases mem with
    | head => exact off
    | tail _ below =>
      let ⟨v, here, m⟩ := Tree.member.mp below
      exact (all v here).free q m
  · obtain ⟨v, vs, rfl⟩ := firstChild part
    change contents (v :: vs) ≠ []
    rw [Tree.contents_cons]
    intro bad
    exact (all v (.head _)).rows (List.append_eq_nil_iff.mp bad).1

theorem Forest.allocate (a : Forest c d pins h ps ks xs)
    (hold : Reserved d pins) (f : Fresh d p) :
    At c (put d p (some (.branch ps ks))) pins (h + 1) p xs :=
  (a.fresh f).branch (here _ _ _) (hold.fresh f)

end TreeEdit
