-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocSample
import Lex
import WordOrder

namespace Reloc.Sample
open Spec Tree.Sample

noncomputable def cmp : Kind → Compare
  | .bytes => compareBytes
  | .word => compareWords

theorem order (k : Kind) : KeyOrder (config k) (cmp k) := by
  cases k
  · exact WordOrder.total ⟨4096, some 8, some 8, fun _ _ => False⟩
  · exact ByteKeys.total ⟨4096, none, none, fun _ _ => False⟩

-- The client supplies checksum 77 and length 2 and consumes all three
-- return values and receiver states plus the decoded ordered contents.
def Calls (k : Kind) (which : Nat → Bool) (d : Option Page) (m : Memory) : Prop :=
  let c := config k
  let before := header (page 0) 77 2
  let after := headerAfter (page 0) 77 2 d
  let s := initial (source k)
  let r := plan which
  ExactRun k r Input.helper [tree c before, .page (page 0), .map] s
    (answer d) (tree c before) m ∧
  ExactRun k r Input.untyped [tree c before, .map] s
    (changed d) (tree c after) m ∧
  ExactRun k r k.typed [typed before, .map] s (changed d) (typed after) m ∧
  (readTree c (store m) 2 (d.getD (page 0))).map View.rows =
    some [first k, second k] ∧ ordered c [first k, second k] ∧
  readKey c (store m) (cmp k) 2 (some (d.getD (page 0))) (first k).1 =
    some (some (first k).2) ∧
  ∀ lo hi rev, readRange c (store m) (cmp k) 2 (d.getD (page 0)) lo hi rev =
    readRange c (source k) (cmp k) 2 (page 0) lo hi rev

abbrev SampleResult (k : Kind) (which : Nat → Bool) (m : Memory) :=
  Result (config k) (source k) (plan which) 1 (view k) m

theorem exercise (k : Kind) (which : Nat → Bool) :
    ∃ m, SampleResult k which m ∧
      Calls k which ((plan which).request (page 0)) m := by
  obtain ⟨m, good, helper, untyped, typed⟩ :=
    law k _ _ _ _ _ (support k).1 (well k) (grants k which)
      (show 2 < 2^64 by decide) 77
  have addr : address (plan which) m (view k).root =
      ((plan which).request (page 0)).getD (page 0) := by
    rw [address, selected, ite_eq_left good.root]
    rfl
  have access := good.access _ (order k)
  have rows := good.rows
  rw [addr] at rows access
  refine ⟨m, good, helper, untyped, typed (support k).2, rows,
    good.orderedRows (order k).trans, ?_, access.2⟩
  rw [access.1]
  change some (lookup (first k).1 [first k, second k]) = _
  rw [lookup, ite_eq_left rfl]

def noneRequested : Nat → Bool := fun _ => false
def blocked : Nat → Bool := fun i => i != 0
def sparse : Nat → Bool := fun i => i != 1
def allRequested : Nat → Bool := fun _ => true

theorem emptyInput (k : Kind) :
    let m := initial (fun _ => none)
    let c := config k
    let r := plan noneRequested
    ExactRun k r Input.untyped [tree c absent, .map] m
      (ok (flag false)) (tree c absent) m ∧
    ExactRun k r k.typed [typed absent, .map] m
      (ok (flag false)) (typed absent) m := by
  have call := empty k (plan noneRequested) _ (fun _ => none) (support k).1
  exact ⟨call.1, call.2 (support k).2⟩

theorem noOp (k : Kind) : ∃ m, Calls k noneRequested none m ∧
    ∀ p, store m p = source k p := by
  obtain ⟨m, good, run⟩ := exercise k noneRequested
  exact ⟨m, run, good.unchanged rfl⟩

-- The gap can occur anywhere on the path. Even if the child has a
-- grant, both the live page and the unused grant remain accessible.
theorem underGap {c : Config} {s : Store} {r : Plan} {h : Nat} {t : View}
    {m : Memory} {ps : List Page} {p q a : Page} (good : Result c s r h t m)
    (path : Path s t.root ps p) (parent : a ∈ ps) (gap : r.request a = none)
    (grant : r.request p = some q) :
    (m p).reads = 0 ∧ store m p = s p ∧ m q = initial s q := by
  obtain ⟨mem, visits⟩ := good.visits _ _ path
  have miss : (m p).reads ≠ 1 := by
    intro read
    have bad := visits.mp read a parent
    rw [gap] at bad
    nomatch bad
  have pageResult := good.page p mem
  have noRead : (m p).reads = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne pageResult.once miss))
  have reserved := pageResult.grant q grant
  have old := pageResult.source
  rw [ite_eq_right miss] at reserved
  rw [selected, ite_eq_right miss] at old
  exact ⟨noRead, congrArg Cell.bytes old, reserved⟩

theorem omittedParent (k : Kind) :
    (plan blocked).request (page 1) = some (dest 1) ∧
    ∃ m, Calls k blocked none m ∧ (m (page 0)).reads = 1 ∧
      (m (page 1)).reads = 0 ∧ m (dest 1) = initial (source k) (dest 1) ∧
      ∀ p, store m p = source k p := by
  obtain ⟨m, good, run⟩ := exercise k blocked
  have child : Path (source k) (page 0) [page 0] (page 1) :=
    .child (i := 0) .root_ rfl rfl (by cases k <;> rfl)
  obtain ⟨noRead, _, reserved⟩ :=
    underGap (q := dest 1) good child (.head _) rfl rfl
  exact ⟨rfl, m, run, good.root, noRead, reserved, good.unchanged rfl⟩

variable {k : Kind} {m : Memory} {which : Nat → Bool}

theorem array (good : SampleResult k which m)
    (moved : (plan which).request (page 0) = some (dest 0)) :
    ∃ bs, store m (dest 0) = some bs ∧
      (m (page 1)).reads = 1 ∧ (m (page 2)).reads = 1 ∧
      (bs.drop 8).take 16 =
        (if ((plan which).request (page 1)).isSome then deferred else little 16 11) ∧
      (bs.drop 24).take 16 =
        (if ((plan which).request (page 2)).isSome then deferred else little 16 22) ∧
      (bs.drop 40).take 8 = (((plan which).request (page 1)).getD (page 1)).encode ∧
      (bs.drop 48).take 8 = (((plan which).request (page 2)).getD (page 2)).encode := by
  have sel : selected (plan which) m (page 0) = some (dest 0) := by
    rw [selected, ite_eq_left (show (m (page 0)).reads = 1 from good.root)]; exact moved
  obtain ⟨_, bs, storeAt, slots⟩ := (good.page (page 0) (.head _)).image _ rfl
  have l := slots rfl 0 (page 1) (by cases k <;> rfl)
  have h := slots rfl 1 (page 2) (by cases k <;> rfl)
  rw [address, sel] at storeAt
  rw [sel] at l h
  have one : (m (page 1)).reads = 1 := l.1
  have two : (m (page 2)).reads = 1 := h.1
  have a := l.2
  have b := h.2
  unfold address selected at a b
  rw [ite_eq_left one] at a
  rw [ite_eq_left two] at b
  exact ⟨bs, storeAt, one, two, a.1, b.1, a.2, b.2⟩

theorem moveSome (k : Kind) :
    ∃ m bs, Calls k sparse (some (dest 0)) m ∧ store m (dest 0) = some bs ∧
      (bs.drop 8).take 16 = little 16 11 ∧ (bs.drop 24).take 16 = deferred ∧
      (bs.drop 40).take 8 = (page 1).encode ∧ (bs.drop 48).take 8 = (dest 2).encode ∧
      Path (store m) (dest 0) [dest 0] (page 1) ∧
      Path (store m) (dest 0) [dest 0] (dest 2) ∧
      store m (page 1) = source k (page 1) ∧ store m (dest 2) = source k (page 2) ∧
      store m (page 2) = none ∧ (m (page 0)).queued = 1 ∧
      (m (page 2)).freed = 1 := by
  obtain ⟨m, good, run⟩ := exercise k sparse
  obtain ⟨bs, data, one, two, left, right, a, b⟩ := array good rfl
  have root := (good.page (page 0) (.head _)).source
  have old := (good.page (page 1) (.tail _ (.head _))).source
  have last := good.page (page 2) (.tail _ (.tail _ (.head _)))
  have freed := last.source
  have copy := (last.image _ rfl).1
  rw [selected, ite_eq_left (show (m (page 0)).reads = 1 from good.root)] at root
  rw [selected, ite_eq_left one] at old
  rw [selected, ite_eq_left two] at freed
  rw [address, selected, ite_eq_left two] at copy
  have l := good.routes [page 0] (page 1)
    (.child (i := 0) .root_ rfl rfl (by cases k <;> rfl))
  have r := good.routes [page 0] (page 2)
    (.child (i := 1) .root_ rfl rfl (by cases k <;> rfl))
  have addr : address (plan sparse) m (page 0) = dest 0 := by
    rw [address, selected, ite_eq_left (show (m (page 0)).reads = 1 from good.root)]
    rfl
  change Path _ (address _ _ (page 0)) _ _ at l r
  rw [List.map_cons, addr, address, selected, ite_eq_left one] at l
  rw [List.map_cons, addr, address, selected, ite_eq_left two] at r
  exact ⟨m, bs, run, data, left, right, a, b, l, r, congrArg Cell.bytes old, copy,
    congrArg Cell.bytes freed, congrArg Cell.queued root, congrArg Cell.freed freed⟩

theorem moveAll (k : Kind) :
    ∃ m bs, Calls k allRequested (some (dest 0)) m ∧ store m (dest 0) = some bs ∧
      (bs.drop 8).take 16 = deferred ∧ (bs.drop 24).take 16 = deferred ∧
      (bs.drop 40).take 8 = (dest 1).encode ∧ (bs.drop 48).take 8 = (dest 2).encode ∧
      store m (dest 1) = source k (page 1) ∧ store m (dest 2) = source k (page 2) := by
  obtain ⟨m, good, run⟩ := exercise k allRequested
  obtain ⟨bs, data, one, two, left, right, a, b⟩ := array good rfl
  have l := ((good.page (page 1) (.tail _ (.head _))).image _ rfl).1
  have h := ((good.page (page 2) (.tail _ (.tail _ (.head _)))).image _ rfl).1
  rw [address, selected, ite_eq_left one] at l
  rw [address, selected, ite_eq_left two] at h
  exact ⟨m, bs, run, data, left, right, a, b, l, h⟩

theorem mapped {p : Page} (mem : p ∈ (view k).pages) :
    (plan allRequested).request p = some (dest p.index) := by
  rcases List.mem_cons.mp mem with e | h
  · subst p; rfl
  rcases List.mem_cons.mp h with e | h
  · subst p; rfl
  cases List.eq_of_mem_singleton h
  rfl

theorem everyPage (good : SampleResult k allRequested m) :
    ∀ p, p ∈ (view k).pages →
      address (plan allRequested) m p = dest p.index ∧
      (dest p.index).valid ∧ (m (dest p.index)).installed = 1 := by
  intro p mem
  obtain ⟨ps, path⟩ := good.paths p mem
  have ancestors : ∀ a, a ∈ ps → a ∈ (view k).pages := by
    clear mem
    induction path with
    | root_ => exact fun _ h => nomatch h
    | child prefix_ _ _ _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with eq | h
      · rw [eq]; exact (good.visits _ _ prefix_).1
      · exact ih _ h
  have read := (good.visits _ _ path).2.mpr (fun a ha => by
    rw [mapped (ancestors a ha)]; rfl)
  have addr : address (plan allRequested) m p = dest p.index := by
    rw [address, selected, ite_eq_left read, mapped mem]
    rfl
  have grant := (good.page p mem).grant _ (mapped mem)
  rw [ite_eq_left read] at grant
  have valid := (good.moved p mem).1
  rw [addr] at valid
  exact ⟨addr, valid, congrArg Cell.installed grant⟩

-- The tree still needs two levels of decoding fuel and a page outside
-- its footprint is entirely unaffected.
theorem heightAndFrame (k : Kind) :
    ∃ m, Calls k allRequested (some (dest 0)) m ∧
      readTree (config k) (store m) 1 (dest 0) = none ∧
      m (dest 3) = initial (source k) (dest 3) := by
  obtain ⟨m, good, run⟩ := exercise k allRequested
  refine ⟨m, run, ?_, good.frame _ ?_⟩
  · have height := Decode.reconstruct good.valid 1
    change readTree (config k) (store m) 1
      (address (plan allRequested) m (view k).root) = _ at height
    rw [(everyPage good _ (.head _)).1] at height
    exact height
  · intro touch
    rcases touch with mem | ⟨p, _, req⟩
    · nomatch numbered mem
    · obtain ⟨_, lt, e⟩ := requested req
      exact Nat.ne_of_lt lt (congrArg Page.index e.symm)

end Reloc.Sample
