-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReclaimClient
import ServiceOpsProof

namespace MVCC.ServiceOps.Reuse
open Reclaim Reclaim.Checks Isolation BitmapOps BitmapPool Pages

-- There are two registrations at 6 and one at 8. Add a fourth at 5,
-- the birth of page 0. Dropping just that pin makes the row at 6
-- eligible. No reader at 6 owns the page being retired at 6.
def older := readers.install (snap 5)
def last := dropReader older 3 5
def pinned : Window := { w with refs := older.keys }
def released : Window := { w with refs := last.keys }

def memory := Unpersisted.extend Unpersisted.clear 5 false [0] [0]
def vectors : List Driver.Row := [⟨⟨6, 0⟩, [0]⟩]
def emitted (window : Window) :=
  (SweepPlan.both window 10 .deferred vectors []).bind fun batches =>
    (SweepPlan.perform .deferred memory (SweepPlan.jobs batches.1 batches.2)).map
      SweepPlan.Output.released

def phase : Stage := ⟨released, 8, .queued scan, none, fun _ => False⟩
def config := MemoryOps.Client.cfg
def h := Work.start disk 10
def grid := BitmapOps.put (BitmapOps.put BitmapPool.Client.full (page 3) false)
  (page 1) false
def x : State :=
  ⟨⟨grid, [page 1, page 3], Shards.empty, .ignore, [], [], []⟩, memory⟩
def reserved := BitmapOps.put grid (page 1) true
def together := BitmapOps.put reserved (page merged) false
def usedPair := BitmapOps.put together (page merged) true
def mid := x.returned phase 0 together [page merged, page 3]
def issued := mid.alloc.issued merged usedPair [page 3] .ignore
def final := ({ h with disk := after } : Work).issue config merged [7, 8] [page 3]

theorem pins :
    released = w ∧ emitted pinned = some [] ∧ emitted released = some [0] ∧
    ¬Selected pinned (.queued scan) freed := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨k, row, hit, _⟩
  have eq : k = ⟨6, 3⟩ := (Option.some.inj row).symm
  subst k
  exact (Nat.lt_irrefl 6) hit.upper

theorem mark {a ps p} (ls : Lists a (p :: ps)) (fresh : p ∉ ps) :
    Lists (BitmapOps.put a p true) ps := by
  intro q
  cases comparePage q p with
  | inl e =>
    subst q
    rw [same]
    exact ⟨(fun h => by cases h), fun m => False.elim (fresh m)⟩
  | inr ne =>
    rw [different _ _ _ _ ne, ls q, List.mem_cons]
    exact ⟨fun h => h.resolve_left ne, Or.inr⟩

theorem before : Lists grid [page 1, page 3] := by
  have full : Lists BitmapPool.Client.full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact (full.clear _).clear _

theorem indices : Unpersisted.Matches 4 disk memory := by
  constructor
  · intro p
    simp only [memory, Unpersisted.extend, Unpersisted.clear, Unpersisted.recent,
      disk, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or]
    by_cases eq : p = 0
    · subst p; rfl
    · rw [ite_eq_right eq]
      simp only [beq_eq_false_iff_ne.mpr eq]
      by_cases two : p = 2
      · subst p; rfl
      · rw [ite_eq_right two]
  · intro p
    simp only [memory, Unpersisted.extend, Unpersisted.clear, Unpersisted.postPage,
      disk, Bool.false_and, Bool.or_false]
    split
    · simp [freed]
    · split <;> simp [kept]
  · intro id p
    by_cases name : id = 5 <;> by_cases eq : p = 0 <;>
      simp [memory, Unpersisted.extend, Unpersisted.clear, name, eq, Ne.symm]
  · intro id
    simp only [memory, Unpersisted.extend, Unpersisted.clear]
    split
    · exact .cons (fun _ h => by cases h) .nil
    · exact .nil
  · intro p id he
    simp only [memory, Unpersisted.extend, Unpersisted.clear] at he
    split at he
    · rename_i mem
      have eq := List.mem_singleton.mp (List.contains_iff_mem.mp mem)
      subst p
      cases he
      exact ⟨rfl, freed, rfl, rfl, rfl⟩
    · cases he

theorem mergeOnRelease :
    (∀ b xs, ¬Issue disk.arena grid merged b xs) ∧
    Run config phase h x final { mid with alloc := issued } [0] ∧
    Aligned config 4 final { mid with alloc := issued } ∧
    Cleanup config phase h final [0] ∧
    Shards.contains issued.privateSet merged = true ∧
    final.disk.arena.store merged = some [7, 8] ∧
    final.disk.arena.store 2 = some [9] := by
  have valid : Sound config 8 10 h := Sound.start inventory _
  have init : Aligned config 4 h x :=
    ⟨⟨rfl, Buddy.reflexive _ _, before, ⟨_, Shards.initial 10⟩,
      PageTracking.ignored _⟩, indices⟩
  have keep : Current h x := fun _ hit => by cases hit
  have spare : Lists reserved [page 3] := mark before
    (fun h => (by decide : ¬1 = 3) (congrArg M1.Page.index (List.mem_singleton.mp h)))
  have ne : page merged ∉ [page 3] :=
    fun h => (by decide : ¬0 = 3) (congrArg M1.Page.index (List.mem_singleton.mp h))
  have only : [page 3].Nodup := .cons (fun _ h => by cases h) .nil
  have out := spare.clear (page merged)
  have give : Release (x.alloc.arena h) grid 0 together [page merged, page 3] :=
    ⟨.next (.next .nil (.merge rfl)) .give, out, List.nodup_cons.mpr ⟨ne, only⟩⟩
  have job : MemoryOps.Call config { h with disk := after } mid.alloc
      final issued none :=
    .issue (data := false) merged [7, 8]
      ⟨.next .nil (.take (p := page merged) (hints := []) rfl), mark out ne, only⟩
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl
  have path : Run config phase h x final { mid with alloc := issued } [0] :=
    .system (.callback (.start (g := phase) (x := x) [] rfl) 0 give) job (fun _ e => by cases e)
  have pick : Selected released (.queued scan) freed :=
    ⟨⟨6, 3⟩, rfl, cutoffs.2.2.2.2.2.2.1 .data, volatile.mpr (by decide)⟩
  have clear : Extracted phase h [0] := by
    refine ⟨.cons (fun _ h => by cases h) .nil, ?_⟩
    intro p mem
    have eq := List.mem_singleton.mp mem
    subst p
    exact ⟨freed, rfl, survivesNow (inventory.2 0 freed rfl).2, pick⟩
  have done := path.refine ready valid init keep clear
  exact ⟨BitmapPool.Client.busy BitmapPool.law _ _ _ inventory.1 before ⟨[5], rfl⟩,
    path, done.2.1, done.1, rfl, rfl, rfl⟩

end MVCC.ServiceOps.Reuse
