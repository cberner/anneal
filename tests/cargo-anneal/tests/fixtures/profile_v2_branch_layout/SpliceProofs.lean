-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceUp
import SplicePacked
import SpliceAlive

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p : Page} {x : Arm} {i : Nat} {rest : List Event}
  {count : Nat} {b : Batch} {sep : Packing.Separator} {ds : List Data}
  {pending : List Splice.Child}

def landing (b : Batch) (p : Page) :=
  route p (b.count + b.add) 33 (Dispatch.pack
    [(1, helper b.c), (2, b.prior), (4, .word b.add), (17, .word b.count),
     (30, Level.vector b.made), (61, .vector []), (1000, b.before)])

def seeding (b : Batch) (p : Page) (ds : List Data) (i : Nat) :=
  let initial := b.leaves.map Packing.stamped
  route p (b.count + b.add) 25 (Dispatch.pack
    [(1, helper b.c), (2, b.prior), (4, .word b.add), (17, .word b.count),
     (20, .vector initial), (30, .buffer initial.length ds),
     (38, .range i initial.length), (1000, b.before)])

def plant (b : Batch) := Iter.mk b.c b.below b.count b.add b.before

theorem ended (next : landing b p rest) :
    seeding b p (b.made.map Level.elem) (b.leaves.map Packing.stamped).length rest := by
  have stop := Nat.le_refl (b.leaves.map Packing.stamped).length
  have count : b.made.length = (b.leaves.map Packing.stamped).length := by
    rw [Batch.made, List.length_map, List.length_map]
  unfold landing Level.vector at next
  rw [count] at next
  refine .stop rfl stop (.jump rfl (.jump rfl
    (.trim [1, 2, 4, 17, 30, 61, 1000] ?_)))
  exact next

theorem seeds (bound : ds.length = i)
    (span : (b.leaves.map Packing.stamped).drop i = pending.map Packing.stamped)
    (endAt : i + pending.length = (b.leaves.map Packing.stamped).length)
    (next : seeding b p (ds ++ (pending.map stem).map Level.elem)
      (b.leaves.map Packing.stamped).length rest) :
    seeding b p ds i (pending.map Batch.takeBound ++ rest) := by
  induction pending generalizing i ds with
  | nil =>
    change seeding _ _ (ds ++ []) _ _ at next
    rw [List.append_nil] at next
    rw [show i = (b.leaves.map Packing.stamped).length from endAt]
    exact next
  | cons x pending ih =>
    rw [List.map_cons] at span
    obtain ⟨take, get, more⟩ := Packing.current span
    have room := Nat.lt_of_le_of_lt (Nat.le_of_eq bound) take
    have len : (ds ++ [Level.elem (stem x)]).length = i + 1 := by
      rw [List.length_append, bound]; rfl
    have total : i + 1 + pending.length = (b.leaves.map Packing.stamped).length := by
      rw [Nat.add_right_comm]; exact endAt
    have tail := ih len more total
    rw [List.append_assoc] at tail
    refine .more rfl take (.jump rfl (.index rfl get (.jump rfl (.call rfl
      (.check rfl room (.jump rfl
      (.trim [1, 2, 4, 17, 20, 30, 38, 1000] ?_)))))))
    exact tail next

theorem start (live : b.entries ≠ []) (next : landing b p rest) :
    route p (b.count + b.add) 0 b.initial
      (Packing.count b.entries :: .call Site.replacement
        (Packing.replacementArgs b.c b.entries) (Packing.reply b.leaves) ::
        (b.leaves.map Batch.takeBound ++ rest)) := by
  have pos := List.length_pos_iff.mpr live
  have length : 0 + b.leaves.length = (b.leaves.map Packing.stamped).length := by
    rw [Nat.zero_add, List.length_map]
  have loop := seeds (i := 0) (ds := []) rfl rfl length (ended next)
  cases b with
  | mk c entries sep first higher add source =>
    cases source with
    | none =>
      refine .call rfl (.yes rfl pos (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.yes rfl rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
        (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl
        (.trim [1, 2, 4, 17, 20, 30, 38, 1000] ?_))))))))))))))))))
      exact loop
    | some =>
      refine .call rfl (.yes rfl pos (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.yes rfl rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
        (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl
        (.trim [1, 2, 4, 17, 20, 30, 38, 1000] ?_))))))))))))))))))
      exact loop

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {x : Arm} {i : Nat}
  {rest : List Event} {count : Nat} {as_ : List Frame} {b : Batch}
  {sep : Packing.Separator}

theorem landed (small : b.below.length < 2^63)
    (steps : Stages b.c b.below b.made)
    (next : rootLoop b.c b.spine.nodes b.releases b.count b.add b.before p rest) :
    landing b p (b.fork ++ (b.spine.events ++ rest)) := by
  have bound : b.removed.length ≤ 0 + 1 := by
    unfold Batch.removed
    cases b.source with
    | none => exact Nat.zero_le _
    | some => exact Nat.le_refl _
  have walk := up (r := plant b p) (as_ := b.below) (i := 0)
    small steps (Nat.zero_add _) bound next
  cases b with
  | mk c entries sep first higher add source =>
    cases source with
    | none =>
      refine .jump rfl (.jump rfl (.jump rfl (.trim [1, 4, 17, 30, 61, 1000] ?_)))
      exact next
    | some o =>
      have space : ([] : List Data).length < 2^63 := by decide
      refine .jump rfl (.check rfl space (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 4, 17, 30, 61, 64, 73, 1000] ?_)))))
      exact walk

theorem installed (h : b.Inputs d s) (steps : Stages b.c b.below b.made)
    (next : rootLoop b.c b.spine.nodes b.releases b.count b.add b.before x.p
      (b.crown.events ++ setRoot x.p 999 (b.count + b.add) ::
        b.releases.map (released b.c))) :
    b.Installed x.p :=
  start h.live (landed h.index steps next)

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {node : Node}
  {xs : List Arm} {x : Arm} {old : Data} {a : Frame} {b : Batch}

theorem beforePath (h : b.Inputs d s) (grant : Packing.Grants b.c b.first d 0 b.plan)
    {db : Store} (step : Step b.c d s b.requests db) :
    Open b.c (final d b.requests) db b.below := by
  intro a m
  let ⟨config, live⟩ := h.openPath a m
  have same := freshLeaves live.2.2.2.1 grant
  exact ⟨config, passed live config step same⟩

theorem original (h : b.Inputs d s) : Held d b.removed := by
  intro p m
  obtain ⟨xs, found⟩ := h.old p m
  exact ⟨.leaf xs, found⟩

theorem pending {base : Directory} (h : b.Inputs base s) {db : Store}
    (openPath : Open b.c d db b.below)
    (held : Held d b.removed)
    (protect : Protect d (visited b.below) b.spine) :
    Held (final d b.spine.writes) b.releases := by
  intro p m
  have found : (∃ node, d p = some node) ∧
      (p ∈ visited b.below → p ∈ b.spine.releases) := by
    cases List.mem_append.mp m with
    | inl old =>
      have notBoth : p ∉ visited b.below := by
        intro later
        have sub := List.singleton_sublist.mpr later
        have unique := ((List.Sublist.refl b.removed).append sub).nodup h.distinct
        exact notYet unique old
      exact ⟨held _ old, fun m => False.elim (notBoth m)⟩
    | inr fresh =>
      exact ⟨older openPath (protect.1.subset fresh), fun _ => fresh⟩
  let ⟨⟨v, atP⟩, yes⟩ := found
  exact ⟨v, (preserved (protect.2 _ _ atP yes)).trans atP⟩

theorem recorded (anchor : Anchored
    (final (final (final d b.requests) b.spine.writes) b.crown.writes)
    b.crown.nodes b.releases)
    (last : b.crown.nodes = [x]) :
    ∃ node, final d b.log x.p = some node := by
  rw [last] at anchor
  let ⟨⟨v, atP⟩, outside⟩ := anchor x (.head _)
  rw [Batch.log, finalApp, finalApp, finalApp]
  exact ⟨v, (preserved (notReleased outside)).trans atP⟩

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

theorem law (pages : PageLog.Law) (level : Level.Law)
    (greedy : Packing.GreedyLaw) (replacement : Packing.ReplacementLaw) : Law := by
  intro b d s h supplied
  let ⟨grant, pathSpace, upper⟩ := supplied
  let ⟨call, live, leaves⟩ := compact replacement h grant
  obtain ⟨db, ready⟩ := next leaves
  have old := beforePath h grant ready
  have owned := original h
  have initial := persisted owned (fun _ _ found => freshLeaves found grant)
  have unique : (visited b.below).Nodup :=
    (List.sublist_append_right _ _).nodup h.distinct
  let ⟨steps, safe, middle, shield⟩ := walkAt (fs := b.below) (i := 0) pages level
    h.supported ready.2.2.2 ready.2.2.1 old unique live pathSpace
  have held := pending h old initial shield
  have once : b.releases.Nodup :=
    ((List.Sublist.refl b.removed).append shield.1).nodup h.distinct
  have length : b.count + b.add < 2^64 := by
    obtain ⟨l, xs, r, entries, added⟩ := h.added
    have more : b.add ≤ b.entries.length := by
      rw [entries, added, List.length_append, List.length_append]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have size := Nat.lt_of_le_of_lt more h.small
    exact Nat.lt_trans (Nat.add_lt_add (h.counted.bound h.base) size)
      (by decide : 2^56 + 2^62 < 2^64)
  obtain ⟨last, _, _, base, free⟩ := next middle
  obtain ⟨levels, ⟨x, one, _, root⟩, done⟩ := finish pages level h.supported
    free base safe.1 upper held once length b.before
  have checked := verified pages h.supported h.free h.base
    (combine leaves.1 (combine middle.1 done.1))
  have placed := anchoredLeaves (sep := b.sep) owned grant
  have migrated := afterWalk (fs := b.below) (i := 0) pages level old
    h.distinct live pathSpace initial placed
  have anchor := topAlive held migrated upper
  exact ⟨⟨(greedy _ _ h.sizes).1, call, live, Driver.positions _, steps, safe, levels⟩,
    checked, x, one, installed h steps root, recorded anchor one⟩

end TreeFlow.SpliceRun
