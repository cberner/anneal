-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepPlanClient
import CallbackProof
import CutoffProof
import QueueIndexProof

namespace MVCC.SweepPlan
open Reclaim Isolation Isolation.Driver Isolation.Driver.Loops

variable {M : Type} {x : World M} {m : Durability} {f : Family}
  {table : List Row} {hi : Nat}

theorem bounds (w : Window) :
    (∀ phase, Cutoff.query w phase = argument w phase) ∧
      (∀ n, Cutoff.lower w n = low w n) ∧
      ∀ id, (Cutoff.keys w.work).contains id = w.work.contains id :=
  Cutoff.law.2.2.2.2 w

def screened (x : World M) (m : Durability) : Step → Step
  | .skip => .skip
  | .visit mark ps => .visit mark (ps.filter (claimable x m))

def issued : Step → List Nat
  | .skip => []
  | .visit _ ps => ps

theorem scheduled (last : Option Nat) (r : Row) :
    ∃ act, schedule x.window m f table hi last r = some act ∧
      (issued act).Sublist r.pages ∧
      ∀ info, step x m f table info hi last r = some (screened x m act) := by
  have lowEq := (bounds x.window).2.1 hi
  have keyEq := (bounds x.window).2.2 r.key.id
  have win : within x.window m hi r.key = inWindow x m hi r.key := by
    cases m with
    | immediate => rfl
    | deferred => simp only [within, inWindow, lowEq]
  rw [schedule, keyEq, win]
  by_cases take : r.key.id < hi ∧ inWindow x m hi r.key
  · have found : ∃ reply, pushId m f (x.window.work.contains r.key.id)
        (decide (last ≠ some r.key.id)) = some reply := ⟨_, pushed _ _ _ _⟩
    let ⟨reply, he⟩ := found
    rw [ite_eq_left take, he, Option.bind_some]
    cases reply with
    | skip =>
      refine ⟨.skip, rfl, List.nil_sublist _, ?_⟩
      intro info
      simp only [step, ite_eq_left take, he, Option.bind_some, screened]
    | accept mark =>
      rw [visited]
      refine ⟨.visit mark (if visits m f table r.key then r.pages else []), rfl, ?_, ?_⟩
      · cases visits m f table r.key
        · exact List.nil_sublist _
        · exact List.Sublist.refl _
      · intro info
        simp only [step, ite_eq_left take, he, Option.bind_some, visited, drained,
          Option.map_some, screened]
  · rw [ite_eq_right take]
    refine ⟨.skip, rfl, List.nil_sublist _, ?_⟩
    intro info
    rw [step, ite_eq_right take]
    rfl

theorem planned (last : Option Nat) (rs : List Row) :
    ∃ b, plan x.window m f table hi last rs = some b ∧
      b.chunks.flatten.Sublist (rs.flatMap Row.pages) ∧
      ∀ info, iterate x m f table info hi last rs = some (filtered x m b) := by
  induction rs generalizing last with
  | nil => exact ⟨⟨[], []⟩, rfl, List.Sublist.refl _, fun _ => rfl⟩
  | cons r rs ih =>
    let ⟨act, h, sub, eq⟩ :=
      scheduled (x := x) (m := m) (f := f) (table := table) (hi := hi) last r
    rw [plan, h, Option.bind_some]
    cases act with
    | skip =>
      let ⟨b, done, rest, replay⟩ := ih last
      refine ⟨b, done, List.sublist_append_of_sublist_right rest, ?_⟩
      intro info
      rw [iterate, eq, screened, Option.bind_some]
      exact replay info
    | visit push ps =>
      let ⟨b, done, rest, replay⟩ := ih (some r.key.id)
      refine ⟨⟨ps :: b.chunks, if push then r.key.id :: b.ids else b.ids⟩,
        ?_, sub.append rest, ?_⟩
      · simp only [done, Option.map_some]
      · intro info
        rw [iterate, eq, screened, Option.bind_some]
        simp only [replay, Option.map_some, filtered, List.map_cons]

theorem agrees {s d} (align : Unpersisted.Matches x.window.durable x.disk s)
    (p : Nat) : Callbacks.test d s p = claimable x d p := by
  cases d with
  | immediate => rfl
  | deferred =>
    rw [Callbacks.test, align.live]
    rfl

-- Prove the fold for every suffix. Membership in the remaining rows
-- is the only place the original hit test is needed. Elsewhere the
-- current predicate can already differ from the starting predicate.
theorem performed (js : Jobs) (s : Unpersisted.State)
    (once : (js.flatMap Prod.snd).Nodup)
    (same : ∀ p, p ∈ js.flatMap Prod.snd → Callbacks.test m s p = claimable x m p) :
    ∃ out, perform m s js = some out ∧
      out.released = (js.flatMap Prod.snd).filter (claimable x m) ∧
      out.kept = js.map (fun j => j.2.filter (fun p => !(claimable x m p))) ∧
      (m = .deferred → ∀ base disk, Unpersisted.Matches base disk s →
        Unpersisted.Matches base (out.released.foldl release disk) out.state) := by
  induction js generalizing s with
  | nil => exact ⟨⟨[], [], s⟩, rfl, rfl, rfl, fun _ _ _ h => h⟩
  | cons j js ih =>
    let ⟨f, ps⟩ := j
    change (ps ++ js.flatMap Prod.snd).Nodup at once
    let ⟨first, rest, apart⟩ := List.nodup_append.mp once
    let ⟨r, done, hit, miss, away, _, live⟩ := Callbacks.run m f s ps first
    have eq (p : Nat) (mem : p ∈ ps) : Callbacks.test m s p = claimable x m p :=
      same p (List.mem_append_left _ mem)
    have later (p : Nat) (mem : p ∈ js.flatMap Prod.snd) :
        Callbacks.test m r.state p = claimable x m p := by
      have old := same p (List.mem_append_right _ mem)
      have ne : p ∉ ps := fun h => apart p h p mem rfl
      cases m with
      | immediate => rfl
      | deferred => exact (away p ne).trans old
    let ⟨out, h, hitRest, missRest, liveRest⟩ := ih r.state rest later
    refine ⟨⟨r.freed ++ out.released, r.kept :: out.kept, out.state⟩, ?_, ?_, ?_, ?_⟩
    · rw [perform, done, Option.bind_some, h]; rfl
    · change r.freed ++ out.released = (ps ++ js.flatMap Prod.snd).filter _
      rw [List.filter_append, hit, List.filter_congr eq, hitRest]
    · dsimp only [List.map_cons]
      rw [miss, List.filter_congr (fun p mem => congrArg Bool.not (eq p mem)),
        missRest]
      rfl
    · intro mode base disk start
      dsimp only
      rw [List.foldl_append]
      exact liveRest mode _ _ (live mode base disk start)

theorem law : Law := by
  intro M x
  refine ⟨fun _ _ _ _ _ _ => planned _ _, ?_⟩
  intro m s align js once
  let ⟨out, done, hit, miss, live⟩ :=
    performed js s once (fun p _ => agrees (d := m) align p)
  refine ⟨out, done, hit, miss, ?_, fun e => live e _ _ align⟩
  rw [hit]
  exact once.sublist List.filter_sublist

end MVCC.SweepPlan
