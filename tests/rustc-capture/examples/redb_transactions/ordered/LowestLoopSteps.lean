-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestLoopClient
import TypedStepsProof

namespace MVCC.LowestLoop
open MirView TypedCalls TypedSteps MirEvidenceBuddyMir

def Head (atBlock : Nat) (ds : List Nat) (c : Cursor) (seen : List Flow.Event) :
    State → Prop
  | .next pc e rest log =>
    pc = atBlock ∧ rest = ds ∧ e 1 = .input 1 ∧ e 2 = .input 2 ∧
      e 3 = c.index ∧ e 13 = c.block ∧ e 16 = c.scale ∧ e 24 = .result 8 ∧
      ∀ tail, observe log tail = seen ++ tail
  | _ => False

def read (e : Flow.Env) : Cursor := ⟨e 3, e 13, e 16⟩

variable {s : State} {seen : List Flow.Event} {c : Cursor} {ds : List Nat}

theorem began (ds) :
    Head 10 ds initial enter (blocks body_findLow 7 (entry 0 (0 :: ds))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem endScan (ok : Head 10 (0 :: ds) c seen s) :
    Head 25 ds c (seen ++ leave) (blocks body_findLow 3 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, source, order, i, b, k, it, past⟩ := ok
    refine ⟨rfl, rfl, source, order, i, b, k, it, ?_⟩
    intro tail
    change observe log ([ReclaimCode.next 10 (e 24), Flow.arm 10 0] ++ tail) = _
    rw [past, it, List.append_assoc]
    rfl
  | _ => cases ok

theorem returned (ok : Head 25 [0, 1] c seen s) :
    ∃ t : Call, blocks body_findLow 4 s = t.exit ∧ t.events = seen ++ finish c.index c.block := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, _, order, i, b, _, _, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    let indices := Flow.pair (.field (e 13) 0) (e 3)
    change observe log [.branch (.op "Gt" [.field (e 13) 1, e 2]) 0,
      .branch (.op "Eq" [.field indices 0, .field indices 1]) 1,
      .returned (Flow.just (.field (e 13) 0))] = _
    dsimp only [indices]
    rw [past, order, i, b]
    rfl
  | _ => cases ok

open Flow ReclaimCode BuddyCode

def splitAt (e : Flow.Env) :=
  let x := Value.field (e 13) 0
  [Event.branch (.op "Gt" [.field (e 13) 1, e 2]) 1] ++ splitChecks x ++
    [checked (lower (e 13)), .call 30
      "tree_store::page_store::buddy_allocator::BuddyAllocator::get_order_free_mut"
      [e 1, val (lower (e 13))], disabled, disabled,
     clear 43 30 (.field (children x) 1), checked (lower (e 13))]

theorem splitOff (ok : Head 25 (1 :: 0 :: 0 :: ds) c seen s) :
    Head 25 ds { c with block := child c.block } (seen ++ divide c.block)
      (blocks body_findLow 13 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, source, order, i, b, k, it, past⟩ := ok
    refine ⟨rfl, rfl, source, order, i, congrArg child b, k, it, ?_⟩
    intro tail
    change observe log (splitAt e ++ tail) = _
    rw [past, splitAt, source, order, b, List.append_assoc seen]
    rfl
  | _ => cases ok

def visitAt (e : Flow.Env) (m : Move) :=
  let start := [next 10 (e 24), arm 10 1, .call 12 BuddyMir.take.path [e 1, payload 10]]
  let update := match m with
    | .miss => [arm 12 0]
    | .improve => test (read e) 1 ++ [.call 17 BuddyMir.give.path
        [e 1, .field (e 13) 0, .field (e 13) 1]]
    | .retain => test (read e) 0 ++ [.call 19 BuddyMir.give.path [e 1, payload 12, payload 10]]
  start ++ update ++ [checked (twiceIndex (e 16))]

def length : Move → Nat
  | .miss => 7
  | .improve | .retain => 11

theorem nextTurn (m : Move) (ok : Head 10 (decision m ++ ds) c seen s) :
    Head 10 ds (advance c m) (seen ++ visit c m) (blocks body_findLow (length m) s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, source, order, i, b, k, it, past⟩ := ok
    have regs : read e = c := by rw [read, i, b, k]
    have newer := congrArg (fun r => advance r m) regs
    have trace (tail) : observe log (visitAt e m ++ tail) = seen ++ visit c m ++ tail := by
      rw [past, visitAt.eq_def, source, b, k, it, regs, List.append_assoc seen]
      rfl
    cases m <;> exact ⟨rfl, rfl, source, order, congrArg Cursor.index newer,
      congrArg Cursor.block newer, congrArg Cursor.scale newer, it, trace⟩
  | _ => cases ok

end MVCC.LowestLoop
