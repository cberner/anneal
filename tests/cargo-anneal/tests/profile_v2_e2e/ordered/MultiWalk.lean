-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiWalkSpec
import MultiInline
import WalkProgressLaws
import ScanLaws

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- Recover the count at the start of each invocation from the range
-- specification. In particular, the last checked decrement cannot run
-- at zero; neither failure path decrements the count at all.
private inductive Room : Nat → List Scan.Reply → Prop where
  | endOf {n} : Room n []
  | done {rs} (rest : Room 0 rs) : Room 0 (.done :: rs)
  | item {n e rs} (rest : Room n rs) : Room (n + 1) (.item e :: rs)
  | fail {n p rs} (rest : Room n rs) : Room n (.error p :: rs)
  | latched {n rs} (rest : Room n rs) : Room n (.previousIo :: rs)

private theorem afterError (n k) : Room n (List.replicate k .previousIo) := by
  induction k with
  | zero => exact .endOf
  | succ k ih => rw [List.replicate_succ]; exact .latched ih

private theorem room {xs ds rs} (ans : Scan.Answers xs ds rs) : Room xs.length rs := by
  induction ans with
  | stop => exact .endOf
  | empty _ _ ih => exact .done ih
  | front _ _ ih => exact .item ih
  | back _ _ ih => rw [List.length_append, List.length_singleton]; exact .item ih
  | error => exact .fail (afterError _ _)

structure Total (a : Actions) : Prop where
  stop : ∀ n, a.stop n
  done : ∀ d, a.done d
  item : ∀ n d e g page, a.item n d e g page
  fail : ∀ n d e, a.fail n d e

private theorem liftSteps {w a v past ds rs n} (total : Total a)
    (calls : Scan.Executes w v past ds rs) (left : Room n rs) :
    Steps w a n v past ds rs := by
  induction calls generalizing n with
  | stop => exact .stop (total.stop _)
  | done inner _ ih =>
    cases left with
    | done rest => exact .done inner (total.done _) (ih rest)
  | item backed inner _ ih =>
    cases left with
    | item rest =>
      have live := backed
      obtain ⟨bs, _, _, stored, _⟩ := live
      exact .item inner backed stored (total.item _ _ _ _ _) (ih rest)
  | failed refused inner _ ih =>
    cases left with
    | fail rest => exact .fail refused inner (total.fail _ _) (ih rest)
  | previousIo inner _ ih =>
    cases left with
    | latched rest => exact .latched inner (total.fail _ _ _) (ih rest)

theorem walk {f size a} (i : Image f size) (total : Total a)
    {lo hi} (lower : Scan.Legal i.cfg lo) (upper : Scan.Legal i.cfg hi) (ds) :
    Walk i lo hi a ds := by
  have runs := (WalkProgress.law i.world i.order (Scan.pointRouting f i.order)).2.2.2
  obtain ⟨v, rs, _, start, calls, answers, budget, same, _⟩ :=
    runs i.height i.source i.valid lo hi lower upper ds
  exact ⟨v, rs, start, liftSteps total calls (room answers), answers, budget, same⟩

private theorem row (p n d e g page) : subRow p n d e g page := by
  rcases p with ⟨pages, list, tracker, allocator⟩
  cases d <;> cases pages <;>
    exact ⟨count _ _ _, ⟨rfl, .more 11 rfl (.no 20 rfl (Nat.not_lt_of_ge (Nat.succ_pos n))
      (.done 5 rfl rfl))⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

private theorem validMembers (p) : Total (members p) := by
  refine ⟨finished _ _, ?_, row _, ?_⟩
  · intro d
    rcases p with ⟨pages, list, tracker, allocator⟩
    cases d <;> cases pages <;> exact ⟨count _ _ _, ⟨rfl, .done 28 rfl rfl⟩, ⟨rfl, .done 6 rfl rfl⟩⟩
  · intro n d e
    rcases p with ⟨pages, list, tracker, allocator⟩
    cases d <;> cases pages <;> exact ⟨count _ _ _, ⟨rfl, .done 28 rfl rfl⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

theorem valuesLaw : Values := fun _ i p ds _ =>
  walk i (validMembers p) (lo := .unbounded) (hi := .unbounded) trivial trivial ds

end TableProgress.Multi
