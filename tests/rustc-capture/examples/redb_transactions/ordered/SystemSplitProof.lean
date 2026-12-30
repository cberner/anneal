-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SystemSplitClient

namespace MVCC.SystemSplit
open Reclaim Isolation ServiceOps

variable {c : Config} {g : Stage} {h i j : Work} {s u t : State} {xs initial : List Nat}

theorem adds {i j x y target} (op : MemoryOps.Call c i x j y target) :
    ∃ more, y.metadata = x.metadata ++ more := by
  cases op with
  | defer p family _ _ =>
    cases family with
    | data => exact ⟨[], (List.append_nil _).symm⟩
    | system => exact ⟨[p], rfl⟩
  | _ => exact ⟨[], (List.append_nil _).symm⟩

theorem adopted (ps : List Nat) (x : State) :
    (ps.foldl State.adopt x).alloc.metadata = x.alloc.metadata := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (x.adopt p)

theorem inherited (run : Run c g h s i u xs) :
    ∃ more, u.alloc.metadata = s.alloc.metadata ++ more := by
  induction run with
  | start ps _ => exact ⟨[], (adopted ps _).trans (List.append_nil _).symm⟩
  | system _ op _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := adds op
    exact ⟨a ++ b, by rw [← List.append_assoc, ← ha]; exact hb⟩
  | trim _ _ _ ih => exact ih
  | callback _ _ _ ih =>
    unfold State.returned
    split <;> exact ih

theorem Tail.resume (tail : Tail c g i u j t) (run : Run c g h s i u xs) :
    Run c g h s j t xs ∧ u.pending = t.pending ∧
      ∃ more, t.alloc.metadata = u.alloc.metadata ++ more := by
  induction tail with
  | nil => exact ⟨run, rfl, [], (List.append_nil _).symm⟩
  | system _ op borrow ih =>
    obtain ⟨past, eq, a, ha⟩ := ih
    obtain ⟨b, hb⟩ := adds op
    exact ⟨.system past op borrow, eq, a ++ b, by rw [← List.append_assoc, ← ha]; exact hb⟩

theorem seen (cut : Cut c g h s j t xs initial) : Seen c g h s j t xs initial := by
  obtain ⟨i, u, run, rfl, tail⟩ := cut
  obtain ⟨full, same, b, hb⟩ := tail.resume run
  obtain ⟨a, ha⟩ := inherited run
  refine ⟨full, ⟨i, u, run, rfl, same, tail⟩, ⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  intro eq
  have zero : s.alloc.metadata ++ (a ++ b) = s.alloc.metadata ++ [] := by
    rw [← List.append_assoc, ← ha, ← hb, List.append_nil, eq]
  have nil := (List.append_eq_nil_iff.mp (List.append_cancel_left zero)).1
  rw [ha, nil, List.append_nil]

theorem turns {n} (ok : Turns c g h s j t xs initial n) :
    (s.alloc.metadata.filter t.pending.pages).length ≤ n ∧
      (t.alloc.metadata = s.alloc.metadata →
        n = (s.alloc.metadata.filter t.pending.pages).length) := by
  have point := seen ok.1
  obtain ⟨more, before⟩ := point.before
  constructor
  · rw [ok.2, before, List.filter_append, List.length_append]
    exact Nat.le_add_right _ _
  · intro eq
    rw [ok.2, point.same eq]

variable {M : Type} {a : Api M} {x : World M} {w : Draft M} {b : Flush}

theorem operations {m} (ops : Operations a x w m b s t) :
    NativePrepare.Operations a x w (.normal m) b s t := by
  cases m with
  | immediate => exact ops
  | deferred => exact (seen ops).run

theorem early {e n} (ops : Early a x w e b s t n) :
    NativePrepare.Operations a x w (.normal e.mode) b s t := by
  cases e with
  | store | secondFlush | finalize => exact (seen ops.1).run
  | pending | firstFlush => exact ops.1
  | _ => exact ops

theorem law : Law :=
  ⟨fun _ _ _ _ _ _ _ _ => seen, fun _ _ _ _ _ _ _ _ _ => turns,
    fun _ _ _ _ _ _ _ => ⟨fun _ => operations, fun _ _ => early⟩⟩

end MVCC.SystemSplit
