-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Directory
import PathProof

namespace MVCC.Cow.Directory
open Gates Pages

variable {c : Scope} {base i j : Heap} {xs ys before after : List Nat}
  {next : Lookup} {key : Blob} {p q : Nat}

-- An old grant can be stale only while its page is dead. A later
-- allocation with the same number necessarily grants it again.
def Tracked (base j : Heap) (xs : List Nat) :=
  ∀ p, p ∈ base.ledger.members ∨ p ∈ xs →
    p ∈ j.ledger.members ∨ j.store p = none

theorem awayFrom {p : Nat} (prev : Tracked base i xs)
    (add : ∀ n, n ∈ ys → n = p ∨ n ∈ xs)
    (keep : ∀ n, n ≠ p → n ∈ i.ledger.members → n ∈ j.ledger.members)
    (same : ∀ n, n ≠ p → j.store n = i.store n)
    (atPage : p ∈ j.ledger.members ∨ j.store p = none) : Tracked base j ys := by
  intro n mem
  cases Nat.decEq n p with
  | isTrue eq => subst n; exact atPage
  | isFalse ne =>
    have old := prev n (mem.imp_right fun m => (add _ m).resolve_left ne)
    exact old.imp (keep n ne) (fun e => (same n ne).trans e)

theorem Edits.tracked (work : Edits c base j xs) (safe : Safe c base) :
    Run c base j ∧ Safe c j ∧ Tracked base j xs := by
  induction work with
  | nil =>
    exact ⟨.nil, safe, fun _ mem => .inl (mem.resolve_right List.not_mem_nil)⟩
  | alloc _ p raw fresh size ih =>
    let ⟨run, ok, prev⟩ := ih
    have step := Step.allocate (c := c) _ _ fresh size
    exact ⟨.snoc run step, (ok.step step).1,
      awayFrom prev (fun _ m => List.mem_cons.mp m)
        (fun _ _ m => .tail _ m) (fun _ ne => away _ _ ne) (.inl (.head _))⟩
  | transfer _ p live new off ih =>
    let ⟨run, ok, prev⟩ := ih
    have step := Step.transfer (c := c) _ live new off
    exact ⟨.snoc run step, (ok.step step).1,
      awayFrom prev (fun _ m => List.mem_cons.mp m)
        (fun _ _ m => .tail _ m) (fun _ _ => rfl) (.inl (.head _))⟩
  | insert _ p raw site fit _ gate size ih =>
    let ⟨run, ok, prev⟩ := ih
    have owned := ((decisions ok p site fit).1.mp gate).1
    have step := Step.write p _ ((ok.owns p).mpr owned) size
    exact ⟨.snoc run step, (ok.step step).1, awayFrom prev
      (fun _ m => List.mem_cons.mp m) (fun _ _ m => m)
      (fun _ ne => away _ _ ne) (.inl owned)⟩
  | write _ p raw test size ih =>
    let ⟨run, ok, prev⟩ := ih
    have step := Step.write p raw test size
    exact ⟨.snoc run step, (ok.step step).1, awayFrom (p := p) prev
      (fun _ m => .inr m) (fun _ _ m => m)
      (fun _ ne => away _ _ ne) (.inl ((ok.owns p).mp test))⟩
  | free _ p test ih =>
    let ⟨run, ok, prev⟩ := ih
    have step := Step.free (c := c) p test
    exact ⟨.snoc run step, (ok.step step).1, awayFrom (p := p) prev
      (fun _ m => .inr m) (fun _ ne m => Moves.kept m ne)
      (fun _ ne => away _ _ ne) (.inr (atPut _ _ _))⟩

theorem Search.head {s} (path : Search next key s p xs) : p ∈ xs := by
  cases path <;> exact .head _

theorem Search.page {s} (path : Search next key s p xs) (mem : q ∈ xs) :
    Live s q ∧ ∀ raw t, s q = some raw → next key raw = some t → t ∈ xs := by
  induction path with
  | leaf read stop =>
    rw [List.mem_singleton.mp mem]
    refine ⟨⟨_, read⟩, ?_⟩
    intro raw t hit move
    have eq := Option.some.inj (hit.symm.trans read)
    subst raw
    rw [stop] at move
    cases move
  | branch read go rest ih =>
    cases mem with
    | head =>
      refine ⟨⟨_, read⟩, ?_⟩
      intro raw t hit move
      have eq := Option.some.inj (hit.symm.trans read)
      subst raw
      have same := Option.some.inj (move.symm.trans go)
      subst t
      exact .tail _ rest.head
    | tail _ mem =>
      let ⟨live, later⟩ := ih mem
      exact ⟨live, fun raw t hit go => .tail _ (later raw t hit go)⟩

theorem Tracked.held (history : Tracked base i xs)
    (inList : p ∈ base.ledger.members ∨ p ∈ xs) (live : Live i.store p) :
    p ∈ i.ledger.members := by
  let ⟨_, entry⟩ := live
  exact (history p inList).resolve_right fun dead => by rw [dead] at entry; cases entry

theorem Flush.granted (path : Flush c next key base i j p q before after)
    (safe : Safe c base) : Granted c next key base j q after := by
  let ⟨xs, ys, reservation, callback, first, current⟩ := path.history
  let ⟨started, middle, left⟩ := reservation.tracked safe
  let ⟨finished, final, right⟩ := callback.tracked middle
  have run := Moves.appendRun started finished
  have each : ∀ n, n ∈ after → Permission c j n := by
    intro n mem
    have grant := right.held ((current n mem).imp_left fun prev =>
      left.held (.inr (first _ prev)) (path.reserved.page prev).1)
      (path.current.page mem).1
    exact ⟨grant, (final.owns n).mpr grant, final.writable grant,
      ((decisions final n .replaceOnly true).1.mpr ⟨grant, rfl⟩)⟩
  refine ⟨run, final, (safe.run run).2.preserves safe.covered,
    rfl, each _ path.current.head, each, ?_⟩
  intro n raw t mem hit move
  exact ⟨move, each t ((path.current.page mem).2 _ t hit move)⟩

theorem law : Law :=
  ⟨fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ safe path => path.granted safe⟩

end MVCC.Cow.Directory
