-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Moves
import MoveCodeProof
import SubtreesProof
import CowProof

namespace MVCC.Moves
open Pages Cow

variable {c : Scope} {base h i j : Heap} {m : Plan} {s : Store}

theorem lookup (route : Route) (m : Plan) (p : Nat) :
    target route m p = some (m p) := by
  unfold target
  cases route <;> cases m p <;> rfl

theorem hit {route p q} (yes : target route m p = some (some q)) : m p = some q := by
  rw [lookup] at yes
  exact Option.some.inj yes

theorem exclusive (ok : Safe c h) {p} (mem : p ∈ h.ledger.members) :
    Exclusive c h p := ok.exclusive ((ok.owns p).mpr mem)

-- Build up the ownership set and the relocation map together. Retain
-- the old store as a witness that even a private source is distinct
-- from *all* reserved destinations, including unused ones.
structure Ready (c : Scope) (base h : Heap) (m : Plan) : Prop where
  run : Run c base h
  safe : Safe c h
  original : ∀ p raw, base.store p = some raw → h.store p = some raw
  reserved : Reserved c base.store h m
  accounted : Accounted base h m

theorem initial (ok : Safe c base) : Ready c base base (fun _ => none) := by
  refine ⟨.nil, ok, fun _ _ e => e, ⟨?_, ?_⟩, fun _ mem => .inl mem⟩
  · intro _ _ eq
    cases eq
  · intro _ _ _ eq
    cases eq

theorem Candidate.prepare (a : Candidate c s h) (ok : Safe c h) :
    Run c h a.tagged ∧ Safe c a.tagged ∧
    a.tagged.ledger.retire a.dest = some .freed := by
  have after := (ok.allocate a.space a.shape).1
  have owns := (after.owns a.dest).mpr (.head _)
  have written := after.write (raw := a.kind :: a.rest) owns a.shape.2.2
  have placed : Own c a.tagged a.dest := owns
  exact ⟨.snoc (.snoc .nil (.allocate _ _ a.space a.shape))
    (.write _ _ owns a.shape.2.2), written.1, (written.1.immediate _).mpr placed⟩

theorem appendRun (first : Run c base h) (second : Run c h i) : Run c base i := by
  induction second with
  | nil => exact first
  | snoc _ step ih => exact .snoc ih step

theorem Ready.unused (r : Ready c base h m) (a : Candidate c base.store h) :
    Fresh base.store a.dest := by
  intro p live
  let ⟨_, read⟩ := live
  exact a.space p ⟨_, r.original p _ read⟩

theorem Ready.tagged (r : Ready c base h m) (a : Candidate c base.store h)
    {p raw} (read : base.store p = some raw) : a.tagged.store p = some raw := by
  have ne := Ne.symm ((r.unused a) p ⟨_, read⟩).ne
  exact (away _ _ ne).trans ((away _ _ ne).trans (r.original p _ read))

theorem Ready.newDest (r : Ready c base h m) (a : Candidate c base.store h)
    {p q} (entry : m p = some q) : q ≠ a.dest :=
  Ne.symm (a.space q (r.reserved.1 _ _ entry).2.2.2.2.2.1).ne

theorem Ready.accept (r : Ready c base h m) (a : Candidate c base.store h)
    (missing : m a.src = none) :
    Ready c base a.tagged (assign m a.src a.dest) := by
  let ⟨run, ok, _⟩ := a.prepare r.safe
  refine ⟨appendRun r.run run, ok, fun _ _ => r.tagged a, ⟨?_, ?_⟩, ?_⟩
  · intro p q entry
    unfold assign at entry
    cases Nat.decEq p a.src with
    | isTrue eq =>
      subst p
      rw [ite_eq_left rfl] at entry
      rw [← Option.some.inj entry]
      exact ⟨⟨_, a.source⟩, r.unused a, a.order, exclusive ok (.head _)⟩
    | isFalse ne =>
      rw [ite_eq_right ne] at entry
      let ⟨src, f, order, held⟩ := r.reserved.1 _ _ entry
      exact ⟨src, f, order, exclusive ok (.tail _ held.2.1)⟩
  · intro p q t pt qt
    unfold assign at pt qt
    cases Nat.decEq p a.src with
    | isTrue eq =>
      rw [ite_eq_left eq] at pt
      cases Nat.decEq q a.src with
      | isTrue eq' => exact eq.trans eq'.symm
      | isFalse ne =>
        rw [ite_eq_right ne] at qt
        exact False.elim (r.newDest a qt (Option.some.inj pt).symm)
    | isFalse ne =>
      rw [ite_eq_right ne] at pt
      cases Nat.decEq q a.src with
      | isTrue eq =>
        rw [ite_eq_left eq] at qt
        exact False.elim (r.newDest a pt (Option.some.inj qt).symm)
      | isFalse ne' =>
        rw [ite_eq_right ne'] at qt
        exact r.reserved.2 _ _ _ pt qt
  · intro q mem
    cases mem with
    | head => exact .inr ⟨a.src, ite_eq_left rfl⟩
    | tail _ old =>
      cases r.accounted _ old with
      | inl prev => exact .inl prev
      | inr moved =>
        let ⟨p, entry⟩ := moved
        have ne : p ≠ a.src := by
          intro same
          rw [same, missing] at entry
          cases entry
        exact .inr ⟨p, (ite_eq_right ne).trans entry⟩

theorem kept {l : Ledger} {p q} (mem : q ∈ l.members) (ne : q ≠ p) :
    q ∈ (l.remove p).members :=
  List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr ne⟩

theorem Ready.reject (r : Ready c base h m) (a : Candidate c base.store h) :
    Ready c base a.discard m := by
  let ⟨run, ok, test⟩ := a.prepare r.safe
  have after := (ok.free test).1
  refine ⟨.snoc (appendRun r.run run) (.free _ test), after, ?_,
    ⟨?_, r.reserved.2⟩, ?_⟩
  · intro p raw read
    have ne := Ne.symm ((r.unused a) p ⟨_, read⟩).ne
    exact (away _ _ ne).trans (r.tagged a read)
  · intro p q entry
    let ⟨src, f, order, held⟩ := r.reserved.1 _ _ entry
    exact ⟨src, f, order, exclusive after (kept (.tail _ held.2.1) (r.newDest a entry))⟩
  · intro q mem
    let ⟨was, ne⟩ := Ledger.remaining mem
    cases was with
    | head => exact False.elim (ne rfl)
    | tail _ old => exact r.accounted q old

theorem prepare (ok : Safe c base) (plan : PlanSteps c base h m) :
    Ready c base h m := by
  induction plan with
  | empty => exact initial ok
  | accept _ a missing ih => exact ih.accept a missing
  | reject _ a ih => exact ih.reject a

-- A lookup needs no new call to uncommitted. Its write permission
-- follows from the reservations, including after earlier source frees.
theorem execute (r : Ready c base h m) (walk : Work c m h j) :
    Run c base j ∧ Safe c j ∧ Reserved c base.store j m ∧ Accounted base j m := by
  induction walk with
  | nil => exact ⟨r.run, r.safe, r.reserved, r.accounted⟩
  | @write before p q _ _ selected raw sized ih =>
    let ⟨run, ok, reserved, accounted⟩ := ih
    let ⟨_, _, order, grant⟩ := reserved.1 _ _ (hit selected)
    have test := (ok.owns q).mpr grant.2.1
    unfold capacity at sized
    rw [order] at sized
    have after := (ok.write test sized).1
    refine ⟨.snoc run (.write _ _ test sized), after, ⟨?_, reserved.2⟩, accounted⟩
    intro x y entry
    let ⟨src, f, same, held⟩ := reserved.1 _ _ entry
    exact ⟨src, f, same, exclusive after held.2.1⟩
  | @free before p q _ _ selected removed ih =>
    let ⟨run, ok, reserved, accounted⟩ := ih
    have old := (reserved.1 _ _ (hit selected)).1
    have after := (ok.free removed).1
    refine ⟨.snoc run (.free _ removed), after, ⟨?_, reserved.2⟩, ?_⟩
    · intro x y entry
      let ⟨src, f, order, held⟩ := reserved.1 _ _ entry
      exact ⟨src, f, order, exclusive after (kept held.2.1 (f _ old).ne)⟩
    · intro x mem
      exact accounted _ (Ledger.remaining mem).1

theorem law : Law := by
  refine ⟨lookup, ?_⟩
  intro c base plan m h ok steps work
  let ⟨run, after, reserved, counted⟩ := execute (prepare ok steps) work
  exact ⟨run, after, reserved, counted, (ok.run run).2.preserves ok.covered⟩

end MVCC.Moves
