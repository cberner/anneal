-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSnapshotClient
import PublicAnswersProof

namespace MVCC.PublicSnapshot
open Isolation PublicMap PublicIsolation PublicAnswers
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State}
  {xs zs : Steps} {g k : Handle} {a b : Snap}

theorem returned {op z i q value} (owned : y.owns i g a)
    (event : ReaderEvents.Invoke f y op z) (eq : op = .answer i g q value) :
    serves g.kind q ∧ QueryCalls.Reply f y.store a.root q value := by
  cases event with
  | start attempt =>
    cases attempt with
    | early why => cases why <;> cases eq
    | build page =>
      rw [GuardOps.attempt] at eq
      split at eq <;> cases eq
  | answer _ _ has use seen =>
    cases eq
    rw [Readers.Has.unique has owned] at seen
    exact ⟨use, seen⟩
  | _ => cases eq

variable {c d : RangeLog.Ledger}

theorem consult (owned : y.owns x.db.readers.next g a)
    (answers : Answers f x y.store a.root) (q : Query) (ok : Request q) (result : Answer) :
    Consult f x y t g d q result ↔
      RangeLog.Permits d x.db.readers.next g q ∧ (bindingAt f x).isSome = true ∧
        result = expected x.current.user.data q := by
  constructor
  · intro visit
    obtain ⟨op, _, tick⟩ := visit
    cases op with
    | read event =>
      have observed := returned owned event rfl
      exact ⟨RangeLog.allowed tick, (answers.2 _ ok _).mp observed.2⟩
  · intro reply
    have run := (answers.2 _ ok _).mpr reply.2
    rcases reply with ⟨table | ⟨borrow, p, found, kind, openIt, rfl⟩, _, right⟩
    · have use : serves g.kind q := by rw [table]; trivial
      exact ⟨.read (.answer q _ owned use run), _, .quiet table⟩
    · subst result
      have use : serves g.kind (.scan p.span.lo p.span.hi p.span.reverse) := by
        rw [borrow]
        trivial
      exact ⟨.read (.answer _ _ owned use run), _, .complete found borrow kind openIt⟩

theorem one (drive : PublicDriver.Law) (readers : OrderedTrees.Law)
    (start : PublicDriver.Ready f x.acquire s) (empty : RangeLog.Vacant c x.db.readers.next)
    {n dir h v} (tail : Survives f x s xs y t g a c d)
    (available : SharedView.ReaderAt f x n dir h v y t a) :
    Surviving f x s n dir h v xs y t g a c d := by
  have path := ((drive f).2 _ _ start).2 _ _ _ _ _ tail.1
  have answers := PublicAnswers.law readers _ _ _ _ _ _ _ _ _ available
  refine ⟨path, ?_, available, answers, consult tail.2 answers⟩
  intro m p found kind
  have record := path.walks _ empty _ _ found kind
  refine ⟨record, ?_⟩
  obtain ⟨_, _, walk, _, _⟩ := record
  have fresh : x.acquire.owns x.db.readers.next x.db.readers.first x.current.user :=
    ⟨⟨x.current.user, [x.db.readers.first]⟩, Readers.write_here _ _, .head _, rfl⟩
  exact (walk.fixed (PublicMap.laws f) start.valid fresh).2

theorem compare (drive : PublicDriver.Law) (readers : OrderedTrees.Law)
    (ok : PublicDriver.Ready f x s) (start : PublicDriver.Ready f x.acquire s)
    (empty : RangeLog.Vacant c x.db.readers.next) : Compare f x s c := by
  have known := QueryCalls.law readers
  obtain ⟨n, dir, h, v, stored, view, every, both⟩ :=
    SharedView.law readers f x s ok.valid ok.service ok.roots.current
  have retain : ∀ xs y t g a d, Survives f x s xs y t g a c d → Retained f x s xs y t g a :=
    fun _ _ _ _ _ _ tail => ⟨(((drive f).2 _ _ start).2 _ _ _ _ _ tail.1).physical, tail.2⟩
  have read : ∀ xs y t g a d, Survives f x s xs y t g a c d →
      Surviving f x s n dir h v xs y t g a c d := fun _ _ _ _ _ _ tail =>
    one drive readers start empty tail (every _ _ _ _ _ (retain _ _ _ _ _ _ tail))
  refine ⟨n, dir, h, v, stored, view, read, ?_⟩
  intro xs y t g a d zs z u k b endPos left right
  have l := read _ _ _ _ _ _ left
  have r := read _ _ _ _ _ _ right
  let ⟨agreement, calls, cleared⟩ := both _ _ _ _ _ _ _ _ _ _
    (retain _ _ _ _ _ _ left) (retain _ _ _ _ _ _ right)
  refine ⟨⟨l.held.safe.original, r.held.safe.original⟩, ?_, ?_, ?_, ?_, calls⟩
  · intro q bounds reply
    exact (l.answers.2 q bounds reply).trans (r.answers.2 q bounds reply).symm
  · intro q lo hi first last
    exact agreement.2.1 q lo hi ((known f _ _).2.2.1 _ _ first) ((known f _ _).2.2.1 _ _ last)
  · intro absent q data found
    exact agreement.2.2.1 absent q data ((known f _ _).2.2.1 _ _ found)
  · intro empty
    have data := cleared empty
    refine ⟨data.1, data.2, ?_⟩
    intro q bounds
    rw [l.answers.2 q bounds, r.answers.2 q bounds, empty, data.2]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem acquire (drive : PublicDriver.Law) (readers : OrderedTrees.Law)
    (ok : PublicDriver.Ready f x s) (empty : RangeLog.Vacant c x.db.readers.next) :
    Acquisition f x s c := by
  have step := (ReaderEvents.law readers f x ok.valid).1 (.build true)
  have result : GuardOps.attempt x (.build true) = (.begin x.db.readers.next, x.acquire) := by
    rw [GuardOps.attempt]
    cases x.current.user.root <;> rfl
  have actual := step.1
  have event := step.2
  rw [result] at actual event
  have op : PublicDriver.Invoke f x s (beginRead x) x.acquire s := .read event
  have opened := (((drive f).2 _ _ ok).1 _ _ _ op).2.2
  exact ⟨actual, op, compare drive readers ok opened empty⟩

theorem law (drive : PublicDriver.Law) (readers : OrderedTrees.Law) : Law := by
  intro f pool bits xs x s c init path
  have replayed := ((drive f).2 _ _ ((drive f).1 pool bits init)).2 _ _ _ _ _ path
  have high := replayed.fresh (fun _ _ _ => rfl)
  exact ⟨replayed, acquire drive readers replayed.ready (high _ (Nat.le_refl _))⟩

end MVCC.PublicSnapshot
