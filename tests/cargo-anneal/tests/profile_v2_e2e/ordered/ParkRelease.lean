-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkRead
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open Filter (side answer returned)

variable {c : Config} {a : Flush.Owner} {w : Devices c}

-- Closing a dirty leaf empties its index vector. The only possible
-- remaining position after finish is a clean leaf, with no open run.
private def Parkable (a : Flush.Owner) (w : Devices c) (d : Scan.Side) (other settled : Data)
    (r : Keep.Pending) :=
  ∃ (p : Spot c) (q : Still c) (lost : Bool) (failure : Option Data),
    (Entry.active p).data = live r.after.state ∧
    Settles w .park (ends (drained (r.after.owner a)) d (live r.after.state) other settled r.after.poisoned) d
      ⟨failure, ends (drained (r.after.owner a)) d q.data other absent lost⟩

private theorem gone (a : Flush.Owner) (w : Devices c) (d other settled) (r : Keep.Pending) (det)
    (empty : r.after.state = state absent [] det r.after.poisoned none) : Parkable a w d other settled r := by
  refine ⟨.off det r.after.poisoned, .quiet .unbounded, r.after.poisoned, none, congrArg live empty.symm, ?_⟩
  rw [empty]
  exact Chain.fromOff (a := drained (r.after.owner a)) d other settled r.after.poisoned det r.after.poisoned

private theorem clean (a : Flush.Owner) (w : Devices c) (d other settled p det) :
    Parkable a w d other settled (w.edit a (some (focus p)) [] det false none) := by
  have clean : CanSave c p [] det := fun h => False.elim (h rfl)
  obtain ⟨q, failure, run⟩ := fromTip (drained a) w p d [] det other settled none clean
  exact ⟨.on p [] det none clean, q, _, _, rfl, run⟩

private theorem active (a : Flush.Owner) (w : Devices c) (d other settled) (p : Spot c) :
    Parkable a w d other settled (p.cursor w a) := by
  cases p with
  | off det lost => cases lost <;> exact gone _ _ _ _ _ _ det rfl
  | on p ids det rw _ =>
    cases ids with
    | nil =>
      cases rw with
      | none => exact clean a w d other settled p det
      | some _ => exact gone _ _ _ _ _ _ det rfl
    | cons _ _ => exact gone _ _ _ _ _ _ false rfl

private theorem loaded (a : Flush.Owner) (w : Devices c) (d other) (p : Loaded) :
    Parkable a w d other absent (p.cursor w a) := by
  cases p with
  | fresh slot =>
    cases slot with
    | none => exact gone _ _ _ _ _ _ false rfl
    | some x => exact clean a w d other absent x false
  | dirty _ _ _ => exact gone _ _ _ _ _ _ false rfl

-- Only the posts of the operations actually called can become the
-- new owner. In particular, a failed close never installs the splice.
private theorem readableAfter (w : Devices c) (r : Keep.Pending)
    (initial : Readable w.read r.loans.now.root)
    (close : Readable w.read r.loans.close.root)
    (splice : Readable w.read r.loans.splice.root) :
    Readable w.read r.after.loans.now.root := by
  unfold Keep.Pending.after
  split
  · exact initial
  · change Readable _ r.closed.root
    unfold Keep.Pending.closed
    split
    · exact initial
    split
    · cases r.leaf <;> first | exact close | exact splice
    · split <;> first | exact splice | exact initial

private def Finished (a : Flush.Owner) (w : Devices c) (d other settled) (r : Keep.Pending) :=
  r.owner a = a ∧ Readable w.read (r.after.owner a).root ∧
  Chain w (work (r.owner a) r.after.loans.now d r.state other .finishRemovals (answer r.endResult)
    r.after.state r.after.poisoned settled)

private theorem paid (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (d other settled pos ids det lost rw) :
    Finished a w d other settled (w.edit a pos ids det lost rw) := by
  let r := w.edit a pos ids det lost rw
  refine ⟨rfl, ?_, .worked (.finish a pos ids det lost rw (Keep.cleanup ..))⟩
  have mid : Readable w.read (if r.dirty then r.loans.close.apply a else a).root := by
    split
    · exact w.published a ok _
    · exact ok
  exact readableAfter w r ok (w.published a ok _) (w.published _ mid _)

private theorem pending (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (d) (b : Pinned c) (peer : Entry c) (settled) :
    let s := ends a d (waiting b.batch) peer.data settled false
    ∃ (f : Facing c) (e : Option Data) (t : Flush.Owner), Readable w.read t.root ∧
      Settles w .applyPending s d ⟨e, f.view t d⟩ := by
  let other := peer.data
  have inspect := Chain.read (a := a) (w := w) d (waiting b.batch) other settled false
  have run := (applyPending a d other settled).2.2 b.batch
  obtain ⟨q, t, valid, fail | success⟩ := startPending a w ok d b peer settled
  · obtain ⟨e, v, lost, start⟩ := fail
    exact ⟨⟨.rest v, .rest q, absent, lost⟩, some e, t, valid, _, run.1 e _, inspect.cons (start.call .start)⟩
  · obtain ⟨l, start⟩ := success
    let r := l.cursor w t
    let z := drained (r.after.owner t)
    obtain ⟨p, v, lost, e, same, park⟩ := loaded t w d q.data l
    let x := Live.mk r ⟨e, ends z d v.data q.data absent lost⟩
    have proof : Finished t w d q.data absent r := by cases l <;> exact paid _ _ valid ..
    obtain ⟨initial, liveRoot, workDone⟩ := proof
    have first : Settles w .activate (ends a d (waiting b.batch) other settled false) d
        ⟨none, ends (r.owner t) d (live r.state) q.data absent false⟩ := by
      rw [initial]; exact start
    have steps := (inspect.cons (first.call .start)).join workDone
    have act := (run.2 t x q.data).2
    cases eq : x.before.endResult with
    | some err =>
      rw [eq] at act
      refine ⟨⟨.active p, .rest q, absent, r.after.poisoned⟩, some err, z, liveRoot, ?_⟩
      change Settles _ _ _ _ ⟨_, ends z d (Entry.active p).data q.data absent _⟩
      rw [same]
      exact ⟨_, act, steps⟩
    | none =>
      rw [eq] at act
      exact ⟨⟨.rest v, .rest q, absent, lost⟩, e, z, liveRoot, _, act, steps.join (park.call .park)⟩

private theorem quiet (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (d) (q : Still c) (peer : Entry c) (settled) :
    let s := ends a d q.data peer.data settled false
    ∃ (f : Facing c) (e : Option Data) (t : Flush.Owner), Readable w.read t.root ∧
      Settles w .applyPending s d ⟨e, f.view t d⟩ := by
  cases q with
  | pending b => exact pending a w ok d b peer settled
  | quiet k =>
    exact ⟨⟨.rest (.quiet k), peer, settled, false⟩, none, a, ok, _,
      (applyPending a d peer.data settled).1 k, .read ..⟩

-- The live and pending branches have different short circuits. The
-- former always runs park, including after a failed leaf close.
theorem releaseEnd (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (d) (s : Facing c) :
    ∃ (f : Facing c) (e : Option Data) (t : Flush.Owner), Readable w.read t.root ∧
      Settles w .flushEnd (s.view a d) d ⟨e, f.view t d⟩ := by
  obtain ⟨here, peer, settled, lost⟩ := s
  let other := peer.data
  have flush := flushEnd a d other settled
  cases lost with
  | true =>
    exact ⟨⟨here, peer, settled, true⟩, some Filter.previous, a, ok, _, flush.1 _,
      .sound d here.data other settled true⟩
  | false =>
    have check := Chain.sound (a := a) (w := w) d here.data other settled false
    have inspect := Chain.read (a := a) (w := w) d here.data other settled false
    cases here with
    | rest q =>
      obtain ⟨f, e, t, valid, run⟩ := quiet a w ok d q peer settled
      exact ⟨f, e, t, valid, _, flush.2.1 q.rest _, check.cons (inspect.cons (run.call .apply))⟩
    | active p =>
      let r := p.cursor w a
      let z := drained (r.after.owner a)
      obtain ⟨_, v, lost, e, _, park⟩ := active a w d other settled p
      let x := Live.mk r ⟨e, ends z d v.data other absent lost⟩
      have proof : Finished a w d other settled r := by cases p <;> exact paid _ _ ok ..
      obtain ⟨initial, valid, closeLeaf⟩ := proof
      have aligned : (Entry.active p).data = x.current := by
        cases p with
        | off => rfl
        | on _ _ _ rw _ => cases rw <;> rfl
      have pay := (flush.2.2 x).2
      change x.before.owner a = a at initial
      rw [initial, ← aligned] at pay
      exact ⟨⟨.rest v, peer, absent, lost⟩, r.endResult.or e, z, valid, _, pay,
        ((check.cons inspect).join closeLeaf).join (park.call .park)⟩

-- The back flush receives the front flush's returned tree, even on an
-- error. Closing selects the first error without discarding either loan.
theorem released : Released := by
  intro c a w ok s v
  obtain ⟨mid, e, b, valid, front⟩ := releaseEnd a w ok .front s
  obtain ⟨last, g, z, final, back⟩ := releaseEnd b w valid .back mid.flip
  exact ⟨⟨e, mid.view b .front⟩, ⟨g, last.view z .back⟩, mid, last, b, z,
    front, rfl, back, rfl, valid, final, close ..,
    (endsCorrect z .back _ _ _ last.lost).2.2.1, fun _ _ => Filter.finalize ..⟩

end TableProgress.Park
