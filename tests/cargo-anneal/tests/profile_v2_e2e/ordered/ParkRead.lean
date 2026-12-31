-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkChain
import UpdateBuild
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open Filter (side answer returned)

variable {c : Config} {a : Flush.Owner} {w : Devices c}

-- Pay for the first access and, after a mismatch, the one retry.
-- A missing root, a denied page and an actual leaf are distinct.
theorem fetch (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (b : Pinned c) (d retry) :
    ∃ p e, ReadAt a w b.batch d retry p e := by
  let r := w.read a.root d retry
  have same : r.header = a.root := ok d retry
  have legal : Scan.LegalGap r.w.cfg (gap b.batch.bound d) := by
    rw [r.same]
    have h := b.legal
    cases d <;> cases eq : b.batch.bound <;> rw [eq] at h <;> exact h
  have base := r.valid
  have small := r.small
  unfold ReadAt
  change ∃ p e, r.header = a.root ∧ ∃ es, Flush.Seek a.pool (r.tree.elim absent (fun t => Flush.rootAt t r.sum))
    (gap b.batch.bound d) es (answer e) (landed p) ∧ _
  generalize eq : r.tree = t at base small ⊢
  cases t with
  | none => exact ⟨none, none, same, [], ⟨rfl, .more 11 rfl (.done 14 rfl rfl)⟩, rfl, rfl, rfl⟩
  | some tree =>
    rw [Update.singleton] at small
    obtain ⟨z, good⟩ := Flush.refocus r.order r.route base small _ legal a.pool r.sum r.fault
    have copy := good
    obtain ⟨_, _, x, _, _, _, _, _, _, _, reached⟩ := copy
    have witness := reached
    cases reached with
    | refused _ _ ret | interrupted _ _ _ _ ret =>
      exact ⟨none, some _, same, _, ret, _, x, good, witness, rfl, rfl⟩
    | positioned _ seen _ _ ret =>
      exact ⟨some (found w x _), none, same, _, ret, _, x, good, witness, rfl, _, seen, rfl⟩

-- Each erase may publish a different root. Resolve reads the next
-- input from that returned slot, including on the failure edge.
private theorem retained (w : Devices c) (r : Request) (b : Batch) (xs)
    (ok : Readable w.read r.owner.root) (link : r.install = w.erase) :
    Readable w.read (resolve r b xs).owner.root := by
  induction xs generalizing r with
  | nil => exact ok
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    have next : Readable w.read (r.next x).owner.root := by
      change Readable w.read (r.loan x).root
      unfold Request.loan
      split
      · exact ok
      · rw [link]; exact w.published _ ok _
    rw [resolve]
    cases r.reply r.owner x.1 with
    | error _ => exact next
    | ok _ => exact ih _ next link

private theorem eraseBatch (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (b : Pinned c) (d) (q : Still c) :
    let s := fun t => ends t d (idle b.batch.bound) q.data absent
    ∃ (e : Option Data) (t : Flush.Owner), Readable w.read t.root ∧
      Chain w [⟨.resolveBatch, [s a false, b.batch.data], returned (answer e) (s t e.isSome)⟩] := by
  let v := Rest.mk false (input false b.batch.bound)
  let r : Request := ⟨c, a, (match d with | .front => v | .back => q.rest),
    (match d with | .front => q.rest | .back => v), w.reply, w.erase⟩
  obtain ⟨xs, paid⟩ := law r b.batch b.rows b.valid
  have done := Chain.resolve (w := w) r b xs rfl rfl rfl paid
  let out := resolve r b.batch xs
  refine ⟨out.failure, out.owner, retained w r _ _ ok rfl, ?_⟩
  cases d <;> exact done

inductive Loaded where
  | fresh (p : Option Focus)
  | dirty (p : Focus) (i : Nat) (rest : List Nat)

def Loaded.cursor (w : Devices c) (a : Flush.Owner) : Loaded → Keep.Pending
  | .fresh p => w.edit a (p.map focus) [] false false none
  | .dirty p i rest => w.edit a (some (focus p)) (i :: rest) true false none

def Started (a : Flush.Owner) (w : Devices c) (d : Scan.Side) (b : Pinned c)
    (other settled : Data) (q : Still c) :=
  let s := ends a d (waiting b.batch) other settled false
  ∃ t : Flush.Owner, Readable w.read t.root ∧
    ((∃ (e : Data) (v : Still c) (lost : Bool),
      Settles w .activate s d ⟨some e, ends t d v.data q.data absent lost⟩) ∨
    ∃ l : Loaded, Settles w .activate s d
      ⟨none, ends t d (live (l.cursor w t).state) q.data absent false⟩)

private theorem retry (a after : Flush.Owner) (w : Devices c)
    (ok : Readable w.read after.root) (d) (b : Pinned c) (other settled)
    (q : Still c) (pos : Data)
    (checked : Chain w (compare a after d b.batch other q.data settled pos false)) :
    Started a w d b other settled q := by
  have stale := checked.join (.cons (.release (land pos))
    (.write (a := after) d (idle .unbounded) q.data absent false))
  obtain ⟨e, t, valid, erase⟩ := eraseBatch after w ok b d q
  refine ⟨t, valid, ?_⟩
  have act := repair a after t d b.batch other q.data settled pos
  cases e with
  | some e =>
    exact .inl ⟨e, .quiet b.batch.bound, true, _, (act.2.1 e).1, stale.join erase⟩
  | none =>
    obtain ⟨p, err, paid⟩ := fetch t w valid b d true
    have step := Chain.seek (pending := false) paid (seek t d b.batch false q.data (landed p) err)
    cases err with
    | some e =>
      exact .inl ⟨e, .quiet b.batch.bound, false, _, (act.2.1 e).2, (stale.join erase).join step⟩
    | none =>
      refine .inr ⟨.fresh p, ?_⟩
      have chain := (stale.join erase).join (step.cons (.write (a := t) d (idle b.batch.bound) q.data absent false))
      cases p <;> exact ⟨_, act.2.2 _, chain⟩

private theorem matched (a after : Flush.Owner) (w : Devices c)
    (ok : Readable w.read after.root) (d) (b : Pinned c) (other settled)
    (q : Still c) (p : Focus)
    (checked : Chain w (compare a after d b.batch other q.data settled p.pos true)) :
    Started a w d b other settled q := by
  refine ⟨after, ok, ?_⟩
  have restored := (repair a after after d b.batch other q.data settled p.pos).1
  have chain := checked.join (.write (a := after) d (idle .unbounded) q.data absent false)
  have dirty := b.dirty
  cases eq : b.batch.indexes with
  | nil => exact False.elim (dirty eq)
  | cons i ids =>
    refine .inr ⟨.dirty p i ids, ?_⟩
    have paid : Settles w .activate (ends a d (waiting b.batch) other settled false) d
        ⟨none, ends after d (live (state p.pos b.batch.indexes true false none)) q.data absent false⟩ :=
      ⟨_, restored, chain⟩
    rw [eq] at paid
    exact paid

private theorem restart (a after : Flush.Owner) (w : Devices c)
    (ok : Readable w.read after.root) (d) (b : Pinned c)
    (other settled) (q : Still c)
    (start : Chain w (opening a after d (waiting b.batch) other q.data settled none)) :
    Started a w d b other settled q := by
  obtain ⟨p, e, paid⟩ := fetch after w ok b d false
  let v := waiting b.batch
  have step := Chain.seek (pending := true) paid (seek after d b.batch true q.data (landed p) e)
  cases e with
  | some e =>
    have ret := ((activate a after d b.batch other q.data settled (landed p)).2.2 true e).2
    exact ⟨after, ok, .inl ⟨e, .pending b, false, _, ret, start.join step⟩⟩
  | none =>
    have check : Chain w (compare a after d b.batch other q.data settled (landed p) (agrees p b.batch)) :=
      start.join (step.cons (.cons (.read ..) (.cons (.write ..) (.check p b.batch))))
    cases p with
    | none => exact retry a after w ok d b other settled q absent check
    | some tip =>
      cases eq : agrees (some tip) b.batch <;> rw [eq] at check
      · exact retry a after w ok d b other settled q tip.pos check
      · exact matched a after w ok d b other settled q tip check

theorem startPending (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root)
    (d) (b : Pinned c)
    (peer : Entry c) (settled) : ∃ q, Started a w d b peer.data settled q := by
  let v := waiting b.batch
  let other := peer.data
  obtain ⟨q, fail, after, valid, paid⟩ := putAway a w ok (flip d) peer v settled
  have first : Chain w (opening a after d v other q.data settled fail) := by
    refine .cons (.read ..) ?_
    have issued := paid.call .park
    cases d <;> exact issued
  refine ⟨q, ?_⟩
  cases fail with
  | some e =>
    have ret := ((activate a after d b.batch other q.data settled absent).2.2 true e).1
    exact ⟨after, valid, .inl ⟨e, .pending b, true, _, ret, first⟩⟩
  | none => exact restart a after w valid d b other settled q first

end TableProgress.Park
