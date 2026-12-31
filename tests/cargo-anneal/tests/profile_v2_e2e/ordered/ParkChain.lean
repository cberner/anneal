-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkChainSpec
import ParkClose
import MultiFree
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open Filter (side answer returned)

variable {c : Config} {a : Flush.Owner} {w : Devices c}

theorem Chain.cons {e es} (h : Chain w [e]) (t : Chain w es) : Chain w (e :: es) :=
  .join h t

theorem Settles.call {m s d x op} (h : Settles w m s d x) (site : Link op m) :
    Chain w [x.call op s d] := by
  obtain ⟨_, run, children⟩ := h
  exact .call site run children

theorem Chain.read (d v other settled lost) :
    Chain w [grab .endRef (ends a d v other settled lost) d v] :=
  .simple .read (endsCorrect a d v other settled lost).1

theorem Chain.write (d v other settled lost) :
    Chain w [grab .endMut (ends a d v other settled lost) d v] :=
  .simple .write (endsCorrect a d v other settled lost).2.1

theorem Chain.sound (d v other settled lost) :
    Chain w [Park.sound (ends a d v other settled lost) (if lost then some Filter.previous else none)] := by
  cases lost <;> exact .simple .sound (endsCorrect a d v other settled _).2.2.2

theorem Chain.freed : Chain w [⟨.drainFreed, [Flush.tree a], unit⟩] :=
  .drain (Multi.freeLaw.2 a.pool a.root)

theorem Chain.worked {u : Flush.Install} {d v other op out next lost settled}
    (child : Chain w [⟨op, [a.editor v], returned out ((u.apply a).editor next)⟩]) :
    Chain w (work a u d v other op out next lost settled) :=
  .cons (.write ..) (.cons child (.cons (.simple .unpack rfl) (.cons (.write ..) .freed)))

theorem Chain.fromRest (d : Scan.Side) (v : Rest) (other settled : Data) (lost : Bool) :
    Settles w .park (ends a d v.data other settled lost) d
      ⟨none, ends a d v.data other absent lost⟩ :=
  ⟨_, (parked a d other settled lost).1 v, .write ..⟩

theorem Chain.fromOff (d other settled lost det poison) :
    Settles w .park (ends a d (live (state absent [] det poison none)) other settled lost) d
      ⟨none, ends (drained a) d (idle .unbounded) other absent lost⟩ := by
  obtain ⟨edge, run⟩ := (parked a d other settled lost).2 det poison
  exact ⟨_, run, .cons (.write ..) (.cons (.simple .edge edge) (.cons (.write ..) .freed))⟩

private theorem image (p d ids det) (valid : CanSave c p ids det) :
    ∃ q : Still c, savedEnd p d ids = q.data := by
  cases ids with
  | nil => exact ⟨.quiet (p.bound d), rfl⟩
  | cons i ids =>
    obtain ⟨legal, rows, good⟩ := (valid (by intro h; cases h)).2 d
    exact ⟨.pending ⟨_, rows, good, legal, by intro h; cases h⟩, rfl⟩

def parkedOwner (a : Flush.Owner) (w : Devices c) (p : Focus) (det : Bool) (rw : Option Data) :=
  let moved := state p.pos [] det false rw
  if rw.isSome then drained ((w.install a (.splice moved)).apply a) else drained a

theorem fromTip (a : Flush.Owner) (w : Devices c) (p : Focus) (d ids det other settled rw)
    (valid : CanSave c p ids det) :
    ∃ (q : Still c) (failure : Option Data),
      Settles w .park (ends a d (live (state p.pos ids det false rw)) other settled false) d
        ⟨failure, ends (parkedOwner a w p det rw) d q.data other absent failure.isSome⟩ := by
  obtain ⟨q, same⟩ := image p d ids det valid
  let moved := state p.pos [] det false rw
  let fail := w.splice moved
  let u := w.install a (.splice moved)
  refine ⟨q, if rw.isSome then fail else none, ?_⟩
  rw [← same]
  have run := saved a p d ids det other settled rw fail u
  have pin : Chain w (if ids.isEmpty then [] else [⟨.toArc, [p.page], .page p.image⟩]) := by
    cases ids with
    | nil => exact .nil
    | cons _ _ => exact .snapshot p
  cases rw with
  | none =>
    exact ⟨_, run, .join (.join (.join (.cons (.write ..) (.bound (bound p d))) pin) .nil)
      (.cons (.write ..) .freed)⟩
  | some x =>
    exact ⟨_, run, .join (.join (.join (.cons (.write ..) (.bound (bound p d))) pin)
      (.worked (u := u) (.splice a moved _))) (.cons (.write ..) .freed)⟩

theorem putAway (a : Flush.Owner) (w : Devices c) (ok : Readable w.read a.root) (d)
    (cur : Entry c) (other settled) :
    ∃ (q : Still c) (failure : Option Data) (b : Flush.Owner), Readable w.read b.root ∧
      Settles w .park (ends a d cur.data other settled false) d
        ⟨failure, ends b d q.data other absent failure.isSome⟩ := by
  cases cur with
  | rest q => exact ⟨q, none, a, ok, Chain.fromRest d q.rest other settled false⟩
  | active p =>
    cases p with
    | off det lost =>
      exact ⟨.quiet .unbounded, none, drained a, ok, Chain.fromOff d other settled false det lost⟩
    | on p ids det rw valid =>
      let change := rw.map fun x => Data.fields [x.1, side x.2]
      obtain ⟨q, failure, done⟩ := fromTip a w p d ids det other settled change valid
      refine ⟨q, failure, parkedOwner a w p det change, ?_, done⟩
      unfold parkedOwner
      dsimp only
      split
      · exact w.published a ok _
      · exact ok

end TableProgress.Park
