-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimCut
import TrimTurns

namespace MVCC.TrimRun
open Reclaim TrimPolicy TrimCut TrimTurns FileSpace
open ServiceOps (State)

def short (s : State) (l : Layout) :=
  decide (trailing s.alloc l < l.width / 2)

def calculation (force : Bool) (s : State) (l : Layout) : Calc :=
  if 0 < l.last ∧ trailing s.alloc l = l.width then .all
  else .part (decide (0 < l.last)) force

def finish (force : Bool) (s : State) (l : Layout) : Loop :=
  if trailing s.alloc l = 0 then .empty
  else if short s l && !force then .scarce
  else .zero (short s l) (calculation force s l)

def after (force : Bool) (s : State) (l : Layout) := smaller l (reduction force s l)

-- No branch or size delta is supplied. For each reduction, read the
-- same last-region bitmap that resize_to will change. In maximum mode
-- the next call to trailing_free_pages reads the resized state.
inductive Run : Bool → State → Layout → State → Layout → Loop → Prop where
  | stop {force s l} (none : reduction force s l = 0) :
      Run force s l s l (finish force s l)
  | done {s l bits xs} (pos : reduction false s l ≠ 0)
      (change : Resize s l (reduction false s l) bits xs) :
      Run false s l (s.resized bits xs) (after false s l)
        (.done (short s l) (calculation false s l))
  | more {s l bits xs y h rest} (pos : reduction true s l ≠ 0)
      (change : Resize s l (reduction true s l) bits xs)
      (tail : Run true (s.resized bits xs) (after true s l) y h rest) :
      Run true s l y h (.more (short s l) (calculation true s l) rest)

def Extend (d : Disk) (s t : State) :=
  ∀ c (g : Isolation.Stage) h x (i : Work) xs, i.disk = d → g.irreversible.isSome = true →
    ServiceOps.Run c g h x i s xs → ServiceOps.Run c g h x i t xs

def Settled (s : State) (l : Layout) :=
  trailing s.alloc l = 0 ∨ (l.last = 0 ∧ l.width = 1)

structure Seen (d : Disk) (force : Bool) (s : State) (l : Layout)
    (y : State) (h : Layout) (turn : Loop) : Prop where
  ready : TrimCut.Ready d y h
  returned : shrunk turn = true ↔ reduction force s l ≠ 0
  unchanged : shrunk turn = false → y = s ∧ h = l
  strict : shrunk turn = true → TrimCut.strict l h
  prefixOf : ∀ r i, before h r i → before l r i
  retains : Remains s y h
  settled : force = true → Settled y h
  fields : y = s.resized y.alloc.bitmap y.alloc.free
  service : Extend d s y

def AnyRun :=
  ∀ d force s l y h turn, TrimCut.Ready d s l → Run force s l y h turn →
    Seen d force s l y h turn ∧
    (∃ call, TypedCalls.Uses MirEvidenceTrimMir.body_shrink (path turn) call) ∧
    ∀ call, TypedCalls.Uses MirEvidenceTrimMir.body_shrink (path turn) call →
      call.events.filter calls = actions turn ∧ call.state 0 = result (shrunk turn)

-- A two-turn run with a live page. The final maximum-shrink result
-- requires the second turn in the actual typed call record.
def Example :=
  let l : Layout := ⟨1, 4, 4, 2⟩
  let h : Layout := ⟨0, 3, 4, 2⟩
  let turn := Loop.more false .all (.more true (.part false true) .empty)
  ∃ (d : Disk) (s y : State), Live d.arena.store 0 ∧ TrimCut.Ready d s l ∧ Run true s l y h turn ∧
    Seen d true s l y h turn ∧
    ∃ t, TypedCalls.Uses MirEvidenceTrimMir.body_shrink (path turn) t ∧
      t.state 0 = result true ∧
      ¬TypedCalls.Uses MirEvidenceTrimMir.body_shrink (path (.done false .all)) t

def Law := AnyRun ∧ Example

end MVCC.TrimRun
