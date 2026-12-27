-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySweepSpec
import EntryPrune
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

-- The three copies of the range loop have disjoint locals. Keep
-- the page and both branch arguments across each iteration. The
-- iterator carries the exact next index and the original upper bound.
def stage (m : Merge) : List (Nat × Data) :=
  match m.job with
  | .leaf page tag arg removed =>
    [(123, .bytes page), (124, .tagged tag [arg]), (125, view m.p.c page),
     (137, .word (LeafEdit.count page - removed)), (143, .word m.p.neighbor),
     (154, m.peer), (168, view m.p.c m.page)]
  | .child x n =>
    [(387, num x.1), (388, .word x.2.toNat), (389, .word m.p.neighbor),
     (394, m.peer), (408, m.peerView n)]
  | .group a n =>
    [(577, a.childrenArg), (578, a.keysArg), (579, .word m.p.neighbor),
     (584, m.peer), (598, m.peerView n)]

def iterator (m : Merge) :=
  match m.job with
  | .leaf .. => 236
  | .child .. => 423
  | .group .. => 613

def pc (m : Merge) :=
  match m.job with
  | .leaf .. => 118
  | .child .. => 217
  | .group .. => 318

def before (m : Merge) :=
  match m.job with
  | .leaf .. => 128
  | .child .. => 227
  | .group .. => 328

def after (m : Merge) :=
  match m.job with
  | .leaf .. => 167
  | .child .. => 270
  | .group .. => 394

def state (m : Merge) (i : Nat) :=
  live m.p m.job.input ++ stage m ++ [(iterator m, Data.range i m.p.n)]

def loop (b : Bool) (m : Merge) (post : Data → Prop) (stop : Resume.Next)
    (i : Nat) :=
  Dispatch.Path (repair b) post stop (pc m) (Dispatch.pack (state m i))

def visit (b : Bool) (m : Merge) (post : Data → Prop) (stop : Resume.Next)
    (pos : Nat) :=
  Dispatch.Path (repair b) post stop pos
    (Dispatch.pack (state m (m.p.neighbor + 1)))

variable {m : Merge} {es : List Event} {i : Nat} {b : Bool}
  {post : Data → Prop} {stop : Resume.Next}

theorem skip (more : i < m.p.n) (atPos : i = m.p.i)
    (rest : loop b m post stop (i + 1) es) : loop b m post stop i es := by
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .more rfl more (.jump rfl (.yes rfl atPos
        (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236] ?_))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .more rfl more (.jump rfl (.yes rfl atPos
        (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423] ?_))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .more rfl more (.jump rfl (.yes rfl atPos
        (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613] ?_))))
      all_goals exact rest

theorem beginVisit (more : m.p.neighbor < m.p.n)
    (peer : m.p.neighbor ≠ m.p.i)
    (rest : visit b m post stop (before m) es) :
    loop b m post stop m.p.neighbor (readNode m.p m.p.neighbor ++ es) := by
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl peer
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236] ?_))))))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl peer
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423] ?_))))))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl peer
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613] ?_))))))))
      all_goals exact rest

end Direct.Repair
