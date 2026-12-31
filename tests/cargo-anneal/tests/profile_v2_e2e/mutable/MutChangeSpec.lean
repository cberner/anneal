-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPeekSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {a : Profile}

-- Apply a run before asking the inner cursor to move or remove.
-- This call leaves a removal's delayed seek for the inner method.
inductive AppliedRun (z : Storage a) (i : Image) :
    State → List Entry → List Entry → Image → State → List Event → Prop where
  | idle {pos l r} : AppliedRun z i (clean i.root pos) l r i (clean i.root pos) []
  | deferred {k l r} :
    AppliedRun z i (reseeking i.root k) l r i (reseeking i.root k) []
  | flushed {h desc xs j pos log} (result : Resumed z z.resume i h desc xs j pos log) :
    AppliedRun z i (h.cursor i desc xs) (h.live desc xs).before (h.live desc xs).after
      j (clean j.root pos) log

-- Both the fetch and any pop use this installed tree. In particular
-- the path cannot be a stale path saved before a split or a deletion.
structure Located (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (j : Image) (pos : Data) (log : List Event) : Prop where
  trace : ∃ t first last, AppliedRun z i s l r j t first ∧
    Settled z j l r t (clean j.root pos) last ∧ log = first ++ last
  valid : Valid a j
  path : At a j pos l r

-- Record an edit only for an accepted insertion or a returned removal.
-- Endpoint reads, moves and rejected keys are still public calls.
inductive Edit where
  | skip
  | put (e : Entry)
  | erase (e : Entry)

structure Reply where
  out : Data
  log : List Event
  edit : Edit

inductive Changed (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (d : Side) : Bool → Image → State → List Entry → List Entry → Reply → Prop where
  | moved {j pos first out next u v log}
      (here : Located z i s l r j pos first)
      (seen : Seen a j z.access.allow true d pos l r out next u v log)
      (read : Gives a j (neighbor d l r) out) :
    Changed z i s l r d false j (clean j.root next) u v ⟨ok out, first ++ log, .skip⟩
  | exhausted {j pos first log}
      (here : Located z i s l r j pos first) (spent : d.spent l r)
      (stop : Visit a j z.access.allow d pos pos (ok (flag false)) log) :
    Changed z i s l r d true j (clean j.root pos) l r ⟨ok absent, first ++ log, .skip⟩
  | removed {j pos first t x e u v log p k}
      (here : Located z i s l r j pos first)
      (pick : Selected a j z.access.allow d pos l r t x e u v log)
      (supply : ∃ g, z.remove j t x (d.slot x) = .grant p g)
      (applied : Applied a j p (d.slot x) k)
      (pair : OldPair a j p (d.slot x) e)
      (erased : Deleted a j k e u v) :
    Changed z i s l r d true k (reseeking k.root e.1) u v
      ⟨ok (present (p.guards (d.slot x) e)), first ++
        (log ++ popLog j x (d.slot x) e (ok (p.guards (d.slot x) e)) k.root), .erase e⟩

inductive ChangeFault (z : Storage a) (i : Image) (d : Side) :
    State → List Entry → List Entry → Bool → Error → State → List Event → Recovery → Prop where
  | flush {h desc xs erase why t log image}
      (fail : Interrupted z z.resume i h desc xs why t log image) :
    ChangeFault z i d (h.cursor i desc xs) (h.live desc xs).before (h.live desc xs).after
      erase why t (log ++ poisonLog t) (afterFlush none image)
  | settle {s l r erase j t first log} (applied : AppliedRun z i s l r j t first)
      (fail : Unsettled z j t log) :
    ChangeFault z i d s l r erase z.settle.error (clean j.root absent) (first ++ log)
      (.stored j none)
  | visit {s l r erase j pos first next log} (here : Located z i s l r j pos first)
      (fail : Visit a j z.access.allow d pos next z.access.error.result log) :
    ChangeFault z i d s l r erase z.access.error (clean j.root next) (first ++ log)
      (.stored j none)
  | pop {s l r j pos first t x e u v log why root}
      (here : Located z i s l r j pos first)
      (pick : Selected a j z.access.allow d pos l r t x e u v log)
      (fail : z.remove j t x (d.slot x) = .failed why root) :
    ChangeFault z i d s l r true why (clean root absent)
      (first ++ (log ++ popLog j x (d.slot x) e why.result root)) .popFailed

def Changes (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (d : Side) (erase : Bool) :=
  (∃ j t u v reply, Changed z i s l r d erase j t u v reply ∧ Ready a j t u v ∧
    Public (change erase d) s [] reply.out t false reply.log) ∨
  ∃ why t log recovery, ChangeFault z i d s l r erase why t log recovery ∧
    Public (change erase d) s [] why.result t true log

def Changing : Prop :=
  ∀ a i s l r, Ready a i s l r → ∀ d erase (z : Storage a), Changes z i s l r d erase

end MutCursor
