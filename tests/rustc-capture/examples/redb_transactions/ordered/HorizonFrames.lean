-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PendingScan
import ReaderFrames

namespace MVCC.HorizonFrames
open Reclaim TypedCalls ReaderFrames MirEvidenceHorizonMir

-- Use the first key in the actual collection, with the fallback
-- applied only by the caller. The two work lookups occur on either
-- side of the pass over unpersisted data. Neither marks work done.
inductive Cursor where
  | start (keys : List Nat)
  | next (keys : List Nat)
  | item (id : Option Nat)
  | copied (id : Option Nat)
  | done (id : Option Nat)

def read (field : Nat) : MirView.Service Cursor
  | .start xs, .call 3 _ [.field (.result 2) i] =>
    if i = field then some (.next xs) else none
  | .next xs, .call 4 _ [.result 3] => some (.item xs.head?)
  | .item i, .call 5 _ [.result 4] => some (.copied i)
  | .copied i, .returned (.result 5) => some (.done i)
  | x, _ => some x

def exclusive : MirView.Service Cursor
  | .item i, .branch (.result 0) 0 => some (.copied i)
  | .copied i, .returned (.op "core::prelude::v1::Ok" [.input 2]) => some (.done i)
  | x, _ => some x

def referenced (w : Window) := Cutoff.keys w.pins
def work (w : Window) := Cutoff.keys w.work

def picked (w : Window) : Phase → Option Nat
  | .deferred _ => PendingScan.first (PendingScan.table w) (referenced w)
  | _ => (referenced w).head?

def ceiling (w : Window) (phase : Phase) :=
  match phase with
  | .durable n | .deferred n => Cutoff.successor n (picked w phase)
  | .after purge =>
    let stop := Cutoff.successor (w.latest + 1) (picked w phase)
    if purge = sentinel then stop else min stop (purge + 1)

def increment : Phase → MirView.Body
  | .deferred _ => body_volatileNext
  | .durable _ => body_durableNext
  | .after _ => body_afterNext

def Next (phase : Phase) : Option Nat → Option Call → Prop
  | some _, some t => Uses (increment phase) [] t
  | none, none => True
  | _, _ => False

inductive Source where
  | durable (tracker active : Call)
  | deferred (pending data system : Call)
  | after (tracker : Call)

structure Stack where
  source : Source
  add : Option Call

def Query (w : Window) : Phase → Source → Prop
  | .durable _, .durable a b => Uses body_oldest [] a ∧ Uses body_active [0] b
  | .deferred _, .deferred p a b =>
    PendingScan.Bound (PendingScan.table w) (referenced w) p ∧
    Uses body_oldWork [] a ∧ Uses body_oldWork [] b
  | .after _, .after a => Uses body_oldest [] a
  | _, _ => False

def Bound (w : Window) (phase : Phase) (s : Stack) :=
  Query w phase s.source ∧ Next phase (picked w phase) s.add

def Read (w : Window) : Phase → Source → Prop
  | .durable _, .durable a b =>
    Completed a (read 2) (.start (referenced w)) (.done (referenced w).head?) ∧
    Completed b exclusive (.item (referenced w).head?) (.done (referenced w).head?)
  | .deferred _, .deferred p a b =>
    PendingScan.Seen (PendingScan.table w) (referenced w) p ∧
    Completed a (read 9) (.start (work w)) (.done (work w).head?) ∧
    Completed b (read 9) (.start (work w)) (.done (work w).head?)
  | .after _, .after a =>
    Completed a (read 2) (.start (referenced w)) (.done (referenced w).head?)
  | _, _ => False

def Advanced : Option Nat → Option Call → Prop
  | some _, some t => t.events = [ReclaimCode.inc 0 (.input 2), .returned (.result 0)]
  | none, none => True
  | _, _ => False

structure Seen (w : Window) (phase : Phase) (s : Stack) : Prop where
  read : Read w phase s.source
  next : Advanced (picked w phase) s.add
  high : Cutoff.query w phase = some (ceiling w phase)
  low : Cutoff.lower w (ceiling w phase) = (work w).head?.getD (ceiling w phase)
  endPoint : argument w phase = some (ceiling w phase)
  beginAt : Reclaim.low w (ceiling w phase) = (work w).head?.getD (ceiling w phase)

def Law :=
  ∀ w phase, (∃ t, Bound w phase t) ∧ ∀ t, Bound w phase t → Seen w phase t

end MVCC.HorizonFrames
