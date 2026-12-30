-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonDevice

namespace MVCC.HorizonImage
open Reclaim HorizonFrames DeviceCall

abbrev Input (M : Type) := Invocation M HorizonDevice.State

inductive Calls (M : Type) where
  | durable (pins active : Input M)
  | deferred (pending data system : Input M)
  | after (pins : Input M)

structure Query (M : Type) where
  calls : Calls M
  add : Option (Input M)

abbrev Sample := Query (ReplayDevice.Tracked HorizonDevice.State)

variable {M : Type}

def tracker (w : Window) := HorizonDevice.oldest (referenced w)
def active (w : Window) := HorizonDevice.active (referenced w).head?
def pending (w : Window) := HorizonDevice.pending (PendingScan.table w) (referenced w)
def unprocessed (w : Window) := HorizonDevice.work (work w)

def Reading (w : Window) : Phase → Calls M → Prop
  | .durable _, .durable a b => Started (tracker w) a ∧ Started (active w) b
  | .deferred _, .deferred p a b =>
    Started (pending w) p ∧ Started (unprocessed w) a ∧ Started (unprocessed w) b
  | .after _, .after a => Started (tracker w) a
  | _, _ => False

def Advance (p : Phase) : Option Nat → Option (Input M) → Prop
  | some n, some i => Started (HorizonDevice.advance p n) i
  | none, none => True
  | _, _ => False

def Entered (w : Window) (p : Phase) (q : Query M) :=
  Reading w p q.calls ∧ Advance p (picked w p) q.add

def ReadBack (w : Window) : Phase → Calls M → Source → Prop
  | .durable _, .durable a b, .durable x y =>
    DeviceCall.Bound (tracker w) a x ∧ DeviceCall.Bound (active w) b y
  | .deferred _, .deferred p a b, .deferred k x y =>
    DeviceCall.Bound (pending w) p k ∧ DeviceCall.Bound (unprocessed w) a x ∧
      DeviceCall.Bound (unprocessed w) b y
  | .after _, .after a, .after x => DeviceCall.Bound (tracker w) a x
  | _, _, _ => False

def AdvancedBy (p : Phase) :
    Option Nat → Option (Input M) → Option TypedCalls.Call → Prop
  | some n, some i, some t => DeviceCall.Bound (HorizonDevice.advance p n) i t
  | none, none, none => True
  | _, _, _ => False

-- Both lookups of the work set precede marking. The optional
-- increment receives the actual selected id, never the fallback.
structure Applied (w : Window) (p : Phase) (q : Query M) (t : Stack) : Prop where
  read : ReadBack w p q.calls t.source
  add : AdvancedBy p (picked w p) q.add t.add
  input : HorizonFrames.Bound w p t
  result : Seen w p t

def Law :=
  ∀ w p, (∃ q : Sample, Entered w p q) ∧ ∀ M (q : Query M), Entered w p q →
    ∀ t, HorizonFrames.Bound w p t → Applied w p q t

end MVCC.HorizonImage
