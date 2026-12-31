-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkActivateSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)
open Filter (side answer returned previous)

structure Effect where
  error : Option Data
  after : Data

def Effect.call (x : Effect) (op : Service) (s : Data) (d : Scan.Side) :=
  grab op s d (returned (answer x.error) x.after)

def finishes (op : Method) (s : Data) (d : Scan.Side) (es : List Event) (x : Effect) :=
  Writes op [s, side d] es (answer x.error) x.after

-- The callback uses the same cursor and outcome as finish_pending_removals.
-- Even when it fails, with_live_cursor has restored a state and drained
-- the release queue before the enclosing function inspects the result.
structure Live where
  before : Keep.Pending
  park : Effect

def Live.after (r : Live) := r.before.after

def Live.current (r : Live) := live r.before.state

def Live.exit (r : Live) (a : Flush.Owner) (d : Scan.Side) (other settled : Data) :=
  ends (drained (r.after.owner a)) d (live r.after.state) other settled r.after.poisoned

def Live.events (r : Live) (a : Flush.Owner) (d : Scan.Side) (other settled : Data) :=
  work (r.before.owner a) r.after.loans.now d r.before.state other .finishRemovals (answer r.before.endResult)
    r.after.state r.after.poisoned settled

-- Short circuit after a failed activation or finish. Parking is the
-- last call only if both succeeded. A non-pending end stays untouched.
def Apply (a : Flush.Owner) (d : Scan.Side) (other settled : Data) :=
  (∀ k, let v := idle k
        let s := ends a d v other settled false
        Writes .applyPending [s, side d] [grab .endRef s d v] (ok unit) s) ∧
  (∀ v, let s := ends a d (live v) other settled false
        Writes .applyPending [s, side d] [grab .endRef s d (live v)] (ok unit) s) ∧
  ∀ b, let v := waiting b
       let s := ends a d v other settled false
       let inspect := grab .endRef s d v
       (∀ e next, let fail : Effect := ⟨some e, next⟩
                  finishes .applyPending s d [inspect, fail.call .activate s d] fail) ∧
       ∀ (owner : Flush.Owner) (r : Live) saved,
         let start : Effect := ⟨none, ends (r.before.owner owner) d r.current saved absent false⟩
         let post := r.exit owner d saved absent
         let es := [inspect, start.call .activate s d] ++ r.events owner d saved absent
         Keep.Cleanup owner r.before ∧
         match r.before.endResult with
         | some e => finishes .applyPending s d es ⟨some e, post⟩
         | none => finishes .applyPending s d (es ++ [r.park.call .park post d]) r.park

def sound (s : Data) (failure : Option Data) : Event := ⟨.sound, [s], answer failure⟩

-- Unlike apply_pending, flush_end eagerly parks a live end on both
-- outcomes. Result::and reports the earlier error when both fail.
def FlushEnd (a : Flush.Owner) (d : Scan.Side) (other settled : Data) :=
  (∀ v, let s := ends a d v other settled true
        Writes .flushEnd [s, side d] [sound s (some previous)] (err previous) s) ∧
  (∀ (v : Rest) (x : Effect), let s := ends a d v.data other settled false
    finishes .flushEnd s d [sound s none, grab .endRef s d v.data, x.call .applyPending s d] x) ∧
  ∀ r : Live, let s := ends (r.before.owner a) d r.current other settled false
              let post := r.exit a d other settled
              let es := [sound s none, grab .endRef s d r.current] ++
                r.events a d other settled ++ [r.park.call .park post d]
              Keep.Cleanup a r.before ∧ finishes .flushEnd s d es
                ⟨r.before.endResult.or r.park.error, r.park.after⟩

def calls (s : Data) (x y : Effect) :=
  [x.call .flushEnd s .front, y.call .flushEnd x.after .back]

def Close (s : Data) (x y : Effect) :=
  let failure := x.error.or y.error
  let es := calls s x y
  Writes .rangeClose [s] es (answer failure) y.after ∧
  ∀ pred lost,
    let old : Filter.Context := ⟨s, pred⟩
    let new : Filter.Context := ⟨y.after, pred⟩
    let failed := failure.isSome || lost
    let check := if failure.isSome then [] else [Event.mk .rangePoisoned [y.after] (boolean lost)]
    let out := new.self (.closed failed)
    Writes .extractClose [old.self .running] (es ++ check) (answer failure) out ∧
    Filter.AfterClose old ⟨x.error, y.error, lost, x.after, y.after⟩ .running ∧
    ∀ tx,
      let outer := Filter.publicHandle (old.self .running) tx
      let done := Filter.publicHandle out tx
      let finish := Event.mk .extractClose [old.self .running] (returned (answer failure) out)
      Writes .publicClose [outer] [finish] (answer failure) done ∧
      Writes .publicDrop [outer] (finish :: Filter.poison tx failed) unit done

-- A close plan supplies finite external results, not pre-existing
-- executions. Recompute the two calls with the same intermediate range.
inductive Action where
  | poisoned (v : Data)
  | rest (v : Rest) (x : Effect)
  | active (r : Live)

def Action.input (a : Flush.Owner) (d : Scan.Side) (other settled : Data) : Action → Data
  | .poisoned v => ends a d v other settled true
  | .rest v _ => ends a d v.data other settled false
  | .active r => ends (r.before.owner a) d r.current other settled false

def Action.result (s : Data) : Action → Effect
  | .poisoned _ => ⟨some previous, s⟩
  | .rest _ x => x
  | .active r => ⟨r.before.endResult.or r.park.error, r.park.after⟩

def Both (a nextOwner : Flush.Owner) (left right : Action) (other settled saved next : Data) :=
  let s := Action.input a .front other settled left
  let x := Action.result s left
  let y := Action.result x.after right
  x.after = Action.input nextOwner .back saved next right →
    (∃ es, finishes .flushEnd s .front es x) ∧
    (∃ es, finishes .flushEnd x.after .back es y) ∧ Close s x y

structure Progress : Prop where
  resolution : Law
  fields : ∀ a d v other settled lost, Ends a d v other settled lost
  bounds : ∀ p d, Bound p d
  parked : ∀ a d other settled lost, Parked a d other settled lost
  saved : ∀ a p d ids det other settled rw err u, Saved a p d ids det other settled rw err u
  seek : ∀ a d b pending other pos e, Seek a d b pending other pos e
  resume : ∀ (w : Scan.World) h t, KeyOrder w.cfg w.cmp →
    Scan.Routing w.cfg w.cmp w.search → Update.Valid w.cfg w.store h t →
    (Update.rows t).length < 2 ^ 64 → ∀ pool sum b d fault,
    Scan.LegalGap w.cfg (gap b.bound d) → Resume w pool h t sum b d fault
  activate : ∀ a t d b other v s pos, Activate a t d b other v s pos
  repair : ∀ a t u d b other v s pos, Repair a t u d b other v s pos
  apply : ∀ a d other settled, Apply a d other settled
  flush : ∀ a d other settled, FlushEnd a d other settled
  close : ∀ s x y, Close s x y
  both : ∀ a b l r o s v n, Both a b l r o s v n

end TableProgress.Park
