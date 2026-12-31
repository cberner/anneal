-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterLoopSpec
import FlushFrameSpec

namespace TableProgress.Keep
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)
open Filter (answer previous returned)

-- An editor has two mutable loans. External movement, leaf close and
-- splice can each publish a new header and append retired pages, even
-- on an error exit. Only the selected transitions are installed.
structure Loans where
  now : Flush.Install
  close : Flush.Install
  splice : Flush.Install

def fixedLoans (u : Flush.Install) : Loans := ⟨u, u, u⟩

-- A run may already be open when a predicate stops at the high bound.
-- Closing a dirty leaf can fail before the final partial splice.
structure Pending where
  pos : Option Data
  removed : List Data
  detached : Bool
  poisoned : Bool
  rewrite : Option (Data × Scan.Side)
  leaf : Except Data (Data × Data)
  splice : Option Data
  loans : Loans

def Pending.state (r : Pending) := Data.fields [r.pos.elim absent present,
  .vector r.removed, boolean r.detached, boolean r.poisoned,
  r.rewrite.elim absent (fun a => present (.fields [a.1, Filter.side a.2])), absent]

def Pending.dirty (r : Pending) := r.pos.isSome && !r.removed.isEmpty

def Pending.endResult (r : Pending) :=
  if r.poisoned then some previous else
  if r.dirty then match r.leaf with
    | .error e => some e
    | .ok _ => r.splice
  else if r.rewrite.isSome then r.splice else none

def Pending.owner (r : Pending) (a : Flush.Owner) := r.loans.now.apply a

def Pending.closed (r : Pending) : Flush.Install :=
  if r.poisoned then r.loans.now else
  if r.dirty then match r.leaf with
    | .error _ => r.loans.close
    | .ok _ => r.loans.splice
  else if r.rewrite.isSome then r.loans.splice else r.loans.now

-- A dirty leaf either fails and poisons the cursor or closes into
-- an intermediate editor state. The final splice consumes the open
-- path. A clean, rewrite-free cursor keeps its position and pins.
def Pending.after (r : Pending) : Pending :=
  if r.poisoned || (!r.dirty && r.rewrite.isNone) then r else
    ⟨none, [], !r.dirty && r.detached, r.endResult.isSome, none, .ok (unit, unit), none,
      fixedLoans r.closed⟩

def Pending.events (r : Pending) (a : Flush.Owner) : List Event :=
  let v := (r.owner a).editor r.state
  let post := (r.after.owner a).editor r.after.state
  let last := fun w => Event.mk .splice [w] (returned (answer r.splice) post)
  let dir := Filter.side (r.rewrite.elim .front Prod.snd)
  let close := fun out next => Event.mk .closeLeaf [v, dir] (returned out next)
  if r.poisoned then [] else
  if r.dirty then match r.leaf with
    | .error e => [close (err e) post]
    | .ok (out, mid) =>
      let next := (r.loans.close.apply a).editor mid
      [close (ok out) next, last next]
  else [⟨.splice, [v], returned (answer r.endResult) post⟩]

-- A step of the mutable cursor returns the loan on both exits. The
-- helpers may close leaves while traveling. No trace of the enclosing
-- scan, no list of pending calls and no result of a retry is supplied.
structure Motion where
  peek : Nat → Pending → Pending
  move : Nat → Bool → Pending → Pending

structure Plan where
  owner : Flush.Owner
  predicate : Data
  policy : Filter.Policy
  cmp : Compare
  hi : Endpoint Bytes
  motion : Motion

def Plan.clean (p : Plan) (pos : Option Data) : Pending :=
  ⟨pos, [], false, false, none, .ok (unit, unit), none, fixedLoans p.owner.unchanged⟩

def Plan.atState (p : Plan) (s : Pending) := (s.owner p.owner).editor s.state

def Plan.inside (p : Plan) (x : Entry) := earlier p.cmp x (upper p.hi)

def Plan.peek (p : Plan) (s u : Pending) (v : Data) : Event :=
  ⟨.peekRight, [p.atState s], returned v (p.atState u)⟩

def Plan.visit (p : Plan) (s u : Pending) (x : Entry) (inside : Bool) : List Event :=
  let ref := p.policy.reference x
  [p.peek s u (ok (present ref)), ⟨.keyBytes, [ref], .bytes x.1⟩,
    ⟨.below, [input false p.hi, .bytes x.1], boolean inside⟩]

def Plan.change (p : Plan) (s u t : Pending) (x : Entry) (keep : Bool) (v : Data) :=
  let modify := if keep then Service.moveRight else .discard
  p.visit s u x true ++ Filter.test ⟨p.atState u, p.predicate⟩ p.policy keep x ++
    [Event.mk modify [p.atState u] (returned v (p.atState t))]

def finish (a : Flush.Owner) (s : Pending) : Event :=
  ⟨.finishRemovals, [(s.owner a).editor s.state],
    returned (answer s.endResult) ((s.after.owner a).editor s.after.state)⟩

-- A fault before the end of the scan skips the first finish. On normal
-- exhaustion (or the high bound), finish runs before retain_scan returns.
structure Result where
  steps : List Event
  cause : Option Data
  tested : Nat
  pending : Pending

def Result.error (r : Result) := r.cause.or r.pending.endResult

def Result.post (r : Result) := if r.cause.isSome then r.pending else r.pending.after

def Plan.endScan (p : Plan) (s : Pending) (es : List Event) : Result :=
  ⟨es ++ [finish p.owner s], none, 0, s⟩

def Plan.fail (p : Plan) (s u : Pending) (e : Data) : Result :=
  ⟨[p.peek s u (err e)], some e, 0, u⟩

def prepend (es : List Event) (r : Result) : Result :=
  {r with steps := es ++ r.steps, tested := r.tested + 1}

def Pass (p : Plan) : Nat → Pending → List Entry → Result
  | n, s, [] =>
    let u := p.motion.peek n s
    match p.policy.readFault n with
    | some e => p.fail s u e
    | none => p.endScan u [p.peek s u (ok absent)]
  | n, s, x :: xs =>
    let u := p.motion.peek n s
    match p.policy.readFault n with
    | some e => p.fail s u e
    | none =>
      if p.inside x then
        let keep := p.policy.accepts n x
        let t := p.motion.move n keep u
        match p.policy.actionFault n with
        | some e => ⟨p.change s u t x keep (err e), some e, 1, t⟩
        | none => prepend (p.change s u t x keep (ok (.word 1))) (Pass p (n + 1) t xs)
      else p.endScan u (p.visit s u x false)

def afterSeek (p : Plan) (lo : Endpoint Bytes) (rows : List Entry) :=
  rows.dropWhile (fun e => earlier p.cmp e (lower lo))

def Plan.seek (p : Plan) (lo : Endpoint Bytes) (pos fault : Option Data) : Event :=
  ⟨.seek, [p.atState (p.clean none), offset (lower lo)],
    returned (answer fault) (p.atState (p.clean pos))⟩

def process (p : Plan) (lo : Endpoint Bytes) (rows : List Entry) (pos fault : Option Data) : Result :=
  let seek := p.seek lo pos fault
  match fault with
  | some e => ⟨[seek], some e, 0, p.clean pos⟩
  | none =>
    let r := Pass p 0 (p.clean pos) (afterSeek p lo rows)
    {r with steps := seek :: r.steps}

def args (p : Plan) (lo : Endpoint Bytes) :=
  [p.atState (p.clean none), input false lo, input false p.hi, p.predicate]

def Scan (p : Plan) (lo : Endpoint Bytes) (rows : List Entry) (pos fault : Option Data) :=
  let r := process p lo rows pos fault
  Writes .retainScan (args p lo) r.steps (answer r.error) (p.atState r.post) ∧
    r.tested ≤ (forward p.cmp (lower lo) (upper p.hi) rows).length

def LoopLaw := ∀ p lo rows pos fault, Scan p lo rows pos fault

end TableProgress.Keep
