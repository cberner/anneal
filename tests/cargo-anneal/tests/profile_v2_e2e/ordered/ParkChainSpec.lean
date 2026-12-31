-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkCloseSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open Filter (side answer returned)

-- The root is a mutable loan: each descent reads the *then-current*
-- header through it. Resolution can change the tree between reads.
-- Neither snapshot supplies a cursor, a trace or a successful outcome.
structure Image (c : Config) where
  w : Scan.World
  same : w.cfg = c
  order : KeyOrder w.cfg w.cmp
  route : Scan.Routing w.cfg w.cmp w.search
  height : Nat
  tree : Option View
  sum : Nat
  valid : Update.Valid w.cfg w.store height tree
  small : (Update.rows tree).length < 2 ^ 64
  fault : Page → Data

def Image.header {c : Config} (r : Image c) :=
  r.tree.elim absent (fun t => Flush.rootAt t r.sum)

-- Resolve a header at call time, not at construction of the range.
-- The storage service preserves this condition on each returned loan.
-- In particular a retry after deletion need not use the first image.
def Readable {c : Config} (read : Data → Scan.Side → Bool → Image c) (root : Data) :=
  ∀ d retry, (read root d retry).header = root

inductive Change where
  | erase (key : Bytes)
  | close (state : Data)
  | splice (state : Data)

structure Devices (c : Config) where
  read : Data → Scan.Side → Bool → Image c
  key : Bytes → Nat → Bytes
  edge : Bytes → Scan.Side → Bytes
  closeLeaf : Data → Except Data (Data × Data)
  splice : Data → Option Data
  reply : Flush.Owner → Bytes → Except Data (Option Data)
  install : Flush.Owner → Change → Flush.Install
  published : ∀ a, Readable read a.root → ∀ op, Readable read (install a op).root

variable {c : Config}

def Devices.erase (w : Devices c) (a : Flush.Owner) (k : Bytes) := w.install a (.erase k)

def Devices.edit (w : Devices c) (a : Flush.Owner) (pos : Option Data) (ids : List Nat)
    (det lost : Bool) (rw : Option (Data × Scan.Side)) : Keep.Pending :=
  let r : Keep.Pending := ⟨pos, ids.map Data.word, det, lost, rw, .ok (unit, unit), none,
    Keep.fixedLoans a.unchanged⟩
  let leaf := w.closeLeaf r.state
  let mid := if r.dirty then match leaf with
    | .ok x => x.2
    | .error _ => r.state
  else r.state
  let close := w.install a (.close r.state)
  let current := if r.dirty then close.apply a else a
  {r with
    leaf := leaf
    splice := w.splice mid
    loans := ⟨a.unchanged, close, w.install current (.splice mid)⟩}

structure Pinned (c : Config) where
  batch : Batch
  rows : List Spec.Entry
  valid : Valid c batch rows
  legal : Scan.Legal c batch.bound
  dirty : batch.indexes ≠ []

inductive Still (c : Config) where
  | quiet (k : Endpoint Bytes)
  | pending (p : Pinned c)

def Still.rest : Still c → Rest
  | .quiet k => ⟨false, input false k⟩
  | .pending p => ⟨true, p.batch.data⟩

def Still.data (q : Still c) := q.rest.data

-- A live end with removals has a position and detached guards. If it
-- is parked, the captured image admits lookup of every recorded index.
def CanSave (c : Config) (p : Focus) (ids : List Nat) (det : Bool) :=
  ids ≠ [] → det = true ∧ ∀ d, Scan.Legal c (p.bound d) ∧
    ∃ xs, Valid c ⟨p.bound d, p.image, ids⟩ xs

inductive Spot (c : Config) where
  | off (det poison : Bool)
  | on (p : Focus) (ids : List Nat) (det : Bool) (rw : Option (Data × Scan.Side))
      (valid : CanSave c p ids det)

def focus (p : Focus) := Data.fields [p.path, p.leaf]

def Spot.cursor (w : Devices c) (a : Flush.Owner) : Spot c → Keep.Pending
  | .off det lost => w.edit a none [] det lost none
  | .on p ids det rw _ => w.edit a (some (focus p)) ids det false rw

inductive Entry (c : Config) where
  | rest (q : Still c)
  | active (p : Spot c)

def Entry.data : Entry c → Data
  | .rest q => q.data
  | .active (.off det lost) => live (state absent [] det lost none)
  | .active (.on p ids det rw _) =>
    live (state p.pos ids det false (rw.map fun x => .fields [x.1, side x.2]))

structure Facing (c : Config) where
  here : Entry c
  peer : Entry c
  settled : Data
  lost : Bool

def Facing.view (s : Facing c) (a : Flush.Owner) (d : Scan.Side) :=
  ends a d s.here.data s.peer.data s.settled s.lost

def Facing.flip (s : Facing c) : Facing c := ⟨s.peer, s.here, s.settled, s.lost⟩

def landed (p : Option Focus) := p.elim absent Focus.pos

def found (w : Devices c) (x : Scan.Focus) (bs : Bytes) : Focus :=
  ⟨Pop.pathRef, x.tip.page, bs, x.tip.pos, x.tip.len, w.key bs, w.edge bs⟩

def agrees (p : Option Focus) (b : Batch) : Bool :=
  p.elim false (fun x => decide (x.image = b.page))

def ReadAt (a : Flush.Owner) (w : Devices c) (b : Batch) (d : Scan.Side)
    (retry : Bool) (p : Option Focus) (e : Option Data) :=
  let r := w.read a.root d retry
  let g := gap b.bound d
  r.header = a.root ∧
  ∃ es, Flush.Seek a.pool r.header g es (answer e) (landed p) ∧
    match r.tree with
    | none => es = [] ∧ p = none ∧ e = none
    | some t => ∃ z x, Flush.Refocus r.w a.pool r.height t r.sum g r.fault z ∧
        Flush.Reached r.w a.pool t r.sum g r.fault x z ∧ z.result = answer e ∧
        (match e with
         | some _ => p = none
         | none => ∃ bs, r.w.store x.tip.page = some bs ∧ p = some (found w x bs))

inductive Link : Service → Method → Prop where
  | park : Link .park .park
  | start : Link .activate .activate
  | apply : Link .applyPending .applyPending

inductive Atomic : Service → Method → Prop where
  | read : Atomic .endRef .endRef
  | write : Atomic .endMut .endMut
  | sound : Atomic .sound .sound
  | unpack : Atomic .intoState .intoState
  | edge : Atomic .parkBound .parkBound

-- A service reply at a split in the controller is not evidence of
-- progress. Supply the actual terminating child execution on the same
-- input, result and returned loan. Chain is inductive: the children
-- cannot refer to an outstanding call, even through another service.
inductive Chain (w : Devices c) : List Event → Prop where
  | nil : Chain w []
  | join {xs ys} (x : Chain w xs) (y : Chain w ys) : Chain w (xs ++ ys)
  | simple {op m vs out} (site : Atomic op m) (run : Run m vs [] out) :
      Chain w [⟨op, vs, out⟩]
  | call {op m s d es x} (site : Link op m) (run : finishes m s d es x)
      (children : Chain w es) : Chain w [x.call op s d]
  | bound {p d ids detached lost rw} (run : Bound p d) :
      Chain w [grab .parkBound (state p.pos ids detached lost rw) d (input false (p.bound d))]
  | snapshot (p : Focus) : Chain w [⟨.toArc, [p.page], .page p.image⟩]
  | release (v) : Chain w [⟨.dropValue, [v], unit⟩]
  | drain {a : Flush.Owner} (ok : ∀ it free, Multi.Drain a.pool a.root it free) :
      Chain w [⟨.drainFreed, [Flush.tree a], unit⟩]
  | splice (a : Flush.Owner) (v det) :
      Chain w [⟨.splice, [a.editor v], returned (answer (w.splice v))
        (((w.install a (.splice v)).apply a).editor (state absent [] det (w.splice v).isSome none))⟩]
  | finish (a : Flush.Owner) (pos ids det lost rw)
      (run : Keep.Cleanup a (w.edit a pos ids det lost rw)) :
      Chain w [Keep.finish a (w.edit a pos ids det lost rw)]
  | seek {a b d pending other p e} (read : ReadAt a w b d (!pending) p e)
      (run : Seek a d b pending other (landed p) e) : Chain w
      [grab .seekEnd (ends a d (stopped b pending) other absent false) d (report (landed p) e)]
  | check (p) (b : Batch) : Chain w [⟨.matchesPage, [land (landed p), .page b.page],
      TreeFlow.boolean (agrees p b)⟩]
  | resolve (r : Request) (b : Pinned c) (xs : List (Nat × Spec.Entry))
      (cfg : r.cfg = c) (reply : r.reply = w.reply) (install : r.install = w.erase)
      (paid : AtIndexes r b.batch b.rows xs) :
      Chain w [⟨.resolveBatch, [r.range false, b.batch.data],
        returned (answer (resolve r b.batch xs).failure)
          ({r with owner := (resolve r b.batch xs).owner}.range (resolve r b.batch xs).failure.isSome)⟩]

def Settles (w : Devices c) (m : Method) (s : Data) (d : Scan.Side) (x : Effect) :=
  ∃ es, finishes m s d es x ∧ Chain w es

-- Each call pays for its own children. Its input and output are the
-- concrete range values in finishes, including the root and free list.
def Released := ∀ (c : Config) (a : Flush.Owner) (w : Devices c),
  Readable w.read a.root → ∀ (s : Facing c),
  let v := s.view a .front
  ∃ (x y : Effect) (mid last : Facing c) (b z : Flush.Owner),
    Settles w .flushEnd v .front x ∧ x.after = mid.view b .front ∧
    Settles w .flushEnd x.after .back y ∧ y.after = last.view z .back ∧
    Readable w.read b.root ∧ Readable w.read z.root ∧ Close v x y ∧
    Run .rangePoisoned [y.after] [] (TreeFlow.boolean last.lost) ∧
    ∀ pred phase, Filter.Finalize ⟨v, pred⟩
      ⟨x.error, y.error, last.lost, x.after, y.after⟩ phase

end TableProgress.Park
