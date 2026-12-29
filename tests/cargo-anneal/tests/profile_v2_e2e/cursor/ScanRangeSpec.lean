-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanStateSpec

namespace Scan
open Spec

def rootPage (source : Option View) := source.map View.root

def selectedRows (cmp : Compare) (a b : Endpoint Bytes) :
    Option View → List Entry
  | none => []
  | some t => forward cmp (lower a) (upper b) t.rows

-- Exclude corrupt or over-depth images. A missing table root is a valid
-- empty table. Height counts the saved branches, excluding the leaf.
-- Use redb's MAX_BTREE_DEPTH (btree_base.rs) to bound the path length.
def Snapshot (w : World) (h : Nat) : Option View → Prop
  | none => True
  | some t => h ≤ 128 ∧ WellFormedTree w.cfg w.store h t

-- The closed representation forgets the root. close leaves the encoded
-- bounds alone, whereas empty replaces both with Unbounded.
inductive Remaining (w : World) (h : Nat) (a b : Endpoint Bytes) :
    Option View → List Entry → Data → Prop where
  | closed {source : Option View} (lo hi : Endpoint Bytes) :
      Remaining w h a b source [] (Scan.closed (bound lo) (bound hi))
  | openRange {t front back xs}
      (window : Window w.cfg w.store w.cmp h t a b front back xs) :
      Remaining w h a b (some t) xs (opened t.root a b front back)

inductive Consume : Side → List Entry → Entry → List Entry → Prop where
  | front (e xs) : Consume .front (e :: xs) e xs
  | back (e xs) : Consume .back (xs ++ [e]) e xs

-- Both public iterators must call next_from with the requested side.
def Driver (w : World) (d : Side) (input : Data) (before after : History)
    (answer output : Data) :=
  Trace w (iterator d) [.mutable input] before after answer [output] ∧
    Trace w .nextFrom [.mutable input, side d] before after answer [output]

def Inner (w : World) (d : Side) (input : Data) (past : List Page)
    (after : History) (answer raw : Data) :=
  Trace w .inner [.mutable input, side d] (.live past) after answer [raw]

-- On a read failure inner can return a damaged cursor. next_from marks
-- the entire range, including the side which did not request that read.
structure Slots where
  root : Data
  lo : Data
  hi : Data
  front : Data
  back : Data

def Slots.value (s : Slots) (failed : Bool) :=
  range s.root s.lo s.hi s.front s.back failed

inductive Progress (w : World) (h : Nat) (source : Option View)
    (a b : Endpoint Bytes) (d : Side) (past : List Page)
    (input : Data) (xs : List Entry) : Prop where
  | done {done : List Page} {lo hi : Endpoint Bytes} (empty : xs = [])
      (inner : Inner w d input past (.live done) absent (closed (bound lo) (bound hi)))
      (outer : Driver w d input (.live past) (.live done) absent
        (closed (bound lo) (bound hi))) :
      Progress w h source a b d past input xs
  | item {done e rest output g} (pop : Consume d xs e rest)
      (backed : Backed w g e)
      (remaining : Remaining w h a b source rest output)
      (inner : Inner w d input past (.live done) (returnedItem g) output)
      (outer : Driver w d input (.live past) (.live done) (returnedItem g) output) :
      Progress w h source a b d past input xs
  | failed {done p} {s : Slots} (refused : w.allow done p = false)
      (inner : Inner w d input past (.failed done p) (returnedError p) (s.value false))
      (outer : Driver w d input (.live past) (.failed done p)
        (returnedError p) (s.value true)) :
      Progress w h source a b d past input xs

-- The next request starts from the actual preceding return state and
-- resolver history, even after None. Each error has a failed read, or is
-- the latched reply on a later call, with no further reads permitted.
inductive Executes (w : World) : Data → History → List Side → List Reply → Prop where
  | stop {v log} : Executes w v log [] []
  | done {v d past done u ds rs}
      (call : Driver w d v (.live past) (.live done) absent u)
      (rest : Executes w u (.live done) ds rs) :
      Executes w v (.live past) (d :: ds) (.done :: rs)
  | item {v d past done e u ds rs g}
      (backed : Backed w g e)
      (call : Driver w d v (.live past) (.live done) (returnedItem g) u)
      (rest : Executes w u (.live done) ds rs) :
      Executes w v (.live past) (d :: ds) (.item e :: rs)
  | failed {v d past done p ds rs} {s : Slots}
      (refused : w.allow done p = false)
      (call : Driver w d v (.live past) (.failed done p) (returnedError p) (s.value true))
      (rest : Executes w (s.value true) (.failed done p) ds rs) :
      Executes w v (.live past) (d :: ds) (.error p :: rs)
  | previousIo {d done p ds rs} {s : Slots}
      (call : Driver w d (s.value true) (.failed done p) (.failed done p)
        latched (s.value true))
      (rest : Executes w (s.value true) (.failed done p) ds rs) :
      Executes w (s.value true) (.failed done p) (d :: ds) (.previousIo :: rs)

def Starts (w : World) (source : Option View) (a b : Endpoint Bytes) (v : Data) :=
  Trace w .rangeBounds [table (rootPage source), bound a, bound b]
    (.live []) (.live []) (ok v) []

-- Total reference output for a resolver that never fails. This includes
-- calls past exhaustion in either direction.
def normal (xs : List Entry) : List Side → List Reply
  | [] => []
  | .front :: ds =>
    match xs with
    | [] => .done :: normal [] ds
    | e :: tail => .item e :: normal tail ds
  | .back :: ds =>
    match xs.reverse with
    | [] => .done :: normal [] ds
    | e :: tail => .item e :: normal tail.reverse ds

def Reliable (w : World) := ∀ past p, w.allow past p = true

-- The observation reads both ranges out of the returned page, without
-- knowing which slot the traversal was supposed to select.
def observeReply (w : World) : Data → Option Reply
  | .tag 0 [] => some .done
  | .tag 1 [.tag 1 [.failure p]] => some (.error p)
  | .tag 1 [.tag 1 [.tag 4 []]] => some .previousIo
  | .tag 1 [.tag 0 [.fields [.page p, .fields [.bits i, .bits j],
      .fields [.bits u, .bits v], .fields [], .fields []]]] => do
    let page ← w.store p
    if i ≤ j ∧ j ≤ page.length ∧ u ≤ v ∧ v ≤ page.length then
      some (.item ((page.drop i).take (j - i), (page.drop u).take (v - u)))
    else none
  | _ => none

-- An independent observation of the raw public calls. There is no
-- restriction here on the states, histories or values they may return.
inductive Calls (w : World) : Data → History → List Side → List Data → Prop where
  | stop {v log} : Calls w v log [] []
  | more {v before d after value u ds rest}
      (call : Trace w (iterator d) [.mutable v] before after value [u])
      (next : Calls w u after ds rest) :
      Calls w v before (d :: ds) (value :: rest)

def Deterministic (w : World) : Prop :=
  ∀ {m args before after out changes after' out' changes'},
    Trace w m args before after out changes →
    Trace w m args before after' out' changes' →
    out = out' ∧ changes = changes' ∧ after = after'

def Iteration (w : World) (source : Option View) (a b : Endpoint Bytes) : Prop :=
  ∀ ds, ∃ v rs, Starts w source a b v ∧ Executes w v (.live []) ds rs ∧
    Answers (selectedRows w.cmp a b source) ds rs ∧
    (Reliable w → rs = normal (selectedRows w.cmp a b source) ds) ∧
    ∃ raw, raw.map (observeReply w) = rs.map some ∧
      ∀ u results, Starts w source a b u →
        (Calls w u (.live []) ds results ↔ results = raw)

def LegalGap (c : Config) : Gap Bytes → Prop
  | .start | .past => True
  | .before k | .afterKey k => Legal c (.included k)

def priorLeaf : Option Tip → Data
  | none => absent
  | some tip => present (leafValue tip)

-- The initial path is discarded, even when a previous call failed.
-- The cut is defined independently of this path and of the MIR.
def SeekLaw (w : World) : Prop :=
  ∀ h t, h ≤ 128 → WellFormedTree w.cfg w.store h t →
  ∀ g, LegalGap w.cfg g →
  ∀ pre old failed past,
    let args := [Data.mutable (cursorValue t.root pre (priorLeaf old) failed), gap g]
    ∃ x l r, t.rows = l ++ r ∧ Cut w.cmp g l r ∧
      AtGap w.cfg w.store h t x l r ∧ Down w g t.root x ∧
      ((∃ done, Trace w .seek args (.live past) (.live done) (ok unit) [cursor t.root x]) ∨
       ∃ done q path, w.allow done q = false ∧
         Trace w .seek args (.live past) (.failed done q) (err (.failure q))
           [cursorValue t.root path (priorLeaf old) true])

-- Detecting an absent key can itself need a read. Even if there are
-- no matching rows, an open range must propagate a denied root fetch.
def FirstFailure (w : World) : Prop :=
  ∀ p a b, Legal w.cfg a → Legal w.cfg b → inverted w.cmp a b = false →
  ∀ d past, w.allow past p = false →
    let v := opened p a b .pending .pending
    let s : Slots := ⟨present (.number p), bound a, bound b, pending, pending⟩
    Trace w .rangeBounds [table (some p), bound a, bound b]
        (.live past) (.live past) (ok v) [] ∧
      Inner w d v past (.failed past p) (returnedError p) v ∧
      Driver w d v (.live past) (.failed past p) (returnedError p) (s.value true)

structure Laws (w : World) : Prop where
  deterministic : Deterministic w
  seek : SeekLaw w
  ordered : ∀ h t, WellFormedTree w.cfg w.store h t → ScanLaw w.cfg w.cmp t
  create : ∀ h source, Snapshot w h source →
    ∀ a b, Legal w.cfg a → Legal w.cfg b →
    ∃ v, Starts w source a b v ∧
      Remaining w h a b source (selectedRows w.cmp a b source) v
  step : ∀ h source, Snapshot w h source →
    ∀ a b xs v, Remaining w h a b source xs v →
    ∀ d past, Progress w h source a b d past v xs
  iterate : ∀ h source, Snapshot w h source →
    ∀ a b, Legal w.cfg a → Legal w.cfg b → Iteration w source a b
  exhausted : ∀ a b d past, let v := closed (bound a) (bound b)
    Driver w d v (.live past) (.live past) absent v
  firstFailure : FirstFailure w
  latched : ∀ s : Slots, ∀ log d,
    Driver w d (s.value true) log log Scan.latched (s.value true)

end Scan
