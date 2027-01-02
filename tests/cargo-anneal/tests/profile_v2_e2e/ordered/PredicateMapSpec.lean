-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetainFinishSpec
import FilterClientSpec
import MutHistorySpec

namespace TableProgress.Predicates
open Spec Point TableApi
open Dispatch (Data)
open Filter (Policy Context Finish Trip orient)

def callbacks (es : List Event) :=
  es.filter fun e => match e.service with | .predicate => true | _ => false

def test (w : Policy) (pred : Data) (n : Nat) (x : Entry) : Event :=
  ⟨.predicate, [pred, .fields [asValue w.fixed x.1, asValue w.fixed x.2]],
    TreeFlow.boolean (w.accepts n x)⟩

def visits (w : Policy) (pred : Data) : Nat → List Entry → List Event
  | _, [] => []
  | n, x :: xs => test w pred n x :: visits w pred (n + 1) xs

def rejects (w : Policy) : Nat → List Entry → List Entry
  | _, [] => []
  | n, x :: xs =>
    let rest := rejects w (n + 1) xs
    if w.accepts n x then rest else x :: rest

def skipped (w : Policy) : Nat → List Entry → Prop
  | _, [] => True
  | n, x :: xs => w.accepts n x = false ∧ skipped w (n + 1) xs

-- The callback that selects an entry is the last callback of a successful
-- turn. An action failure can follow a callback without yielding its entry.
def TurnOutcome (w : Policy) (n : Nat) (xs : List Entry) (t : Filter.Turn) :=
  match t.result with
  | .found x => ∃ passed, xs = passed ++ x :: t.remaining ∧
      t.tested = passed.length + 1 ∧ skipped w n passed ∧
      w.accepts (n + passed.length) x = true
  | .exhausted => t.remaining = [] ∧ t.tested = xs.length ∧ skipped w n xs
  | .fault _ => True

def Turn (c : Context) (w : Policy) (d : Scan.Side) (f : Finish)
    (n : Nat) (xs : List Entry) :=
  let t := Trip c w d n xs
  callbacks (t.events f) = visits w c.predicate n (xs.take t.tested) ∧ TurnOutcome w n xs t

inductive Observation where
  | yielded (entry : Entry)
  | exhausted
  | failed

def observe (w : Policy) (f : Finish) : List Scan.Side → Context → Nat →
    List Entry → List Observation
  | [], _, _, _ => []
  | d :: ds, c, n, xs =>
    let t := Trip c w d n (orient d xs)
    match t.result with
    | .found x => .yielded x :: observe w f ds t.finishAt (n + t.tested) (orient d t.remaining)
    | .exhausted => [if f.error.isSome then .failed else .exhausted]
    | .fault _ => [.failed]

def yielded : List Observation → List Entry
  | [] => []
  | .yielded x :: os => x :: yielded os
  | .exhausted :: os | .failed :: os => yielded os

-- The caller chooses how many steps to request. Every yielded binding
-- accounts for one input row even when consecutive turns use opposite ends.
def Partition (w : Policy) (f : Finish) (ds : List Scan.Side)
    (c : Context) (n : Nat) (xs : List Entry) :=
  ∃ other, (yielded (observe w f ds c n xs) ++ other).Perm xs

def removes (xs : List Entry) (q : Bytes) := xs.any (fun e => decide (q = e.1))

def MapChange (before after removed : List Entry) :=
  after.length + removed.length = before.length ∧
  ∀ q, lookup q after = if removes removed q then none else lookup q before

-- Match the cursor's edit log in order, allowing traversal steps between
-- deletions. Closing a pending page edit does not add another deletion.
inductive Deletes : List MutCursor.Reply → List Entry → Prop where
  | done : Deletes [] []
  | skip {r rs xs} : r.edit = .skip → Deletes rs xs → Deletes (r :: rs) xs
  | erase {r rs x xs} : r.edit = .erase x → Deletes rs xs → Deletes (r :: rs) (x :: xs)

-- The physical history describes the same live bindings until a cursor
-- releases its deferred edits. Reopening after release must give the
-- same map and count, even if cleanup changed which pages hold them.
def Materializes (initial removed : List Entry) : Prop :=
  ∀ a i s left right plan j t before after replies,
    left ++ right = initial →
    MutCursor.History a i s left right plan j t before after replies →
    Deletes replies removed →
      MapChange initial (before ++ after) removed ∧
      ∀ (z : MutCursor.Storage a) failed k, MutCursor.Closed z j t before after failed k →
        MapChange initial k.rows removed

def Extract (w : Policy) (f : Finish) (ds : List Scan.Side) (c : Context)
    (cmp : Compare) (lo hi : Endpoint Bytes) (before : List Entry) :=
  let xs := forward cmp (lower lo) (upper hi) before
  let removed := yielded (observe w f ds c 0 xs)
  Filter.Session w f ds c .running 0 xs ∧ Materializes before removed

def Retain (p : Keep.Plan) (lo : Endpoint Bytes) (rows : List Entry) (pos : Option Data) :=
  let r := Keep.process p lo rows pos none
  let selected := forward p.cmp (lower lo) (upper p.hi) rows
  Keep.Scan p lo rows pos none ∧ callbacks r.steps = visits p.policy p.predicate 0 selected ∧
  r.tested = selected.length ∧ Materializes rows (rejects p.policy 0 selected)

structure Law : Prop where
  turn : ∀ c w d f n xs, Turn c w d f n xs
  partition : ∀ w f ds c n xs, Partition w f ds c n xs
  extract : ∀ w f ds c cmp lo hi before, Extract w f ds c cmp lo hi before
  retain : ∀ p lo rows pos,
    (∀ n, p.policy.readFault n = none) → (∀ n, p.policy.actionFault n = none) →
    Retain p lo rows pos

def sample (fixed : Bool) (n : Nat) : Entry :=
  let k := if fixed then little 8 n else [BitVec.ofNat 8 n]
  (k, k)

def samplePolicy (fixed : Bool) (accepts : Nat → Entry → Bool)
    (actionFault : Nat → Option Data) : Policy :=
  ⟨fixed, accepts, fun _ => none, actionFault, fun _ => .word 1, fun _ => .word 2,
    fun _ _ v => v, fun _ _ _ v => v⟩

def sampleDeletes (b d : Entry) : List MutCursor.Reply :=
  [⟨Scan.ok Scan.unit, [], .erase b⟩, ⟨Scan.ok Scan.unit, [], .erase d⟩]

-- A stateful predicate skips the first binding, yields from the front
-- and then from the back, and leaves the intervening binding unread.
-- An action failure after the matching callback yields no binding.
def Examples : Prop := ∀ fixed,
  let a := sample fixed 10
  let b := sample fixed 20
  let c := sample fixed 30
  let d := sample fixed 40
  let rows := [a, b, c, d]
  let ctx : Context := ⟨.word 1, .word 0⟩
  let f : Finish := ⟨none, none, false, ctx.range, ctx.range⟩
  let w := samplePolicy fixed (fun n _ => n != 0) (fun _ => none)
  let observed := observe w f [.front, .back] ctx 0 rows
  observed = [.yielded b, .yielded d] ∧
  observe w f [] ctx 0 rows = [] ∧
  Deletes (sampleDeletes b d) (yielded observed) ∧
  MutCursor.Exact rows [a, c] (sampleDeletes b d) ∧
  let miss := samplePolicy fixed (fun _ _ => false) (fun _ => none)
  observe miss f [.front] ctx 0 rows = [.exhausted] ∧
  let all := samplePolicy fixed (fun _ _ => true) (fun _ => none)
  observe all f [.front, .back, .back, .front, .front] ctx 0 rows =
    [.yielded a, .yielded d, .yielded c, .yielded b, .exhausted] ∧
  rejects w 0 [b, c] = [b] ∧
  let fail := samplePolicy fixed (fun _ _ => true) (fun _ => some (.word 3))
  observe fail f [.front, .back] ctx 0 rows = [.failed] ∧
  callbacks ((Trip ctx fail .front 0 rows).events f) = [test fail ctx.predicate 0 a]

end TableProgress.Predicates
