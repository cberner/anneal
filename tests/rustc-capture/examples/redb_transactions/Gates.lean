-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Ownership
import TxEditMir
import PathMir
import PackMir

namespace MVCC.Gates
open Flow Slots Cow

-- Observe the actual successor of the last supplied fork. Missing,
-- unused or excessive decisions, including a return before that fork,
-- give no permission.
def follow (b : Body) : Nat → Flow.Step → Option Nat
  | 0, _ => none
  | _ + 1, .next pc _ [] _ => some pc
  | n + 1, .next pc e ds log => follow b n (step b none pc e ds log)
  | _ + 1, _ => none

inductive Site where
  | insert
  | insertParent
  | remove
  | removeMany
  | replaceChild
  | root
  | descend
  | replaceOnly
  | checksumRoot
  | checksum
  | checksumChild
  | subtreeChecksum
  | visitRoot
  | visit
  | visitChild

-- Copy denotes the non-editing path on this input. The operation
-- can allocate a copy, rebuild elsewhere, or consume the page without
-- an output (for example deleting its last pair).
inductive Action where
  | edit
  | copy
  | skip
  | reject

def shared : Site → Action
  | .checksumRoot | .checksumChild | .subtreeChecksum | .visitRoot | .visitChild => .skip
  | .replaceOnly | .checksum | .visit => .reject
  | _ => .copy

-- For insert, eligible is the M1 fit check. For removal it says the
-- deletion plan leaves an ordinary leaf. The deletion gates here run
-- with in-place deletion enabled. The disabled routes always rebuild
-- or retire. Parent edits concern a changed child without a split.
def enabled (site : Site) (eligible : Bool) :=
  match site with
  | .insert | .remove | .removeMany => eligible
  | _ => true

def classify (body : Body) (first : Nat) (ds : List Nat)
    (edit : Nat) (fallback : List Nat) (other : Action) : Option Action :=
  (follow body 10 (.next first .input ds id)).bind fun next =>
    if next = edit then some .edit
    else if fallback.contains next then some other
    else none

-- The outcomes passed to the short-circuit conditions are determined
-- by the allocator and plan. Classify by destination block, never by
-- the truth value supplied to the branch.
def gate (site : Site) (owned eligible : Bool) : Option Action :=
  let test := [bit owned]
  let check := if owned then [1, bit eligible] else [0]
  match site with
  | .insert => classify TxEditMir.insert 49 check 54 [88, 87] .copy
  | .insertParent => classify TxEditMir.insert 324 test 327 [339] .copy
  | .remove => classify TxEditMir.deleteOne 8 (1 :: check) 14 [37, 36] .copy
  | .removeMany => classify TxEditMir.deleteMany 23 (1 :: check) 29 [43, 42] .copy
  | .replaceChild => classify TxEditMir.replaceChild 13 test 15 [27] .copy
  | .root => classify PathMir.rootMut 3 test 5 [12] .copy
  | .descend => classify PathMir.descend 22 test 24 [34] .copy
  | .replaceOnly => classify PathMir.replaceInPlace 0 test 3 [4] .reject
  | .checksumRoot => classify PathMir.checksum 1 test 3 [4] .skip
  | .checksum => classify PathMir.sealTree 0 test 2 [3] .reject
  | .checksumChild => classify PathMir.sealTree 25 test 27 [34] .skip
  | .subtreeChecksum => classify PackMir.sealValues 19 test 21 [34] .skip
  | .visitRoot => classify PathMir.visitor 2 test 4 [5] .skip
  | .visit => classify PathMir.visit 0 test 2 [3] .reject
  | .visitChild => classify PathMir.visit 29 test 31 [37] .skip

def choose (c : Scope) (h : Heap) (p : Nat) (site : Site) (eligible : Bool) :=
  (h.ledger.uncommitted c.hash p).bind fun own => gate site own eligible

inductive DeletePlan where
  | delete
  | merge
  | rebuild

def DeletePlan.fit : DeletePlan → Bool
  | .rebuild => true
  | _ => false

def DeletePlan.steps : DeletePlan → List Nat
  | .delete => [0]
  | .merge => [1]
  | .rebuild => [2, 0]

-- The plan may preclude in-place removal, or the caller can disable it
-- outright. Even then the allocator lookup runs before the plan match.
-- Feed its result to the retirement test after the optional build. The
-- independent request for the key affects only the returned guard.
def retirePath (allow own key : Bool) (plan : DeletePlan) :=
  let ds := if allow then (if own then [1, 1, bit plan.fit] else [1, 0]) else [0]
  let env := put .input 4 (.lit (bit key))
  resume TxEditMir.deleteOne (some 63) (.next 8 env (ds ++ plan.steps ++ [bit own]) id)

def retireGate (allow own key : Bool) (plan : DeletePlan) : Option Ledger.Fate :=
  if allow && own && plan.fit then none else
    match (retirePath allow own key plan).map (List.filter (focus [50, 54, 59, 60])) with
    | some [.call 50 _ [.input 2],
        .call 54 _ [.field (.input 1) 1, .result 50, .result 53], .stopped 63] =>
      some .freed
    | some [.call 59 _ [.input 2],
        .call 60 _ [.field (.input 1) 2, .result 59], .stopped 63] =>
      some .deferred
    | _ => none

def remove (c : Scope) (h : Heap) (p : Nat) (allow key : Bool) (plan : DeletePlan) :=
  (h.ledger.uncommitted c.hash p).bind fun own => retireGate allow own key plan

-- A rebuild allocates one fresh leaf and initializes it. Retaining or
-- merging the old buffer does not itself change the ledger.
inductive Built (c : Scope) (h : Heap) : DeletePlan → Heap → Prop where
  | delete : Built c h .delete h
  | merge : Built c h .merge h
  | rebuild (q raw) (fresh : Pages.Fresh h.store q)
      (shape : Pages.Shape c.size q raw) : Built c h .rebuild (reserve c h q raw)

def Deletion (c : Scope) (h : Heap) :=
  ∀ p allow key plan,
    (Reach c.links h.store c.roots p → remove c h p allow key plan = some .deferred) ∧
    (remove c h p allow key plan = none →
      allow = true ∧ plan.fit = true ∧ Exclusive c h p) ∧
    ∀ j, Live h.store p → Built c h plan j →
      (remove c h p allow key plan = some .freed →
        Exclusive c j p ∧ Cow.Step c j (release j p) ∧ Safe c (release j p) ∧
        Frame c.links c.roots h.store (release j p).store) ∧
      (remove c h p allow key plan = some .deferred →
        j.ledger.retire p = some .deferred ∧ Cow.Step c j j)

def Decisions (c : Scope) (h : Heap) :=
  ∀ p site eligible,
    (choose c h p site eligible = some .edit ↔
      p ∈ h.ledger.members ∧ enabled site eligible = true) ∧
    (choose c h p site eligible = some .edit → Exclusive c h p) ∧
    (Reach c.links h.store c.roots p →
      choose c h p site eligible = some (shared site))

-- Instantiate the M1 leaf gate with the observed ownership and space
-- replies for this particular input. M1 supplies the fit calculation,
-- a valid search result and the row/byte relation.
def Routing (c : Scope) (h : Heap) :=
  ∀ p (a : M1.Source) (x : M1.Slot) fit,
    a.p = Pages.page p → h.store p = some (a.page.map UInt8.ofBitVec) →
    h.ledger.uncommitted c.hash p = some x.own →
    (fit = true ↔ x.Permission a) →
    (choose c h p .insert fit = some .edit ↔ x.CanEdit a) ∧
    (x.CanEdit a → Exclusive c h p) ∧
    (Reach c.links h.store c.roots p → ¬x.CanEdit a)

def Law :=
  (∀ site own fit, gate site own fit =
    some (if own && enabled site fit then Action.edit else shared site)) ∧
  ∀ c h, Safe c h → Decisions c h ∧ Routing c h ∧ Deletion c h

end MVCC.Gates
