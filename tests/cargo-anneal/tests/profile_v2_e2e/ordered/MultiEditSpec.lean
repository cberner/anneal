-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiRemoveSpec
import MapEditSpec
import UpdateSpec

namespace Ordered.Multimap
open Spec

-- A decoder belongs to a snapshot, not to a page number. In particular,
-- a subtree header may denote different bytes after an in-place edit.
abbrev Rows := List Entry
abbrev Decode := Bytes → Rows

def members (d : Decode) : Option Bytes → Rows
  | none => []
  | some raw => d raw

def group (d : Decode) (xs : Rows) (k : Bytes) := members d (lookup k xs)

def total (d : Decode) : Rows → Nat
  | [] => 0
  | e :: xs => (d e.2).length + total d xs

def Valid (c v : Config) (d : Decode) (xs : Rows) :=
  ordered c xs ∧ ∀ e, e ∈ xs → d e.2 ≠ [] ∧ ordered v (d e.2)

-- The allocator and serializer must preserve all other reachable
-- collections. Do not require the old header to remain readable.
def Frame (d after : Decode) (xs : Rows) (k : Bytes) :=
  ∀ e, e ∈ xs → e.1 ≠ k → after e.2 = d e.2

-- The dynamic collection constructor is a service. Only its decoding
-- at the written slot is constrained, and only on a nonempty result.
def pack (raw : Bytes) : Rows → Option Bytes
  | [] => none
  | _ :: _ => some raw

def Encodes (after : Decode) (raw : Bytes) (ys : Rows) := ys ≠ [] → after raw = ys

def installed (cmp : Compare) (xs : Rows) (k raw : Bytes) (ys : Rows) :=
  edit cmp k (pack raw ys) xs

-- Physical effects are conditional on the page service supplying valid
-- pre/post images with those rows. Recover both the walk and all future
-- point reads, including the rootless cases, not just the stored count.
def Physical (c : Config) (cmp : Compare) (xs : Rows) (k : Bytes) (val : Option Bytes) :=
  ∀ s h t db level root, Update.Valid c s h t → Update.Valid c db level root →
    Update.rows t = xs → Update.rows root = edit cmp k val xs →
    Update.Change c cmp s h t k val (lookup k xs) db level root

structure Published (c v : Config) (cmp : Compare) (d after : Decode)
    (xs : Rows) (k raw : Bytes) (ys : Rows) : Prop where
  valid : Valid c v after (installed cmp xs k raw ys)
  read : group after (installed cmp xs k raw ys) k = ys
  gone : lookup k (installed cmp xs k raw ys) = none ↔ ys = []
  other : ∀ q, q ≠ k → lookup q (installed cmp xs k raw ys) = lookup q xs ∧
    group after (installed cmp xs k raw ys) q = group d xs q
  balance : total after (installed cmp xs k raw ys) + (group d xs k).length =
    total d xs + ys.length
  store : Physical c cmp xs k (pack raw ys)

-- The leaf builder copies old slots in index order and inserts before
-- the first not-less slot (including the end), or skips the found slot.
-- The cut and the untouched suffix are shared by both representations.
def Cut (v : Config) (cmp : Compare) (xs : Rows) (x : Bytes) (val : Option Bytes) :=
  let ks := xs.map Prod.fst
  ∃ left right, position cmp x ks = some (left.length, (lookup x xs).isSome) ∧
    xs = left ++ changeValue x (lookup x xs) right ∧
    edit cmp x val xs = left ++ changeValue x val right ∧
    (∀ e, e ∈ left → v.lt e.1 x) ∧ (∀ e, e ∈ right → v.lt x e.1)

def write (adding : Bool) : Option Bytes := if adding then some [] else none

def hit (xs : Rows) (x : Bytes) := (lookup x xs).isSome

def answer (adding present : Bool) (n : Nat) :=
  if adding then (present, if present then n else n + 1)
  else (present, if present then n - 1 else n)

-- Interpret one append stream, not the desired edit. The service
-- iterates the old slots once, in order. `some j` means j copies remain
-- before the distinguished index; none means it has already passed.
-- Each constructor consumes one of the checked loop turns or exits.
inductive Appends (adding : Bool) (x : Bytes) : Option Nat → Rows → Rows → Prop where
  | done (exit : adding = true → Code.AddExit false) : Appends adding x none [] []
  | last (add : adding = true) (exit : Code.AddExit true) :
      Appends adding x (some 0) [] [(x, [])]
  | before {i xs ys} (e : Entry)
      (turn : if adding then Code.AddTurn false else Code.KeepTurn true)
      (rest : Appends adding x (some i) xs ys) :
      Appends adding x (some (i+1)) (e :: xs) (e :: ys)
  | copy {xs ys} (e : Entry)
      (turn : if adding then Code.AddTurn false else Code.KeepTurn true)
      (rest : Appends adding x none xs ys) : Appends adding x none (e :: xs) (e :: ys)
  | insert {xs ys} (e : Entry) (add : adding = true) (turn : Code.AddTurn true)
      (rest : Appends adding x none xs ys) :
      Appends adding x (some 0) (e :: xs) ((x, []) :: e :: ys)
  | skip {xs ys} (e : Entry) (del : adding = false) (turn : Code.KeepTurn false)
      (rest : Appends adding x none xs ys) : Appends adding x (some 0) (e :: xs) ys

-- Duplicate insert and missing delete leave the sequence alone. For
-- subtree updates the BtreeMut service performs an ordered map edit.
-- The inline builder is specified independently by its append events.
def Built (cmp : Compare) (xs : Rows) (x : Bytes) (adding : Bool) (ys : Rows) :=
  ∃ i seen, position cmp x (xs.map Prod.fst) = some (i, seen) ∧
    (if adding = seen then ys = xs else Appends adding x (some i) xs ys)

def Serializes (after : Decode) (raw : Bytes) (cmp : Compare) (xs : Rows) (x : Bytes)
    (adding : Bool) := ∀ ys, Built cmp xs x adding ys → Encodes after raw ys

-- Interpret the actual return operand and table stores, independently
-- of the expected whole-path log. Result 158 is is_some on the member
-- insertion; field 1 of result 33 is position's duplicate flag.
namespace Exit
open MultiFlow MultiMir

def effects (body : Body) (ds : List Nat) := (trace body ds).map fun log =>
  log.filter fun e => match e with
    | .store .. | .returned .. => true
    | _ => false

inductive Bit (prior : Bool) : Value → Bool → Prop where
  | yes : Bit prior Code.one true
  | no : Bit prior Code.zero false
  | subtree : Bit prior (.result 158) prior
  | position : Bit prior (Code.field 33 1) prior

inductive Writes (n : Nat) : List Event → Nat → Prop where
  | same : Writes n [] n
  | inc : Writes n [.store Code.count (Code.low (Code.add Code.count Code.one))] (n+1)
  | dec : Writes n [.store Code.count (Code.low (Code.sub Code.count Code.one))] (n-1)

def Result (adding prior : Bool) (n : Nat) (ds : List Nat) (out : Bool × Nat) :=
  ∃ writes value,
    effects (if adding then insertInner else removeInner) ds = some (writes ++ [ok value]) ∧
    Bit prior value out.1 ∧ Writes n writes out.2

-- Storage decisions affect the trace, not the reply. Check both loop
-- exits and both limits for inline inserts, and every nonempty root
-- shape for subtree removal. Turns themselves have no table stores.
def Returns (adding tree present prior : Bool) (size n : Nat) (out : Bool × Nat) :=
  let run := fun ds => Result adding prior n ds out
  if adding then
    if !present then run [0,0,0,1,0,0] ∧ run [0,0,0,0,0,0,0]
    else if tree then run [0,0,1,1,0,0,if prior then 1 else 0]
    else if prior then run [0,0,1,0,1,1]
    else run [0,0,1,0,0,1,1,0,0,0,0] ∧ run [0,0,1,0,0,1,1,0,1,0,0] ∧
      run [0,0,1,0,0,0,0,0,1,0,0] ∧ run [0,0,1,0,0,1,0,0,0,1,0,0]
  else if !present then run [0,1,1]
  else if tree then
    if !prior then run [0,0,1,0,1,0]
    else if size = 1 then run [0,0,1,0,0,0,0,1]
    else run [0,0,1,0,0,1,0,1,1,0,0,1] ∧ run [0,0,1,0,0,1,0,1,0,0,1,1] ∧
      run [0,0,1,0,0,1,0,2,0,1,1]
  else if !prior then run [0,0,0,0,0]
  else if size = 1 then run [0,0,0,1,1,0,1] else run [0,0,0,1,0,0,0,1]

def Taken (present : Bool) (n size after : Nat) :=
  if present then
    let writes := [Event.store Code.count (Code.low (Code.sub Code.count (.result 35))),
      ok (payload 42)]
    effects removeAll [0,1,0,0,0] = some writes ∧
    effects removeAll [0,1,1,1,0,0] = some writes ∧ after = n - size
  else effects removeAll [0,0,0] = some [ok (.result 53)] ∧ after = n ∧ size = 0

end Exit

-- Select the checked controller by the old representation and actual
-- membership test. Storage sizes choose between the two publish paths;
-- both tests for promotion and both non-collapsing node kinds are checked.
def Route (adding tree : Bool) (prior : Option Bytes) (found : Bool) (n : Nat) :=
  if adding then
    Code.Wrapper MultiMir.insert MultiMir.insertInner ∧
    (if prior.isNone then Code.FirstInline ∧ Code.FirstTree
     else if tree then Code.TreeInsert found
     else if found then Code.Duplicate else Code.Build ∧ Code.Promotion)
  else
    Code.Wrapper MultiMir.remove MultiMir.removeInner ∧
    (if prior.isNone then Code.MissingKey
     else if tree then
       if found then
         if n = 1 then Code.LastTree else Code.Collapse ∧ Code.LargeLeaf ∧ Code.Branch
       else Code.MissingTree
     else if found then if n = 1 then Code.LastInline else Code.Rebuild
     else Code.MissingInline)

def PairEdit (c v : Config) (key value : Compare) (d after : Decode)
    (xs : Rows) (k x raw : Bytes) (adding tree : Bool) :=
  let vs := group d xs k
  let ys := edit value x (write adding) vs
  let out := installed key xs k raw ys
  let reply := answer adding (hit vs x) (total d xs)
  Route adding tree (lookup k xs) (hit vs x) vs.length ∧
  Exit.Returns adding tree (lookup k xs).isSome (hit vs x) vs.length (total d xs) reply ∧
  Built value vs x adding ys ∧ (∀ zs, Built value vs x adding zs → zs = ys) ∧
  Cut v value vs x (write adding) ∧ Physical v value vs x (write adding) ∧
  Published c v key d after xs k raw ys ∧
  (reply.1 = true ↔ ∃ unit, (x, unit) ∈ vs) ∧ reply.2 = total after out ∧
  ∀ y, (∃ unit, (y, unit) ∈ group after out k) ↔
    (if y = x then adding = true else ∃ unit, (y, unit) ∈ vs)

def Take (c v : Config) (cmp : Compare) (d after : Decode) (xs : Rows) (k : Bytes) :=
  (if (lookup k xs).isNone then Code.TakeMissing else Code.TakeInline ∧ Code.TakeTree) ∧
  Published c v cmp d after xs k [] [] ∧
  Exit.Taken (lookup k xs).isSome (total d xs) (group d xs k).length
    (total after (edit cmp k none xs)) ∧
  total after (edit cmp k none xs) = total d xs - (group d xs k).length

structure Edits : Prop where
  pair : ∀ c v key value d after xs k x raw adding tree, KeyOrder c key → KeyOrder v value →
    Valid c v d xs → Frame d after xs k →
    (∀ b, lookup x (group d xs k) = some b → b = []) →
    Serializes after raw value (group d xs k) x adding →
    PairEdit c v key value d after xs k x raw adding tree
  take : ∀ c v key d after xs k, KeyOrder c key → Valid c v d xs → Frame d after xs k →
    Take c v key d after xs k

end Ordered.Multimap
