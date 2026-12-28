-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallSpec

namespace Point
open Spec Dispatch Trusted.MirAst

-- All hints and checksums pass through. A cached read keeps the
-- resolver and transaction alive without consulting the transaction.
def resolver := Data.token 0
def transaction := Data.token 1

structure ReadArgs where
  kind : Nat
  checksum : Nat

def ReadArgs.hint (req : ReadArgs) := Data.tagged req.kind []

def header (req : ReadArgs) (p : Page) (size : Nat) :=
  Data.fields [number p, .word req.checksum, .word size]

def receiver (hint slot root : Data) :=
  Data.fields [resolver, transaction, slot, root, hint, unit, unit]

def cached (req : ReadArgs) (r : Snapshot) (n : Nat) :=
  receiver req.hint (present r.handle) (present (header req r.page n))

def fetch (req : ReadArgs) (p : Page) (result : Data) :=
  Event.call 15 [resolver, number p, req.hint] result

-- Construction loads the persistent root exactly once. On a storage
-- error the two owners are dropped and no tree is returned.
def Created (req : ReadArgs) (fixed : Bool) (r : Snapshot) (n : Nat) :=
  let args := [present (header req r.page n), req.hint, transaction, resolver]
  Trace (create fixed) args [fetch req r.page (ok r.handle)] (ok (cached req r n)) ∧
  ∀ e, Trace (create fixed) args
    [fetch req r.page (err e), .call 18 [resolver] unit, .call 53 [transaction] unit]
    (err e)

def Empty (req : ReadArgs) (fixed : Bool) :=
  let tree := receiver req.hint absent absent
  Trace (create fixed) [absent, req.hint, transaction, resolver] [] (ok tree) ∧
  ∀ q, Trace (getBody fixed) [tree, asValue fixed q] [] (ok absent) ∧
    ∀ c cmp s fault out, Execution fixed c cmp s fault tree q out ↔ out = ok absent

inductive Reply where
  | miss
  | hit (g : Guard)
  | failed (page : Page) (error : Data)

def Reply.result : Reply → Data
  | .miss => ok absent
  | .hit g => ok (present g.repr)
  | .failed _ e => err e

-- The cached root needs no resolver call. Neither a miss nor a fault
-- constructs an access guard.
def Correct (fixed : Bool) (fault : Fault) (expected : Option Bytes) :
    Reply → Prop
  | .miss => expected = none
  | .hit g => ∃ v, expected = some v ∧ Delivers fixed g v
  | .failed p e => fault p = some e

-- The input root is borrowed, while each descended page is owned.
def release (owned : Bool) (r : Snapshot) : List Event :=
  if owned then [dropPage r] else []

def keyWidthCall (fixed : Bool) (w : Option Nat) :=
  Event.call (if fixed then 17 else 13) [] (widthValue w)

def leafCalls (fixed : Bool) (c : Config) (q : Bytes) (r : Snapshot)
    (n i : Nat) (hit : Bool) : List Event :=
  let a := leafArgs c r.image n
  [memory r, memory r, keyWidthCall fixed c.keyWidth,
    keyWidthCall fixed c.valueWidth,
    .call 14 [.page r.image, widthValue c.keyWidth, widthValue c.valueWidth] a,
    .call (if fixed then 35 else 23) [a, .bytes q] (index i hit)]

def mapped (fixed : Bool) (r : Snapshot) (a : Data) (i : Nat) (g : Guard) :=
  Event.call (if fixed then 36 else 24) [.fields [a, r.handle], .word i] g.repr

def branchCalls (req : ReadArgs) (fixed : Bool) (c : Config) (q : Bytes) (r : Snapshot)
    (n i : Nat) (next : Page) (out : Data) : List Event :=
  let a := branchArgs c r.page r.image n
  [memory r, keyWidthCall fixed c.keyWidth,
    .call 32 [r.handle, widthValue c.keyWidth] a,
    .call (if fixed then 37 else 33) [a, .bytes q] (child i next),
    fetch req next out]

-- Tie the trace to the field reader contracts and search runs on the
-- very pages it reads. The relation specifies the service responses
-- and call sequence without mentioning the abstract map result.
inductive Descent (req : ReadArgs) (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (q : Bytes) (fault : Fault) : Snapshot → Bool → List Event → Reply → Prop
  | miss {r : Snapshot} {owned xs i}
      (fields : Fields.LeafFields c r.image xs)
      (find : Leaf fixed c cmp r.image xs q i false) :
      Descent req fixed c cmp s q fault r owned
        (leafCalls fixed c q r xs.length i false ++ release owned r) .miss
  | hit {r : Snapshot} {owned xs i lo hi}
      (fields : Fields.LeafFields c r.image xs)
      (find : Leaf fixed c cmp r.image xs q i true)
      (start : lo = valueOffset c r xs.length i)
      (stop : hi = valueOffset c r xs.length (i + 1))
      (make : MakeGuard fixed r (leafArgs c r.image xs.length) i lo hi) :
      Descent req fixed c cmp s q fault r owned
        (leafCalls fixed c q r xs.length i true ++
          mapped fixed r (leafArgs c r.image xs.length) i (guardAt r lo hi) ::
          release owned r) (.hit (guardAt r lo hi))
  | failed {r : Snapshot} {owned used ps ks i hit next e}
      (fields : Fields.BranchFields c r.image used ps ks)
      (choose : Branch fixed c cmp r.page r.image ks q i hit next)
      (error : fault next = some e) :
      Descent req fixed c cmp s q fault r owned
        (branchCalls req fixed c q r ks.length i next (err e) ++ release owned r)
        (.failed next e)
  | child {r next : Snapshot} {owned used ps ks i hit rest reply}
      (fields : Fields.BranchFields c r.image used ps ks)
      (choose : Branch fixed c cmp r.page r.image ks q i hit next.page)
      (success : fault next.page = none)
      (bytes : s next.page = some next.image)
      (walk : Descent req fixed c cmp s q fault next true rest reply) :
      Descent req fixed c cmp s q fault r owned
        (branchCalls req fixed c q r ks.length i next.page (ok next.handle) ++
          release owned r ++ rest) reply

def Read (req : ReadArgs) (fixed : Bool) (c : Config) (cmp : Compare) (s : Store) (r : Snapshot)
    (n : Nat) (q : Bytes) (fault : Fault) (reply : Reply) :=
  let tree := cached req r n
  let args := [tree, r.handle, Data.bytes q]
  Trace (if fixed then GetMir.body_11 else GetMir.body_10)
    [asValue fixed q] [] (.bytes q) ∧
  Trace (getBody fixed) [tree, asValue fixed q]
    [.call (if fixed then 11 else 10) [asValue fixed q] (.bytes q),
     .call (if fixed then 3 else 2) args reply.result] reply.result ∧
  ∃ es, Trace (helper fixed) args es reply.result ∧
    Descent req fixed c cmp s q fault r false es reply

-- Evaluate the comparisons from the page alone. This second interface
-- has no logical rows, choice of insertion slot or map lookup premise.
def sample (image : Bytes) (off : Nat → Nat) (cmp : Compare) (q : Bytes) :
    Nat → Nat → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := Nat.div (lo + hi) 2
      let key := (image.drop (off mid)).take (off (mid + 1) - off mid)
      match cmp q key with
      | .less => sample image off cmp q fuel lo mid
      | .equal => some (mid, true)
      | .greater => sample image off cmp q fuel (mid + 1) hi
    else some (lo, false)

inductive Decision where
  | done (answer : Reply)
  | down (next : Snapshot)
  | invalid

def inspect (c : Config) (cmp : Compare) (s : Store) (q : Bytes)
    (fault : Fault) (r : Snapshot) : Decision :=
  let n := readNat 2 (r.image.drop 2)
  if r.image.head? = some 1 then
    let off := Fields.boundary r.image c.keyWidth 4 (keyStart c n)
    match sample r.image off cmp q (n + 1) 0 n with
    | none => .invalid
    | some (_, false) => .done .miss
    | some (i, true) =>
      let pos := valueOffset c r n
      .done (.hit (guardAt r (pos i) (pos (i + 1))))
  else if r.image.head? = some 2 then
    let off := Fields.boundary r.image c.keyWidth (Fields.branchTable n)
      (Fields.branchKeyStart c n)
    match sample r.image off cmp q (n + 1) 0 n with
    | none => .invalid
    | some (i, _) =>
      let p := readNumber (r.image.drop (Fields.childPos n i))
      match fault p with
      | some e => .done (.failed p e)
      | none =>
        match s p with
        | some image => .down ⟨p, image⟩
        | none => .invalid
  else .invalid

-- Each decision consumes exactly one page. A cycle without a result
-- has no derivation. Lookup proves termination on well-formed trees.
inductive Observed (c : Config) (cmp : Compare) (s : Store)
    (q : Bytes) (fault : Fault) : Snapshot → Reply → Prop where
  | done {r a} (step : inspect c cmp s q fault r = .done a) :
      Observed c cmp s q fault r a
  | down {r child a} (step : inspect c cmp s q fault r = .down child)
      (tail : Observed c cmp s q fault child a) :
      Observed c cmp s q fault r a

def UniqueReply (req : ReadArgs) (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (r : Snapshot) (n : Nat) (q : Bytes) (fault : Fault) (reply : Reply) :=
  ∀ a, (Observed c cmp s q fault r a ↔ a = reply) ∧
    (Read req fixed c cmp s r n q fault a ↔ a = reply)

-- A hit on the cached leaf borrows the reader's owner until that reader
-- drops. A descended leaf loses its temporary owner inside get_helper.
-- In both cases the clone in the mapper survives that release.
def PinHistory (fixed : Bool) (r : Snapshot) (g : Guard) (owned : Bool)
    (es : List Event) :=
  ∃ earlier a i lo hi,
    g = guardAt r lo hi ∧ MakeGuard fixed r a i lo hi ∧
    es = earlier ++ mapped fixed r a i g :: release owned r ∧
    ∀ n : Nat,
      let before : Backing := ⟨n + 1, r.image⟩
      let both : Backing := ⟨n + 2, r.image⟩
      PinStep r (clonePage r) before both ∧
      Held g.source both ∧
      PinStep r (dropPage r) both before ∧
      Held g.source (if owned then before else both) ∧
      Held g.source before

def Survives (req : ReadArgs) (fixed : Bool) (c : Config) (cmp : Compare)
    (s : Store) (root : Snapshot) (n : Nat) (q : Bytes) (fault : Fault) (g : Guard) :=
  let args := [cached req root n, root.handle, Data.bytes q]
  ∃ es owned, Trace (helper fixed) args es (Reply.hit g).result ∧
    Descent req fixed c cmp s q fault root false es (.hit g) ∧
    (owned = false ↔ g.source = root) ∧
    PinHistory fixed g.source g owned es

def Outcome (req : ReadArgs) (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (root : Snapshot) (n : Nat) (q : Bytes) (fault : Fault) (reply : Reply) :=
  UniqueReply req fixed c cmp s root n q fault reply ∧
  (∀ out, Execution fixed c cmp s fault (cached req root n) q out ↔
    out = reply.result) ∧
  ∀ g, reply = .hit g → Survives req fixed c cmp s root n q fault g ∧
    ∀ v, Delivers fixed g v → ∀ others,
      ValueRead fixed g v ⟨others + 1, g.source.image⟩

-- The length is the cardinality from the tree header. Derive the loop
-- bound from it, including on a maximally tall balanced tree.
def Lookup (fixed : Bool) (c : Config) (cmp : Compare) :=
  Routing fixed c cmp ∧ (∀ req, Empty req fixed) ∧
  ∀ s h t, WellFormedTree c s h t → t.rows.length < 2 ^ 64 → ∀ req,
    h < 128 ∧ FindLaw c cmp t ∧
    ∃ image, s t.root = some image ∧
      Created req fixed ⟨t.root, image⟩ t.rows.length ∧
      ∀ q, typed fixed q → ∀ fault, ∃ reply,
        Read req fixed c cmp s ⟨t.root, image⟩ t.rows.length q fault reply ∧
        Correct fixed fault (t.get q) reply ∧
        Outcome req fixed c cmp s ⟨t.root, image⟩ t.rows.length q fault reply

end Point
