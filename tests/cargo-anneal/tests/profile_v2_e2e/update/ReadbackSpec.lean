-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec
import UpdateSpec

namespace Update.Readback
open Spec Dispatch TreeFlow PlanDelete Trusted.MirAst

-- Both methods on BtreeMut first materialize a temporary Btree.
-- The clone below is another owner of the same transaction, and
-- resolver reads the current allocator. A fresh load may fail.
def readId (fixed : Bool) := if fixed then 25 else 20
def rootId (fixed : Bool) := if fixed then 43 else 38
def newId (fixed : Bool) := if fixed then 3 else 2
def dropId (fixed : Bool) := if fixed then 28 else 24
def getId (fixed : Bool) := if fixed then 26 else 22
def readBody (fixed : Bool) := if fixed then WriteMir.body_25 else WriteMir.body_20
def newBody (fixed : Bool) := if fixed then WriteMir.body_3 else WriteMir.body_2
def dropBody (fixed : Bool) := if fixed then WriteMir.body_28 else WriteMir.body_24
def getBody (fixed : Bool) := if fixed then WriteMir.body_5 else WriteMir.body_4
def sizeBody (fixed : Bool) := if fixed then WriteMir.body_9 else WriteMir.body_8

def args (slot : Data) := [slot, absent, Point.transaction, Point.resolver]

def Open (fixed : Bool) (c : Config) (slot : Data) (es : List Event) (out : Data) :=
  let table := account c slot
  Trace (if fixed then WriteMir.body_43 else WriteMir.body_38) [table] [] slot ∧
  Trace (newBody fixed) (args slot) es out ∧
  Trace (readBody fixed) [table]
    [.call (rootId fixed) [table] slot,
     .call 225 [.token 4] Point.transaction,
     .call 21 [allocator c] Point.resolver,
     .call (newId fixed) (args slot) out] out

-- The destructor takes &mut self. Its return must have cleared the
-- cached slot. Use the resulting receiver to execute field drop glue,
-- so a second release of the same page cannot match the trace.
def Dropped (fixed : Bool) (slot cached : Data) (es : List Event) :=
  let b := dropBody fixed
  Dispatch.Path b (fun _ => False) (fun pc s =>
    ∃ t, step b pc s = some (t, .done unit) ∧
      t 1 = some (readTable absent slot)) 0 (init [readTable cached slot]) es

def cleanup := [Event.call 13 [Point.resolver] unit, .call 226 [Point.transaction] unit]

def Closed (fixed : Bool) (slot cached : Data) (b : Body) (temp loan : Nat)
    (out : Data) (pc : Nat) (s : Regs) :=
  ∃ t, step b pc s = some (t,
      .invoke (dropId fixed) [readTable cached slot] (loan + 1) 15) ∧
    t loan = some (.alias temp) ∧ t temp = some (readTable cached slot) ∧
    Run b out 15 (put (put t (loan + 1) (some unit)) temp
      (some (readTable absent slot))) cleanup

def Size (fixed : Bool) (c : Config) (slot cached : Data) (n : Nat) :=
  let table := account c slot
  let tree := readTable cached slot
  let out := success (.word n)
  let b := sizeBody fixed
  Count fixed slot n ∧
    Dispatch.Path b (fun _ => False) (Closed fixed slot cached b 3 26 out)
      0 (init [table]) [.call (readId fixed) [table] (success tree),
        .call (if fixed then 1 else 0) [tree] out]

def Get (fixed : Bool) (c : Config) (slot cached : Data) (k : Bytes)
    (out : Data) :=
  let table := account c slot
  let tree := readTable cached slot
  let key := Point.asValue fixed k
  let b := getBody fixed
  Dispatch.Path b (fun _ => False) (Closed fixed slot cached b 4 28 out)
    0 (init [table, key]) [.call (readId fixed) [table] (success tree),
      .call (getId fixed) [tree, key] out]

def resolve (p : Page) (result : Data) :=
  Event.call 12 [Point.resolver, num p, absent] result

def Failure (fixed : Bool) (c : Config) (slot : Data) (p : Page) :=
  let table := account c slot
  ∀ e, let out := Point.err e
    let calls := [Event.call (readId fixed) [table] out]
    Open fixed c slot (resolve p out :: cleanup) out ∧
    Trace (sizeBody fixed) [table] calls out ∧
    ∀ k, Trace (getBody fixed) [table, Point.asValue fixed k] calls out

-- The empty root never reaches the page service. A nonempty root
-- uses the exact header length and checksum, even after a root change.
-- The successful get continues through the point proof. Its result
-- survives the temporary table's destructor.
def Empty (fixed : Bool) (c : Config) :=
  Point.Empty ⟨0, 0⟩ fixed ∧
  Open fixed c absent [] (success (readTable absent absent)) ∧
  Dropped fixed absent absent [] ∧ Size fixed c absent absent 0 ∧
  ∀ k, Point.typed fixed k → Get fixed c absent absent k (success absent)

-- The temporary reader releases the cached page in slot 14 of
-- WriteMir. On a root hit that is the release after the clone. On a
-- deeper hit the helper has already released the distinct leaf.
def AfterClose (fixed : Bool) (slot : Data) (root : Point.Snapshot)
    (g : Point.Guard) :=
  Dropped fixed slot (present root.handle) [.call 14 [root.handle] unit] ∧
  ∀ (n : Nat),
    let before : Point.Backing := ⟨n + 1, g.source.image⟩
    let both : Point.Backing := ⟨n + 2, g.source.image⟩
    ((g.source = root ∧
        Point.PinStep root (.call (port 14 readPorts) [root.handle] unit) both before) ∨
      (g.source ≠ root ∧ Point.PinStep g.source (Point.dropPage g.source) both before)) ∧
    Point.Held g.source before ∧
    ∀ v, Point.Delivers fixed g v → Point.ValueRead fixed g v before

def Live (fixed : Bool) (c : Config) (cmp : Compare) (s : Store) (t : View) :=
  ∀ sum : BitVec 128,
    let n := t.rows.length
    let slot := present (header t.root sum.toNat n)
    let req : Point.ReadArgs := ⟨0, sum.toNat⟩
    Failure fixed c slot t.root ∧
    ∃ image, s t.root = some image ∧
      let r : Point.Snapshot := ⟨t.root, image⟩
      let cached := present r.handle
      Point.Created req fixed r n ∧
      Open fixed c slot [resolve t.root (success r.handle)]
        (success (readTable cached slot)) ∧
      Dropped fixed slot cached [.call 14 [r.handle] unit] ∧
      Size fixed c slot cached n ∧
      ∀ k, Point.typed fixed k → ∀ fault, ∃ reply,
        Point.Read req fixed c cmp s r n k fault reply ∧
        Get fixed c slot cached k reply.result ∧
        Point.Correct fixed fault (lookup k t.rows) reply ∧
        Point.Outcome req fixed c cmp s r n k fault reply ∧
        ∀ g, reply = .hit g → AfterClose fixed slot r g

def Reads (fixed : Bool) (c : Config) (cmp : Compare) (s : Store) :
    Option View → Prop
  | none => Empty fixed c
  | some t => Live fixed c cmp s t

def Law (fixed : Bool) (c : Config) (cmp : Compare) :=
  ∀ s h t, Valid c s h t → (rows t).length < 2 ^ 64 → Reads fixed c cmp s t

end Update.Readback
