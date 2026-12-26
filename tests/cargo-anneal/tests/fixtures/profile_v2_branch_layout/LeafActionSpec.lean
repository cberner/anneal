-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowSpec
import SingleFlowSpec

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def old (a : Source) := immutable a.p a.page
def rd (a : Source) := view a.c a.page
def n (a : Source) := LeafEdit.count a.page
def kw (a : Source) := Event.call Site.keyWidth [] (width a.c.keyWidth)
def vw (a : Source) := Event.call Site.valueWidth [] (width a.c.valueWidth)
def memory (a : Source) := Event.call Site.memory [old a] (.page a.page)
def number (a : Source) := Event.call Site.number [old a] (num a.p)
def budget (a : Source) := Event.call Site.pageSize [allocator a.c] (.word a.c.pageSize)
def count (a : Source) := Event.call Site.pairCount [rd a] (.word (n a))

def search (a : Source) (i : Nat) (found : Bool) :=
  memory a :: opened a.c a.p a.page ++
    [Event.call Site.position [rd a, .bytes a.k] (.fields [.word i, boolean found])]

def large (a : Source) :=
  n a = 1 ∧ a.c.pageSize ≤ LeafEdit.total a.c a.page

def early (a : Source) :=
  [budget a, Event.call Site.isLarge [rd a, .word a.c.pageSize] (.test (large a))]

def atPage (a : Source) (i : Nat) (found right : Bool) :=
  Dispatch.pack [(1, helper a.c), (2, old a), (3, .word a.sum.toNat),
    (4, .bytes a.k), (5, .bytes a.v), (6, boolean right),
    (13, rd a), (19, .word i), (20, boolean found)]

def On (a : Source) (i : Nat) (found right : Bool) (r : Result) (pc : Nat)
    (es : List Event) :=
  Run body_102 (success r.arg) pc (atPage a i found right) es

def Call (a : Source) (right : Bool) (es : List Event) (r : Result) :=
  Trace body_102 (a.call right) es (success r.arg)

def atEntry (a : Source) (i : Nat) (kv : Entry) :=
  Event.call Site.entry [rd a, .word i] (present (entryPair kv))

def last (a : Source) (kv : Entry) := Event.call Site.lastEntry [rd a] (entryPair kv)
def key (kv : Entry) := Event.call Site.entryKey [entryPair kv] (.bytes kv.1)
def val (kv : Entry) := Event.call Site.value [entryPair kv] (.bytes kv.2)

def separator (l r k : Bytes) :=
  Event.call Site.separator [.bytes l, .bytes r] (.bytes k)

def start (a : Source) (q : Page) (page : Bytes) :=
  let off := keyStart a.c 1 + a.k.length
  [kw a, vw a, newLeaf a.c 1,
    Event.call Site.pushPair [leafBuilder, .bytes a.k, .bytes a.v] unit,
    .call Site.buildLeaf [leafBuilder] (success (writable q)),
    .call Site.builtNumber [writable q] (num q), .call Site.writtenMemory [writable q] (.page page),
    kw a, vw a,
    .call Site.newLeafView [.page page, width a.c.keyWidth, width a.c.valueWidth]
      (view a.c page),
    .call Site.firstValue [view a.c page] (.word off), newGuard q off a.v.length]

def double (a : Source) (q : Page) (k : Bytes) (left : Bool) : Result :=
  let before : Child := (a.p, a.sum)
  let after : Child := (q, stale)
  ⟨if left then after else before, some (k, if left then before else after),
    guard 0, none⟩

def fork (a : Source) (q : Page) (page : Bytes) (kv : Entry) (k : Bytes)
    (i : Nat) (right : Bool) :=
  let split := if i = 0 then [atEntry a 0 kv, key kv, separator a.k kv.1 k]
    else [last a kv, key kv, separator kv.1 a.k k]
  Call a right (search a i false ++ early a ++ start a q page ++ split ++
    [number a]) (double a q k (decide (i = 0)))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Slot where
  i : Nat
  found : Bool
  right : Bool
  own : Bool

namespace Slot

def first (x : Slot) (a : Source) :=
  search a x.i x.found ++ if x.found then [] else early a

def Permission (x : Slot) (a : Source) :=
  if x.found then LeafEdit.sufficientReplace a.c x.i a.v a.page
  else LeafEdit.sufficientInsert a.c a.p x.i a.k a.v a.page

def CanEdit (x : Slot) (a : Source) := x.own = true ∧ x.Permission a

def space (x : Slot) (a : Source) :=
  let args := [old a, Data.word x.i, width a.c.keyWidth, width a.c.valueWidth]
  if x.found then Event.call Site.canReplace (args ++ [.bytes a.v]) (.test (x.Permission a))
  else Event.call Site.canInsert (args ++ [.bytes a.k, .bytes a.v]) (.test (x.Permission a))

def before (x : Slot) (a : Source) :=
  x.first a ++ [number a, .call Site.uncommitted [allocator a.c, num a.p] (boolean x.own)] ++
    if x.own then [kw a, vw a, x.space a] else []

def Early (x : Slot) (a : Source) :=
  a.page.head? = some 1 ∧ (x.found = false → ¬large a)

def Route (x : Slot) (a : Source) (pc : Nat) :=
  ∀ r es, On a x.i x.found x.right r pc es →
    Call a x.right (x.before a ++ es) r

def prev (x : Slot) := if x.found then some (guard 11) else none

def save (x : Slot) (a : Source) (kv : Entry) : List Event :=
  let v := Data.bytes kv.2
  if x.found then
    [atEntry a x.i kv, val kv, .call Site.ownBytes [v] v, .call Site.savedValue [v] (guard 11)]
  else []

def edit (x : Slot) (a : Source) :=
  let m := Data.fields [.page a.page, width a.c.keyWidth, width a.c.valueWidth]
  if x.found then Event.call Site.replace [m, .word x.i, .bytes a.v] unit
  else Event.call Site.insertPair [m, .word x.i, .bytes a.k, .bytes a.v] unit

def fast (x : Slot) (a : Source) (kv : Entry) (out : Bytes) :=
  let off := LeafEdit.valueAt a.c out x.i
  let m := Data.fields [.page a.page, width a.c.keyWidth, width a.c.valueWidth]
  Call a x.right (x.before a ++ ([number a] ++ x.save a kv ++
    [Event.call Site.getMutable [allocator a.c, num a.p] (success (writable a.p)),
     .call Site.memoryMut [writable a.p] (.page a.page), kw a, vw a,
     .call Site.leafMut [.page a.page, width a.c.keyWidth, width a.c.valueWidth] m,
     x.edit a, .call Site.writtenMemory [writable a.p] (.page out), kw a, vw a,
     .call Site.newLeafView [.page out, width a.c.keyWidth, width a.c.valueWidth] (view a.c out),
     .call Site.valueOffset [view a.c out, .word x.i] (present (.word off)),
     newGuard a.p off a.v.length]))
    ⟨(a.p, stale), none, guard 0, x.prev⟩

end Slot

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def lo (a : Source) (i : Nat) := LeafEdit.valueAt a.c a.page i
def hi (a : Source) (i : Nat) := lo a (i + 1)
def range (a : Source) (i : Nat) :=
  Event.call Site.valueRange [rd a, .word i] (present (.fields [.word (lo a i), .word (hi a i)]))

def deferred (a : Source) := Event.call Site.defer [.token 5, num a.p] unit
def borrowed (a : Source) (i : Nat) :=
  Event.call Site.valueGuard [old a, .range (lo a i) (hi a i)] (guard 11)

namespace Slot

def test (x : Slot) (a : Source) (kv : Entry) :=
  x.before a ++ if x.found then [atEntry a x.i kv, val kv] else []

def copy (x : Slot) (a : Source) (kv : Entry) (q : Page) (buf : Bytes) :=
  let i := x.i
  let get := Event.call Site.allocate [allocator a.c, .word a.page.length, tracking]
    (success (writable q))
  Call a x.right (x.test a kv ++
    [number a, range a i, memory a, get,
     .call Site.memoryMut [writable q] (.page buf), memory a,
     .copy buf 0 buf.length a.page, .call Site.memoryMut [writable q] (.page a.page),
     .copy a.page (lo a i) (hi a i) a.v, .call Site.builtNumber [writable q] (num q),
     newGuard q (lo a i) a.v.length, deferred a, borrowed a i])
    ⟨(q, stale), none, guard 0, some (guard 11)⟩

def Slow (x : Slot) (a : Source) (kv : Entry) :=
  ∀ r es, On a x.i x.found x.right r 131 es →
    Call a x.right (x.test a kv ++ es) r

def Falls (x : Slot) (a : Source) (kv : Entry) :=
  x.Early a ∧ ¬x.CanEdit a ∧ (x.found = true → kv.2.length ≠ a.v.length)

end Slot

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def payload (a : Source) := columnBytes a.c a.page
def bytes (a : Source) := payload a + a.k.length + a.v.length
def split (a : Source) :=
  1 < n a + 1 ∧
    (a.c.pageSize < keyStart a.c (n a + 1) + bytes a ∨ 65535 < n a + 1)

def Checked (a : Source) := n a + 1 < 2 ^ 64 ∧ bytes a < 2 ^ 63

def full (a : Source) :=
  [count a, count a, Event.call Site.lengths [rd a, .word 0, .word (n a)] (.word (payload a)),
    kw a, vw a, budget a, .call Site.splitRequired [.word (n a + 1), .word (bytes a),
      width a.c.keyWidth, width a.c.valueWidth, .word a.c.pageSize] (.test (split a))]

namespace Slot

def Append (x : Slot) (a : Source) :=
  x.right = true ∧ x.i = n a ∧ split a

def checked (x : Slot) (a : Source) :=
  if x.right then [count a] ++ if x.i = n a then full a else []
  else []

def checkedAll (x : Slot) (a : Source) (kv : Entry) :=
  x.test a kv ++ x.checked a

def append (x : Slot) (a : Source) (kv : Entry) (q : Page) (page : Bytes)
    (sep : Bytes) :=
  Call a x.right (x.checkedAll a kv ++
    ([last a kv, key kv, separator kv.1 a.k sep] ++ start a q page ++ [number a]))
    (double a q sep false)

def Build (x : Slot) (a : Source) (kv : Entry) :=
  ∀ r es, On a x.i x.found x.right r 172 es →
    Call a x.right (x.checkedAll a kv ++ es) r

end Slot

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Base (a : Source) (d : Directory) (s : Store) (xs : List Entry) : Prop where
  support : Supported a.c
  free : Disjoint d
  present : Present a.c s d
  node : d a.p = some (.leaf xs)
  saved : s a.p = some a.page
  input : Input a.c a.k a.v

def Safe (a : Source) (xs : List Entry) :=
  Checked a ∧ Fields.LeafFields a.c a.page xs ∧ n a = xs.length ∧
    payload a = Spec.payload xs ∧
    (large a ↔ xs.length = 1 ∧ a.c.pageSize ≤ leafSize a.c xs)

def Alloc (a : Source) (d : Directory) (q : Page) (buf : Bytes) :=
  Storage a.c d q buf (leafSize a.c [(a.k, a.v)])

def FreshLeaf (a : Source) (d : Directory) (s : Store) (q : Page) (buf : Bytes) :=
  Verified a.c d s [singleton q buf a.k a.v] ∧
    Located a.c (written a.c buf a.k a.v) a.k a.v

-- For a miss there is no old pair to look up or return. The only
-- uses of an existing pair are the separators at the two extremes.
def miss : Entry := ([], [])

def Fast (a : Source) (d : Directory) (s : Store) (x : Slot) (kv : Entry)
    (op : Op) :=
  Verified a.c d s [⟨a.p, op⟩] ∧
  ∃ out, effect a.c s a.p op = some (some out) ∧
    x.fast a kv out ∧ (entryAt a.c out x.i).2 = a.v

def MissLaw : Prop :=
  ∀ a d s l r own right, Base a d s (l ++ r) → LeafEdit.gap a.c l r a.k →
    let x : Slot := ⟨l.length, false, right, own⟩
    Safe a (l ++ r) ∧ l.length ≤ n a ∧
    (large a → ∃ kv, l ++ r = [kv] ∧
      ∀ q buf sep, Alloc a d q buf →
        FreshLeaf a d s q buf ∧ fork a q (written a.c buf a.k a.v)
          kv sep l.length right) ∧
    (¬large a →
      (x.CanEdit a → Fast a d s x miss (.insert l r a.k a.v)) ∧
      (¬x.CanEdit a →
        (x.Append a → r = [] ∧ ∃ kv, (l ++ r).getLast? = some kv ∧
          ∀ q buf sep, Alloc a d q buf →
            FreshLeaf a d s q buf ∧ x.append a kv q (written a.c buf a.k a.v) sep) ∧
        (¬x.Append a → x.Build a miss)))

def CopyStorage (a : Source) (d : Directory) (q : Page) (buf : Bytes) :=
  Storage a.c d q buf a.page.length ∧ buf.length = a.page.length

def HitLaw : Prop :=
  ∀ a d s l r k v own right, Base a d s (l ++ (k, v) :: r) →
    let x : Slot := ⟨l.length, true, right, own⟩
    Safe a (l ++ (k, v) :: r) ∧ l.length < n a ∧
    entryAt a.c a.page l.length = (k, v) ∧
    (x.CanEdit a → Fast a d s x (k, v) (.replace l r k v a.v)) ∧
    (¬x.CanEdit a →
      (v.length = a.v.length → ∀ q buf, CopyStorage a d q buf →
        x.copy a (k, v) q buf ∧
        Verified a.c d s [⟨q, .patch a.p l r k v a.v⟩]) ∧
      (v.length ≠ a.v.length → x.Build a (k, v)))

def Law : Prop := MissLaw ∧ HitLaw

end TreeFlow.LeafCall
