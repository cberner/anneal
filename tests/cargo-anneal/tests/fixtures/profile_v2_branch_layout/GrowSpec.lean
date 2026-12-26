-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RootWriteSpec

namespace TreeFlow.Grow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

structure Source where
  c : Config
  p : Page
  page : Bytes
  sum : BitVec 128
  n : Nat
  k : Bytes
  v : Bytes

def Source.call (a : Source) (right : Bool) :=
  [helper a.c, immutable a.p a.page, .word a.sum.toNat, .bytes a.k,
    .bytes a.v, boolean right]

structure Result where
  left : Child
  sibling : Option (Bytes × Child)
  inserted : Data
  old : Option Data

def newGuard (p : Page) (off len : Nat) :=
  Event.call Site.writableGuard [writable p, .word off, .word len] (guard 0)

namespace Result

def extra (r : Result) :=
  match r.sibling with
  | none => absent
  | some (k, q, s) => present (.fields [.bytes k, num q, .word s.toNat])

def saved (r : Result) :=
  match r.old with
  | none => absent
  | some g => present g

def arg (r : Result) :=
  Data.fields [num r.left.1, .word r.left.2.toNat, r.extra, r.inserted, r.saved]

def length (r : Result) (n : Nat) :=
  if r.old.isSome then n else n + 1

end Result

def initial (c : Config) (k v old : Data) :=
  pack [(1, helper c), (2, k), (3, v), (1000, old)]

def PathTo (root old inserted : Data) :=
  Path body_8 (fun _ => False)
    (stores body_8 54 59 (success (.fields [old, inserted])) root)

def Write (c : Config) (k v : Bytes) (before root old inserted : Data)
    (events : List Event) :=
  PathTo root old inserted 0 (initial c (.bytes k) (.bytes v) before) events

def first (c : Config) (q : Page) (k v page : Bytes) :=
  let off := keyStart c 1 + k.length
  let kw := Event.call Site.keyWidth [] (width c.keyWidth)
  let vw := Event.call Site.valueWidth [] (width c.valueWidth)
  Write c k v absent (present (header q 999 1)) absent (guard 0)
    [kw, vw, newLeaf c 1, .call Site.pushPair [leafBuilder, .bytes k, .bytes v] unit,
     .call Site.buildLeaf [leafBuilder] (success (writable q)),
     .call Site.writtenMemory [writable q] (.page page), kw, vw,
     .call Site.newLeafView [.page page, width c.keyWidth, width c.valueWidth] (view c page),
     .call Site.firstValue [view c page] (.word off),
     .call Site.builtNumber [writable q] (num q), newGuard q off v.length, setRoot q 999 1]

def readRoot (a : Source) :=
  Event.call Site.getPage [allocator a.c, num a.p, absent] (success (immutable a.p a.page))

def start (a : Source) (r : Result) :=
  [readRoot a, Event.call Site.descendInsert (a.call true) (success r.arg)]

def next (a : Source) (r : Result) (q : Page) :=
  let length := r.length a.n
  let write := Write a.c a.k a.v (present (header a.p a.sum.toNat a.n))
  match r.sibling with
  | none =>
    let p := r.left.1
    let s := r.left.2.toNat
    write (present (header p s length)) r.saved r.inserted
      (start a r ++ [setRoot p s length])
  | some (k, x) =>
    write (present (header q 999 length)) r.saved r.inserted
      (start a r ++ [Event.call Site.keyWidth [] (width a.c.keyWidth), Branch.create a.c 2,
        pushChild r.left, pushKey Site.pushBorrowed k, pushChild x] ++ Branch.build q ++
        [setRoot q 999 length])

def Input (c : Config) (k v : Bytes) :=
  LeafEdit.accepts c.keyWidth k ∧ LeafEdit.accepts c.valueWidth v ∧
  k.length ≤ fieldLimit ∧ k.length + v.length ≤ pairLimit

-- Rows that already reside in a leaf can contain an older, longer
-- encoding of the key. Keep the original limit on incoming arguments.
def StoredRow (c : Config) (k v : Bytes) :=
  LeafEdit.accepts c.keyWidth k ∧ LeafEdit.accepts c.valueWidth v ∧
  k.length ≤ fieldLimit ∧ k.length + v.length ≤ storedLimit

def Key (c : Config) (k : Bytes) :=
  LeafEdit.accepts c.keyWidth k ∧ k.length ≤ fieldLimit

def singleton (q : Page) (old k v : Bytes) : Request :=
  ⟨q, .buildLeaf old [(k, v)]⟩

noncomputable def written (c : Config) (old k v : Bytes) :=
  ((layout c [(k, v)]).build old [(k, v)]).page

def Located (c : Config) (page k v : Bytes) :=
  Fields.LeafFields c page [(k, v)] ∧
    Fields.valueStart c page 1 = keyStart c 1 + k.length ∧
    keyStart c 1 + k.length + v.length ≤ page.length

def FirstLaw : Prop :=
  ∀ c d s q old k v, Supported c → Disjoint d → Present c s d → Input c k v →
    Storage c d q old (leafSize c [(k, v)]) →
    let page := written c old k v
    Verified c d s [singleton q old k v] ∧ Located c page k v ∧
    first c q k v page

def fork (x : Child) (k : Bytes) (y : Child) : Parts := ⟨[x, y], [k]⟩

def ForkLaw : Prop :=
  ∀ c d s x k y q old, Supported c → Disjoint d → Present c s d →
    x.1.valid → Key c k → y.1.valid →
    let b := fork x k y
    Storage c d q old (b.size c) →
    Parts.Fits c b ∧ Verified c d s [⟨q, b.build old⟩]

def Law : Prop :=
  FirstLaw ∧ ForkLaw ∧ ∀ a r q,
    (r.old = none → a.n + 1 < 2 ^ 64) → next a r q

end TreeFlow.Grow
