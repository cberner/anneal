-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiModelSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- Both levels use the same ordered edit as the structural tree law.
-- Only the member key is stored in a member tree. Its value is ().
def entries (xs : List Bytes) : List Entry := xs.map fun x => (x, [])

def Replaced (c : Config) (cmp : Compare) (k old new : Bytes) :=
  ∀ l r : List Entry, (∀ e, e ∈ l → c.lt e.1 k) → (∀ e, e ∈ r → c.lt k e.1) →
    edit cmp k (some new) (l ++ (k, old) :: r) = l ++ (k, new) :: r

-- A structural store supplies the page read after deletion, including
-- arbitrary unused space. Encoding the *result of edit* here leaves the
-- resulting keys, their order, and the bytes to copy to the proof.
def Stored (d : Config) (pad : BitVec 8) (rows : List Entry) (tail : Bytes) (len : Nat) :=
  let used := Spec.image d pad rows
  (∃ extra, (1 : BitVec 8) :: tail = used ++ extra) ∧ len = used.length

-- Promotion starts with the payload of an actual encoded inline leaf.
-- The decoder contract concerns only that input. The returned member
-- image must realize the single tree edit on exactly the copied bytes.
-- For collapse the old image contains the pair, and the new leaf is
-- supplied by a deletion on that image. Padding bytes may differ.
def Transitions :=
  ∀ c ck d cv f (a b : Key f) (p : Place c d (bytes f a)) l r,
    KeyOrder c ck → KeyOrder d cv → d.keyWidth = fieldWidth f → d.valueWidth = some 0 →
    Split d l r (bytes f b) →
    let xs := l ++ r
    let ys := l ++ bytes f b :: r
    let n := pairs (p.rows xs)
    xs ≠ [] → n + 1 < 2 ^ 64 → xs.length < 65536 →
    ∀ (before after : BitVec 8) (decode : Bytes → List Entry) (rootBytes : Bytes),
    let old := Spec.image d before (entries xs)
    let original := (1 : BitVec 8) :: old
    let copied := payloadBytes original
    let added := edit cv (bytes f b) (some []) (decode copied)
    decode old = entries xs →
    copied = old ∧ added = entries ys ∧
    Replaced c ck (bytes f a) original rootBytes ∧
    (∀ req cap, payload (entries xs) + (bytes f b).length < 2 ^ 64 →
      promotion n a b original l.length xs.length (payload (entries xs)) req cap) ∧
    ∀ (i : Image f (some 0)), i.rows .unbounded .unbounded = added →
    let current := i.rows .unbounded .unbounded
    let erased := edit cv (bytes f b) none current
    current = entries ys ∧ erased = entries xs ∧
    (∀ ds, Walk i .unbounded .unbounded (members pool) ds) ∧
    ∀ tail len sum cap, Stored d after erased tail len → len < cap / 2 →
    let pageBytes := (1 : BitVec 8) :: tail
    let saved := usedBytes pageBytes len
    saved = Spec.image d after (entries xs) ∧
    Replaced c ck (bytes f a) rootBytes (1 :: saved) ∧
    Remove (n+1) n 1 (value f a) (value f b)
      (shrink (value f a) (value f b) rootBytes pageBytes sum xs.length ++
        leafSize f pageBytes len cap ++ collapse (value f a) pageBytes len)

end TableProgress.Multi.Map
