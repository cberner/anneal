-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertTailSpec

namespace EditExec
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafEdit

-- One transition is a call with the previous page as input. Insertion
-- updates keys before values. Replacement calls only the value updater.
inductive Calls (keys : Bool) (c : Config) (dk dv : Int) :
    Nat → Nat → Bytes → Bytes → Prop
  | done (i page) : Calls keys c dk dv i 0 page page
  | step {i n page mid dst out} :
    (if keys then Update true c.keyWidth c.valueWidth i dk page mid
      else page = mid) →
    Update false c.keyWidth c.valueWidth i dv mid dst →
    Calls keys c dk dv (i + 1) n dst out →
    Calls keys c dk dv i (n + 1) page out

def Replacement (c : Config) (i : Nat) (v page out : Bytes) : Prop :=
  let stop := valueAt c page (i + 1)
  let old := stop - valueAt c page i
  let d := delta old v.length
  ∃ mid, Calls false c 0 d i (count page - i) page mid ∧
    move stop (total c page) (Int.ofNat stop + d).toNat v mid = some out ∧
    ∃ bs, Encoded c.keyWidth c.valueWidth mid bs ∧
      EditTail.Replaced ⟨i, count page, stop, total c page, old, v⟩ bs mid out

def Insertion (c : Config) (i : Nat) (k v page out : Bytes) : Prop :=
  let n := count page
  let a := 4 + offsetBytes i c.keyWidth.isSome
  let b := valueTable c n + offsetBytes i c.valueWidth.isSome
  let d := extra c + k.length
  ∃ first mid, Calls true c (Int.ofNat (extra c)) (Int.ofNat d) 0 i page first ∧
    Calls true c (Int.ofNat d) (Int.ofNat (d + v.length)) i (n - i) first mid ∧
    insertMoves c a b (keyAt c page i) (valueAt c page i) (total c page) k v
      (write mid 2 (little 2 (n + 1))) = some out ∧
    ∃ bs, Encoded c.keyWidth c.valueWidth mid bs ∧
      InsertTail.Inserted
        ⟨i, n, k, v, slot c.keyWidth, slot c.valueWidth,
          keyAt c page i, valueAt c page i, keyAt c page n, total c page⟩
        bs mid out

-- The guards are the page-based space tests. They imply all intermediate
-- bounds, including the width of every signed update.
def ReplaceLaw : Prop :=
  ∀ c s p page l r k old v,
    leaf c s p (l ++ (k, old) :: r) → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    accepts c.valueWidth v → sufficientReplace c l.length v page →
    ∃ bs out, Encoded c.keyWidth c.valueWidth page bs ∧
      Started 0 replaceName (EditInput.replace page bs l.length v) ∧
      LeafEdit.replace c l.length v page = some out ∧
      Replacement c l.length v page out ∧
      Edited c p page out (l ++ (k, old) :: r) (l ++ (k, v) :: r) l.length v

def InsertLaw : Prop :=
  ∀ c s p page l r k v,
    leaf c s p (l ++ r) → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    gap c l r k → accepts c.keyWidth k → accepts c.valueWidth v →
    sufficientInsert c p l.length k v page →
    ∃ bs out, Encoded c.keyWidth c.valueWidth page bs ∧
      Started 1 insertName (EditInput.insert page bs l.length k v) ∧
      LeafEdit.insert c l.length k v page = some out ∧
      Insertion c l.length k v page out ∧
      Edited c p page out (l ++ r) (l ++ (k, v) :: r) l.length v

end EditExec
