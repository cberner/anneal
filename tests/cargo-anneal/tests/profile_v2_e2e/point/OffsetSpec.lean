-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec

namespace Point
open Spec Fields Dispatch

-- Record the nested calls that supply every successful key_start,
-- key_end, value_start and value_end in a leaf. The first value starts
-- at the end of the last key, including for mixed-width columns.
def limitCall (id : Nat) (a : Data) (i stop : Nat) :=
  Event.call id [a, .word i] (present (.word stop))

def keyBase (a : Data) (start : Nat) :=
  Event.call 31 [a] (.word start)

def countCall (a : Data) (n : Nat) :=
  Event.call 29 [a] (.word n)

def LeafOffsets (c : Config) (page : Bytes) (n : Nat) :=
  let a := leafArgs c page n
  let k := boundary page c.keyWidth 4 (keyStart c n)
  let v := boundary page c.valueWidth (valueTable c n) (k n)
  let count := countCall a n
  let base := keyBase a (k 0)
  let last := limitCall 30 a (n - 1) (k n)
  Trace GetMir.body_31 [a] [] (.word (k 0)) ∧
  ∀ i, i < n →
    let args := [a, Data.word i]
    Trace GetMir.body_41 args
      (if i = 0 then [base] else [limitCall 30 a (i - 1) (k i)])
      (present (.word (k i))) ∧
    Trace GetMir.body_30 args
      (if c.keyWidth.isSome then [count, base] else [count])
      (present (.word (k (i + 1)))) ∧
    Trace GetMir.body_27 args
      (if i = 0 then [count, last] else [limitCall 28 a (i - 1) (v i)])
      (present (.word (v i))) ∧
    Trace GetMir.body_28 args
      (if c.valueWidth.isSome then [count, last] else [count])
      (present (.word (v (i + 1))))

-- The branch offset table starts after all checksums and page
-- numbers. The last child has a page number but no separator.
def branchLayout (a : Data) (n : Nat) :=
  [Event.call 45 [] (.word 8), Event.call 50 [a] (.word (n + 1))]

def branchBase (a : Data) (start : Nat) :=
  Event.call 51 [a] (.word start)

def BranchOffsets (c : Config) (r : Snapshot) (n : Nat) :=
  let a := branchArgs c r.page r.image n
  let k := boundary r.image c.keyWidth (branchTable n) (branchKeyStart c n)
  let layout := branchLayout a n
  let base := branchBase a (k 0)
  Trace GetMir.body_51 [a]
    (if c.keyWidth.isSome then layout else layout ++ [.call 42 [a] (.word n)])
    (.word (k 0)) ∧
  ∀ i, i < n →
    let args := [a, Data.word i]
    Trace GetMir.body_48 args
      (if i = 0 then [base] else [limitCall 49 a (i - 1) (k i)])
      (.word (k i)) ∧
    Trace GetMir.body_49 args
      (if c.keyWidth.isSome then [base] else layout ++ [memory r])
      (present (.word (k (i + 1))))

def Widths : Prop :=
  ∀ fixed c, Types fixed c →
    let b := if fixed then GetMir.body_17 else GetMir.body_13
    Trace b [] [] (widthValue c.keyWidth) ∧
    Trace b [] [] (widthValue c.valueWidth)

def Offsets : Prop :=
  Widths ∧
  (∀ c page xs, LeafFields c page xs → LeafOffsets c page xs.length) ∧
  ∀ c r used ps ks, BranchFields c r.image used ps ks →
    BranchOffsets c r ks.length

end Point
