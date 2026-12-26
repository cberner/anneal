-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkInputSpec
import CompactSpec
import EditExecSpec
import ReaderSpec

namespace EraseTrace
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafErase

-- The same accessor must produce every selected key range and value
-- range. The input indices address the original leaf throughout.
def Ranges (c : Config) (page : Bytes) (xs : List Entry) (ds : List Removal) :=
  ∃ bs, Reader.Leaf c page xs bs ∧ ∀ r, r ∈ ds →
    Reader.Row (Reader.query page bs (some r.index))
      r.key.start r.key.stop r.value.start r.value.stop

-- Each patch reads its original absolute end. Every intermediate page
-- retains the count used to compute the value table address.
def Offsets (c : Config) (n : Nat) (page : Bytes) (ds : List Removal) :=
  ∀ pre s post, updates c n ds = pre ++ s :: post →
    let buf := patch page pre
    let d := -Int.ofNat s.amount
    buf.length = page.length ∧ LeafEdit.count buf = n ∧
      readNat 4 (buf.drop s.pos) = readNat 4 (page.drop s.pos) ∧
      EditExec.Signed d ∧
      ∃ key i, i < n ∧ (if key then c.keyWidth else c.valueWidth) = none ∧
        s.pos = EditExec.pos key c.keyWidth buf i ∧
        EditExec.Update key c.keyWidth c.valueWidth i d buf (shiftEnd buf s)

-- The single-index loop also calls the fixed-column helpers. These
-- return immediately, even when the other column has a table.
def Fixed (c : Config) (n : Nat) (page : Bytes) (ds : List Removal) :=
  let amount := ptrBytes c ds.length + total Removal.key ds +
    total Removal.value ds
  amount < 2 ^ 63 ∧
    ∀ pre post, updates c n ds = pre ++ post →
      let buf := patch page pre
      ∀ key i x, i < n → x ≤ amount →
        (if key then c.keyWidth else c.valueWidth) ≠ none →
        EditExec.Update key c.keyWidth c.valueWidth i (-Int.ofNat x) buf buf

-- The bulk loop threads the bytes and both cursor cells through all
-- variable-width table holes, key holes, value holes and the final run.
def Runs (limit : Nat) (page : Bytes) (src dst : Nat) :
    List Span → Bytes × Nat → Prop
  | [], out =>
    let a : Compact.Input := ⟨page, src, dst, limit, limit⟩
    Compact.Returns .tail a ∧ out = (Compact.moved a, dst + (limit - src))
  | h :: hs, out =>
    let a : Compact.Input := ⟨page, src, dst, h.start, h.stop⟩
    Compact.Returns .hole a ∧
      Runs limit (Compact.moved a) h.stop (dst + (h.start - src)) hs out

-- The model permits an empty selection and erasing all rows. The Rust
-- in-place path uses a proper, nonempty selection. A caller removing
-- the last row retires the leaf and needs no reader for the empty result.
def Result (one : Bool) (c : Config) (p : Page) (xs : List Entry)
    (ids : List Nat) (page : Bytes) :=
  let n := xs.length
  let limit := leafSize c xs
  let ds := plan c xs ids
  let ys := survivors ids 0 xs
  let out := removeRanges one c n limit ds page
  EraseLaw one c p xs ids page ∧ Ranges c page xs ds ∧
    Offsets c n page ds ∧ Fixed c n page ds ∧
    (one = false → BulkInput.Admitted c page ids ∧
      EraseCalc.Checks c n ds ∧
      Runs limit (prepared one c n ds page) 4 4
        (holes one c n ds) (compact one c n limit ds page) ∧
      (0 < ids.length → ids.length < n →
        let moved := (compact one c n limit ds page).1
        ∃ bs, EditExec.Encoded c.keyWidth c.valueWidth moved bs ∧
          BulkTail.Written ⟨n, ids.length⟩ bs moved out)) ∧
    Layout c ys out ∧ (ys = [] ↔ ids.length = n) ∧
    (ids.length < n → ∃ bs, Reader.Leaf c out ys bs)

def SinglePlan (c : Config) (xs : List Entry) (i : Nat) (page : Bytes) :=
  let n := xs.length
  let d : Removal := ⟨i, field (keyStart c n) (xs.map Prod.fst) i,
    field (valueStart c xs) (xs.map Prod.snd) i⟩
  TwoLoops c n d ∧ FourMoves c n (leafSize c xs) page d ∧ Destinations c n d ∧
    (1 < n →
      let mid := patch page (updates c n [d])
      ∃ bs, EditExec.Encoded c.keyWidth c.valueWidth mid bs ∧
        RemoveTail.Removed ⟨c, n, leafSize c xs, d⟩ bs mid
          (removeRanges true c n (leafSize c xs) [d] page))

def SingleLaw : Prop :=
  ∀ c s p xs page i, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    i < xs.length → Result true c p xs [i] page ∧ SinglePlan c xs i page

def BulkLaw : Prop :=
  ∀ c s p xs page ids, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    Legal xs.length ids → Result false c p xs ids page

end EraseTrace
