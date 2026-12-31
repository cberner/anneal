-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiRangeSpec
import TypedRangeSpec

namespace TableApi
open Spec Dispatch Point

-- The two key ABIs, with the exact data passed to Key::as_bytes.
def Key : Bool → Type
  | true => BitVec 64
  | false => Bytes

def value : (fixed : Bool) → Key fixed → Data
  | true, k => .word k.toNat
  | false, k => .bytes k

def bytes : (fixed : Bool) → Key fixed → Bytes
  | true, k => little 8 k.toNat
  | false, k => k

def input (f : Bool) : Endpoint (Key f) → Data
  | .unbounded => .tagged 2 []
  | .included k => .tagged 0 [value f k]
  | .excluded k => .tagged 1 [value f k]

def encoded (f : Bool) : Endpoint (Key f) → Endpoint Bytes
  | .unbounded => .unbounded
  | .included k => .included (bytes f k)
  | .excluded k => .excluded (bytes f k)

def borrowTx : Event := ⟨.transaction, [transaction], transaction⟩

def openRange (tree : Data) (a b : Endpoint Bytes) (out : Data) : Event :=
  ⟨.range, [tree, Scan.Typed.limit a, Scan.Typed.limit b], out⟩

-- Distinguish failure to acquire the write-side snapshot from failure
-- of the common range constructor. In either case no iterator escapes.
structure Opens (h : Handles) (root tree q : Data) (a b : Endpoint Bytes)
    (read write keep : Method) : Prop where
  reader : Run read [TableRead.table h.name tree, q]
    [openRange tree a b (ok handle), retain] (ok borrowed)
  lasting : Run keep [TableRead.table h.name tree, q]
    [openRange tree a b (ok handle), retain, retain] (ok owned)
  writerRun : Run write [writer h root, q]
    (opening h root (ok tree) ++ [openRange tree a b (ok handle), borrowTx])
    (ok borrowed)
  rootError : ∀ e, Run write [writer h root, q] (opening h root (err e)) (err e)
  failed : ∀ e,
    let attempt := openRange tree a b (err e)
    Run read [TableRead.table h.name tree, q] [attempt] (err e) ∧
    Run keep [TableRead.table h.name tree, q] [attempt] (err e) ∧
    Run write [writer h root, q] (opening h root (ok tree) ++ [attempt]) (err e)

def Full (h : Handles) (root tree : Data) :=
  let start := openRange tree .unbounded .unbounded
  Opens h root tree unit .unbounded .unbounded .readAll .writeAll .readAllOwned ∧
  Run .readIter [TableRead.table h.name tree] [start (ok handle), retain] (ok borrowed) ∧
  Run .writeIter [writer h root] (opening h root (ok tree) ++
    [start (ok handle), borrowTx]) (ok borrowed) ∧
  ∀ e, Run .readIter [TableRead.table h.name tree] [start (err e)] (err e) ∧
    Run .writeIter [writer h root] (opening h root (err e)) (err e) ∧
    Run .writeIter [writer h root] (opening h root (ok tree) ++ [start (err e)]) (err e)

def PairOpen (h : Handles) (root tree : Data) (f : Bool) (a b : Endpoint (Key f)) :=
  Opens h root tree (.fields [input f a, input f b]) (encoded f a) (encoded f b)
    .readPair .writePair .readPairOwned

def HalfOpen (h : Handles) (root tree : Data) (f : Bool) (x y : Key f) :=
  Opens h root tree (.fields [value f x, value f y])
    (.included (bytes f x)) (.excluded (bytes f y)) .readRange .writeRange .readRangeOwned

-- Source identifies the live receiver and proves the MIR constructor
-- call behind the mutable table's read_tree, including the error arm.
def Source (f : Bool) (s : Store) (sum : Nat) : Option View → Data → Data → Prop
  | none, root, tree => root = absent ∧ tree = receiver (request sum).hint absent absent ∧
      Empty (request sum) f
  | some t, root, tree => ∃ image, s t.root = some image ∧
      let req := request sum
      let r : Snapshot := ⟨t.root, image⟩
      root = present (header req t.root t.rows.length) ∧
      tree = cached req r t.rows.length ∧ Created req f r t.rows.length

def OpenLaw := ∀ f c cmp, Types f c → KeyOrder c cmp → ∀ s d t,
  Update.Valid c s d t → (Update.rows t).length < 2 ^ 64 → ∀ h sum,
    ∃ root tree, Source f s sum t root tree ∧ Full h root tree ∧
      (∀ x y, HalfOpen h root tree f x y) ∧ (∀ a b, PairOpen h root tree f a b) ∧
      ∀ allow a b, Scan.Legal c a → Scan.Legal c b → ∀ ds,
        let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
        ∃ v rs, Scan.Starts w t a b v ∧ PublicSteps f w v (.live []) ds rs ∧
          Scan.Answers (Scan.selectedRows cmp a b t) ds rs ∧
          (Scan.Reliable w → rs = Scan.normal (Scan.selectedRows cmp a b t) ds)

end TableApi
