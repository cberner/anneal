-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GetMir
import GetSeq
import ProfileSpec
import FieldsSpec
import DispatchSpec

namespace Point
open Spec Dispatch Trusted.MirAst Trusted.MirSemantics

-- Fix the positions, identities and external declarations in the
-- supplementary capture. Every trace below uses these same bodies.
def Code : Prop :=
  let p := GetMir.program
  let atPath := stringAppend "rust-path-v1::"
  let tree := stringAppend "tree_store::btree::Btree::<"
  let access := stringAppend "tree_store::btree_base::AccessGuard::<'_, "
  let leaf := stringAppend "tree_store::btree_base::LeafAccessor::<'a>::"
  let probe := stringAppend "tree_store::btree_base::LeafAccessor::<'_>::"
  let branch := stringAppend (stringAppend
    "tree_store::btree_base::BranchAccessor::<'_, "
    "tree_store::page_store::base::PageImpl>::")
  let base := stringAppend "tree_store::page_store::base::"
  let mem := " as tree_store::page_store::base::Page>::memory"
  p.pointerWidthBits = 64 ∧ p.mirProfileVersion = 3 ∧
  p.bodies = [
    GetMir.body_0, GetMir.body_1, GetMir.body_2, GetMir.body_3, GetMir.body_4,
    GetMir.body_5, GetMir.body_6, GetMir.body_7, GetMir.body_8, GetMir.body_9,
    GetMir.body_10, GetMir.body_11, GetMir.body_12, GetMir.body_13,
    GetMir.body_14, GetMir.body_15, GetMir.body_16, GetMir.body_17,
    GetMir.body_18, GetMir.body_19, GetMir.body_20, GetMir.body_21,
    GetMir.body_22, GetMir.body_23, GetMir.body_24, GetMir.body_25,
    GetMir.body_26, GetMir.body_27, GetMir.body_28, GetMir.body_29,
    GetMir.body_30, GetMir.body_31, GetMir.body_32, GetMir.body_33,
    GetMir.body_34, GetMir.body_35, GetMir.body_36, GetMir.body_37,
    GetMir.body_38, GetMir.body_39, GetMir.body_40, GetMir.body_41,
    GetMir.body_42, GetMir.body_43, GetMir.body_44, GetMir.body_45,
    GetMir.body_46, GetMir.body_47, GetMir.body_48, GetMir.body_49,
    GetMir.body_50, GetMir.body_51, GetMir.body_52, GetMir.body_53] ∧
  p.bodies.filter (fun b => b.isExternal) = [
    GetMir.body_12, GetMir.body_15, GetMir.body_16, GetMir.body_18,
    GetMir.body_22, GetMir.body_26, GetMir.body_52, GetMir.body_53] ∧
  p.bodies.map (fun b => b.identity) = List.map atPath [
    tree "&[u8], &[u8]>::get",
    tree "u64, u64>::get",
    tree "&[u8], &[u8]>::get_helper",
    tree "u64, u64>::get_helper",
    tree "&[u8], &[u8]>::new",
    tree "u64, u64>::new",
    access "&[u8]>::value",
    access "u64>::value",
    access "&[u8]>::with_page",
    access "u64>::with_page",
    "<&[u8] as types::Value>::as_bytes",
    "<u64 as types::Value>::as_bytes",
    stringAppend "<tree_store::page_store::base::PageImpl" mem,
    "<&[u8] as types::Value>::fixed_width",
    leaf "new",
    "tree_store::page_store::page_manager::PageResolver::get_page",
    "drop-glue::<tree_store::page_store::base::PageImpl>",
    "<u64 as types::Value>::fixed_width",
    "drop-glue::<tree_store::page_store::page_manager::PageResolver>",
    "tree_store::btree_base::EitherPage::<'_>::memory",
    "<&[u8] as types::Value>::from_bytes",
    "<u64 as types::Value>::from_bytes",
    stringAppend "<tree_store::page_store::base::PageMut<'_>" mem,
    probe "find_key::<&[u8]>",
    tree "&[u8], &[u8]>::get_helper::{closure#0}",
    leaf "value_range",
    "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone",
    leaf "value_start",
    leaf "value_end",
    leaf "num_pairs",
    leaf "key_end",
    leaf "key_section_start",
    branch "new",
    branch "child_for_key::<&[u8]>",
    "<&[u8] as types::Key>::compare",
    probe "find_key::<u64>",
    tree "u64, u64>::get_helper::{closure#0}",
    branch "child_for_key::<u64>",
    "<u64 as types::Key>::compare",
    probe "position::<&[u8]>",
    leaf "key_unchecked",
    leaf "key_start",
    branch "num_keys",
    branch "key",
    branch "child_page",
    base "PageNumber::serialized_size",
    base "PageNumber::from_le_bytes",
    probe "position::<u64>",
    branch "key_offset",
    branch "key_end",
    branch "count_children",
    branch "key_section_start",
    "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
    "shared::<db::TransactionGuard>::drop"] ∧
  GetSeq.program.pointerWidthBits = 64 ∧ GetSeq.program.mirProfileVersion = 2 ∧
  Dispatch.Agree p.bodies GetSeq.program.bodies

def number (p : Page) := Data.fields [.word p.region, .word p.index, .word p.order]

def immutable (p : Page) (page : Bytes) :=
  Data.fields [.page page, number p]

-- Keep the Option variant returned by Value::fixed_width in the
-- constructor arguments and in every accessor field.
def widthValue (w : Option Nat) :=
  Data.tagged (if w.isSome then 1 else 0) (w.toList.map Data.word)

def leafArgs (c : Config) (page : Bytes) (n : Nat) :=
  Data.fields [.page page, widthValue c.keyWidth, widthValue c.valueWidth, .word n]

def branchArgs (c : Config) (p : Page) (page : Bytes) (n : Nat) :=
  Data.fields [immutable p page, .word n, widthValue c.keyWidth]

def pair (i : Nat) (hit : Bool) :=
  Data.fields [.word i, .word (if hit then 1 else 0)]

def child (i : Nat) (p : Page) := Data.fields [.word i, number p]

def present (v : Data) := Data.tagged 1 [v]
def absent := Data.tagged 0 []
def index (i : Nat) (hit : Bool) := if hit then present (.word i) else absent

-- Ordering has repr(i8). SwitchInt sees its low eight bits.
def comparison : OrderingVal → Data
  | .less => .tagged 255 []
  | .equal => .tagged 0 []
  | .greater => .tagged 1 []

-- Inspect the last call inside the captured Key::compare. Supply the
-- result of the primitive comparison and follow the remaining blocks
-- to the return. Any earlier calls must match the given event list.
def CompareCall (b : Body) (a d : Bytes) (es : List Event) (op : CoreCallOp)
    (values : List Data) (raw expected : OrderingVal) :=
  let finishAt := fun pc s =>
    ∃ block t args next,
      b.basicBlocks[pc]? = some block ∧
      statements s block.statements = some t ∧
      block.terminator = .coreCall op args ⟨0, []⟩ (some next) .unreachable ∧
      operands t args = some values ∧
      Run b (comparison expected) next (put t 0 (some (comparison raw))) []
  Path b (fun _ => False) finishAt 0 (init [.bytes a, .bytes d]) es

-- ByteLaw ties the slice primitive to the order on full byte lists.
-- Unsigned integer comparison must see the two little-endian reads,
-- in argument order. Each read itself must follow from the actual
-- from_bytes body, including its length assertion.
def KeyCalls (slice word read : Body) :=
  (∀ a b, CompareCall slice a b [] (.byteSliceCmp .cmp false)
    [.bytes a, .bytes b] (compareBytes a b) (compareBytes a b)) ∧
  ∀ a b : Bytes, a.length = 8 → b.length = 8 →
    let x := readNat 8 a
    let y := readNat 8 b
    Trace read [.bytes a] [] (.word x) ∧
    Trace read [.bytes b] [] (.word y) ∧
    CompareCall word a b
      [.call 21 [.bytes a] (.word x), .call 21 [.bytes b] (.word y)]
      (.refIntOrdCmp .i64 false) [.word x, .word y]
      (if x < y then .less else if x = y then .equal else .greater)
      (compareWords a b)

def Comparators :=
  ByteLaw ∧ KeyCalls GetMir.body_34 GetMir.body_38 GetMir.body_21 ∧
    KeyCalls GetSeq.body_34 GetSeq.body_38 GetSeq.body_21

structure Probe where
  i : Nat
  k : Bytes
  order : OrderingVal

-- The insertion slot lies in the closed interval [lo, hi]. A probe,
-- unlike the answer, must lie strictly below hi. Record the key read
-- at the midpoint and the exact slice that supplies that key.
structure Window (page : Bytes) (offset : Nat → Nat) (ks : List Bytes)
    (lo hi i : Nat) (k : Bytes) : Prop where
  low : lo ≤ i
  high : i < hi
  count : hi ≤ ks.length
  middle : i = Nat.div (lo + hi) 2
  key : ks[i]? = some k
  bytes : Fields.Slice page (offset i) (offset (i + 1)) k

inductive Checked (page : Bytes) (offset : Nat → Nat) (ks : List Bytes)
    (cmp : Compare) (q : Bytes) :
    Nat → Nat → List Probe → Nat → Bool → Prop where
  | miss {i} (bound : i ≤ ks.length) : Checked page offset ks cmp q i i [] i false
  | hit {lo hi m k}
      (step : Window page offset ks lo hi m k) (eq : cmp q k = .equal) :
      Checked page offset ks cmp q lo hi [⟨m, k, .equal⟩] m true
  | left {lo hi m k rest i hit}
      (step : Window page offset ks lo hi m k) (lt : cmp q k = .less)
      (next : Checked page offset ks cmp q lo m rest i hit) :
      Checked page offset ks cmp q lo hi (⟨m, k, .less⟩ :: rest) i hit
  | right {lo hi m k rest i hit}
      (step : Window page offset ks lo hi m k) (gt : cmp q k = .greater)
      (next : Checked page offset ks cmp q (m + 1) hi rest i hit) :
      Checked page offset ks cmp q lo hi (⟨m, k, .greater⟩ :: rest) i hit

def calls (fixed branch : Bool) (a : Data) (q : Bytes) : List Probe → List Event
  | [] => []
  | p :: rest =>
    .call (if branch then 43 else 40) [a, .word p.i]
      (if branch then present (.bytes p.k) else .bytes p.k) ::
    .call (if fixed then 38 else 34) [.bytes q, .bytes p.k] (comparison p.order) ::
    calls fixed branch a q rest

def positionBody (fixed : Bool) :=
  if fixed then GetMir.body_47 else GetMir.body_39

def findBody (fixed : Bool) :=
  if fixed then GetMir.body_35 else GetMir.body_23

def branchBody (fixed : Bool) :=
  if fixed then GetMir.body_37 else GetMir.body_33

def Leaf (fixed : Bool) (c : Config) (cmp : Compare) (page : Bytes)
    (xs : List Entry) (q : Bytes) (i : Nat) (hit : Bool) :=
  let ks := xs.map Prod.fst
  let offsets := Fields.boundary page c.keyWidth 4 (keyStart c xs.length)
  let a := leafArgs c page xs.length
  let args := [a, Data.bytes q]
  Located c ks q i hit ∧
  position cmp q ks = some (i, hit) ∧
  (∃ probes,
    Checked page offsets ks cmp q 0 xs.length probes i hit ∧
    Trace (positionBody fixed) args
      (.call 29 [a] (.word xs.length) :: calls fixed false a q probes)
      (pair i hit)) ∧
  Trace (findBody fixed) args
    [.call (if fixed then 47 else 39) args (pair i hit)] (index i hit)

def Branch (fixed : Bool) (c : Config) (cmp : Compare) (p : Page)
    (page : Bytes) (ks : List Bytes) (q : Bytes) (i : Nat) (hit : Bool)
    (next : Page) :=
  let n := ks.length
  let offsets := Fields.boundary page c.keyWidth (Fields.branchTable n)
    (Fields.branchKeyStart c n)
  let a := branchArgs c p page n
  Located c ks q i hit ∧
  position cmp q ks = some (i, hit) ∧
  Fields.ChildAt page n i next ∧
  (∀ j, ks[j]? = some q → i = j) ∧
  ∃ probes,
    Checked page offsets ks cmp q 0 n probes i hit ∧
    Trace (branchBody fixed) [a, .bytes q]
      (.call 42 [a] (.word n) :: (calls fixed true a q probes ++
        [.call 44 [a, .word i] (present (number next))]))
      (child i next)

-- The comparison events are parameterized by a lawful order. The closed
-- production claim selects the order belonging to each Rust instantiation.
def Routing (fixed : Bool) (c : Config) (cmp : Compare) :=
  (∀ page xs, Fields.LeafFields c page xs → ordered c xs → ∀ q,
    ∃ i hit, Leaf fixed c cmp page xs q i hit ∧
      lookup q xs = (if hit then xs[i]?.map Prod.snd else none)) ∧
  (∀ p page vs ks used,
    Fields.BranchFields c page used (vs.map View.root) ks →
    Partition c vs ks → live vs → ∀ q,
    ∃ i hit v, vs[i]? = some v ∧
      Branch fixed c cmp p page ks q i hit v.root ∧
      lookup q (contents vs) = v.get q)

end Point
