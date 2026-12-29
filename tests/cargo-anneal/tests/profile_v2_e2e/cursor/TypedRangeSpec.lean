-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanSpec
import DispatchSpec

namespace Scan.Typed
open Spec Trusted.MirAst

-- Split the name at the outer concatenation emitted by capture.
def At (p : Program) (i : Nat) (a b : String) :=
  p.bodies[i]?.map (fun v => (v.isExternal, v.identity)) =
    some (false, stringAppend a b)

-- Read the actual Range and RangeFull specializations of new, encode_bounds
-- and their closures. The callback reads the key through the reflexive
-- Borrow implementation. The Value implementation at 99 or 100 then
-- supplies the bytes copied into a new vector.
def Named (p : Program) : Prop :=
  At p 65 "rust-path-v1::tree_store::btree_cursor_range::BtreeCursorRange::"
    "<&[u8], &[u8]>::new::<'_, core::ops::range::Range<&[u8]>, &[u8]>" ∧
  At p 66 "rust-path-v1::tree_store::btree_cursor_range::BtreeCursorRange::"
    "<&[u8], &[u8]>::new::<'_, core::ops::range::RangeFull, &[u8]>" ∧
  At p 67 "rust-path-v1::tree_store::btree_cursor_range::BtreeCursorRange::"
    "<u64, u64>::new::<'_, core::ops::range::Range<u64>, u64>" ∧
  At p 68 "rust-path-v1::tree_store::btree_cursor_range::BtreeCursorRange::"
    "<u64, u64>::new::<'_, core::ops::range::RangeFull, u64>" ∧
  At p 95 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, &[u8], &[u8], core::ops::range::Range<&[u8]>>" ∧
  At p 96 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, &[u8], &[u8], core::ops::range::RangeFull>" ∧
  At p 97 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, u64, u64, core::ops::range::Range<u64>>" ∧
  At p 98 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, u64, u64, core::ops::range::RangeFull>" ∧
  NativeView.Dependency p 99 false "<&[u8] as types::Value>::as_bytes" ∧
  NativeView.Dependency p 100 false "<u64 as types::Value>::as_bytes" ∧
  At p 165 "rust-path-v1::tree_store::btree_iters::encode_bounds::<'_, &[u8]"
    ", &[u8], core::ops::range::Range<&[u8]>>::{closure#0}" ∧
  At p 166 "rust-path-v1::tree_store::btree_iters::encode_bounds::<'_, &[u8]"
    ", &[u8], core::ops::range::RangeFull>::{closure#0}" ∧
  At p 167 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, u64, u64, core::ops::range::Range<u64>>::{closure#0}" ∧
  At p 168 "rust-path-v1::tree_store::btree_iters::encode_bo"
    "unds::<'_, u64, u64, core::ops::range::RangeFull>::{closure#0}"

inductive Input where
  | word (a b : BitVec 64)
  | slice (a b : Bytes)
  | all (fixed : Bool)

namespace Input
def fixed : Input → Bool
  | .word .. => true
  | .slice .. => false
  | .all w => w

def index : Input → Nat
  | .word .. => 2
  | .slice .. => 0
  | .all true => 3
  | .all false => 1

def value : Input → Dispatch.Data
  | .word a b => .fields [.word a.toNat, .word b.toNat]
  | .slice a b => .fields [.bytes a, .bytes b]
  | .all _ => .fields []

def lower : Input → Endpoint Bytes
  | .word a _ => .included (little 8 a.toNat)
  | .slice a _ => .included a
  | .all _ => .unbounded

def upper : Input → Endpoint Bytes
  | .word _ b => .excluded (little 8 b.toNat)
  | .slice _ b => .excluded b
  | .all _ => .unbounded
end Input

-- The byte projection erases shared loans and represents both byte slices
-- and the payload of the newly allocated vector by their contents. The
-- native runs check the allocation, lifetime and element layout separately.
abbrev Invoke := Nat → List Dispatch.Data → Option Dispatch.Data

-- Check the MIR call target even when the bound has no payload.
def mapBound (f : Invoke) (mapper id : Nat) (args : List Dispatch.Data) :
    Option Dispatch.Data :=
  if id != mapper then none else
    match args with
    | [.tagged 2 [], .fields []] => some (.tagged 2 [])
    | [.tagged tag [v], .fields []] => do
      if tag > 1 then none else
        let .bytes bs ← f id [.fields [], v] | none
        some (.tagged tag [.bytes bs])
    | _ => none

def primitive : CoreCallOp → List Dispatch.Data → Option Dispatch.Data
  | .rangeFullBound, [.fields []] => some (.tagged 2 [])
  | .rangeKeyBound false, [.fields [a, _]] => some (.tagged 0 [a])
  | .rangeKeyBound true, [.fields [_, b]] => some (.tagged 1 [b])
  | .borrowKey, [k] => some k
  | .vec (.fromSlice (.int .i8 false) true), [.bytes bs]
  | .sliceToVecBytes, [.bytes bs]
  | .arrayAsSlice, [.bytes bs]
  | .sliceAsRefBytes, [.bytes bs] => some (.bytes bs)
  | .intToLeBytes .i64 false, [.word n] => some (.bytes (little 8 n))
  | _, _ => none

-- Execute the encoder, its mapper and as_bytes. Follow the captured
-- continuations. Every local read and each nested call must succeed.
def body (f : Invoke) (mapper : Nat) (b : Body) :
    Nat → Nat → Dispatch.Regs → Option Dispatch.Data
  | 0, _, _ => none
  | fuel + 1, pc, s => do
    let block ← b.basicBlocks[pc]?
    let s ← Dispatch.statements s block.statements
    match block.terminator with
    | .return_ => s 0
    | .goto next => body f mapper b fuel next s
    | .call id args ⟨dst, []⟩ (some next) .unreachable =>
      let v ← f id (← Dispatch.operands s args)
      body f mapper b fuel next (Dispatch.put s dst (some v))
    | .callVia .boundMap id args ⟨dst, []⟩ (some next) .unreachable =>
      let v ← mapBound f mapper id (← Dispatch.operands s args)
      body f mapper b fuel next (Dispatch.put s dst (some v))
    | .coreCall op args ⟨dst, []⟩ (some next) .unreachable =>
      let v ← primitive op (← Dispatch.operands s args)
      body f mapper b fuel next (Dispatch.put s dst (some v))
    | _ => none

def invoke (p : Program) (mapper : Nat) : Nat → Invoke
  | 0 => fun _ _ => none
  | depth + 1 => fun id args => do
    let b ← p.bodies[id]?
    if b.isExternal || b.argumentCount != args.length then none else
      body (invoke p mapper depth) mapper b 6 0 (Dispatch.init args)

def limit : Endpoint Bytes → Dispatch.Data
  | .included key => .tagged 0 [.bytes key]
  | .excluded key => .tagged 1 [.bytes key]
  | .unbounded => .tagged 2 []

def root : Option Page → Dispatch.Data
  | none => .tagged 0 []
  | some p => .tagged 1 [.fields [.word p.region, .word p.index, .word p.order]]

def Encoded (p : Program) (q : Input) :=
  invoke p (165 + q.index) 3 (95 + q.index) [q.value] =
    some (.fields [limit q.lower, limit q.upper])

-- A fresh token names the opaque page resolver. The wrapper has to
-- forward the exact reply of from_bounds to its caller, including errors.
def Forward (p : Program) (q : Input) (r : Option Page) :=
  ∀ resolver hint out, ∃ b, p.bodies[65 + q.index]? = some b ∧
    Dispatch.Trace b [q.value, root r, .token resolver, .word hint]
      [.call (95 + q.index) [q.value] (.fields [limit q.lower, limit q.upper]),
       .call (if q.fixed then 62 else 61)
        [limit q.lower, limit q.upper, root r, .token resolver, .word hint] out] out

def Opens (p : Program) (q : Input) (w : World) (source : Option View) (v : Data) :=
  let r := rootPage source
  let page := match r with
    | none => absent
    | some n => present (.number n)
  Encoded p q ∧ Forward p q r ∧
  Trace w .fromBounds [bound q.lower, bound q.upper, page, .resolver, .hint]
    (.live []) (.live []) (ok v) []

def program (tb : Bool) := if tb then RangeMir.program else RangeSeq.program

def Law : Prop :=
  ∀ tb, Named (program tb) ∧ ∀ q, Encoded (program tb) q ∧
    (∀ r, Forward (program tb) q r) ∧
    ∀ w source v, Opens (program tb) q w source v ↔
      Starts w source q.lower q.upper v

end Scan.Typed
