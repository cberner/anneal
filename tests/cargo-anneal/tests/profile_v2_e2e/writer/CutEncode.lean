-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotStep

namespace CutState
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Generate candidates for the test's intermediate states. Only
-- ordinary frames and the shapes used by the fixture are needed.
-- The test kernel-checks equality to the original, uncompressed
-- state at each cut. A lossy or incorrect candidate cannot pass.
private def radix := 4294967296

-- A zero accumulator propagates failure on an unsupported form.
private def word (x rest : Nat) :=
  if rest == 0 || radix ≤ x then 0 else rest * radix + x

private def many {α : Type} (elem : α → Nat → Nat) (xs : List α) (rest : Nat) :=
  word xs.length (xs.reverse.foldl (fun n x => elem x n) rest)

private def bytes := many fun b : AllocByte =>
  match b with
  | .uninit => word 0
  | .init b p => word (1 + b.toNat + 256 * ((p.map Nat.succ).getD 0))

private def width : IntWidth → Nat
  | .isize => 0
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .i128 => 128

private def pair (n rest : Nat) := word (n % radix) (word (n / radix) rest)

private def pointer (p : PtrVal) (rest : Nat) :=
  word ((p.allocId.map Nat.succ).getD 0)
    (pair p.offsetBytes.toNat (word (width p.width) rest))

private def value : Nat → Val → Nat → Nat
  | _ + 1, .scalar s, rest =>
    let base := radix * radix
    word 1 (word (width s.width) (word s.signed.toNat
      (pair (s.bits.toNat % base) (pair (s.bits.toNat / base) rest))))
  | _ + 1, .ptr p, rest => word 2 (pointer p rest)
  | _ + 1, .slicePtr p n, rest => word 3 (pointer p (pair n.toNat rest))
  | _ + 1, .vec p capacity n, rest =>
    word 4 (pointer p (pair capacity.toNat (pair n.toNat rest)))
  | _ + 1, .optionVal none, rest => word 5 rest
  | k + 1, .optionVal (some v), rest => word 6 (value k v rest)
  | _ + 1, .bool b, rest => word 7 (word b.toNat rest)
  | _ + 1, .unit, rest => word 8 rest
  | k + 1, .adtVal tag v, rest => word 9 (word tag (value k v rest))
  | k + 1, .tuple vs, rest => word 10 (many (value k) vs rest)
  | _ + 1, .bytes bs, rest => word 11 (bytes bs rest)
  | _ + 1, .range i j, rest => word 12 (pair i.toNat (pair j.toNat rest))
  -- Variable-width lookup pauses with a four-byte leaf offset.
  | k + 1, .array vs, rest => word 13 (many (value k) vs rest)
  | _, _, _ => 0

private def optValue (v : Option Val) (rest : Nat) :=
  match v with
  | none => word 0 rest
  | some x => word 1 (value 16 x rest)

private def localSlot : LocalSlot → Nat → Nat
  | .dead, rest => word 0 rest
  | .immediate v, rest => word 1 (optValue v rest)
  | .indirect p, rest => word 2 (word p.allocId (word p.offset rest))
  | .partialTuple vs, rest => word 3 (many optValue vs rest)
  | .movedEnumDiscr v, rest => word 4 (word v rest)

private def frame (f : FrameState) (rest : Nat) :=
  let saved := match f.sysrootOp?, f.retDst?, f.retTarget? with
    | none, none, none => word 0 rest
    | none, some ⟨i, []⟩, some j => word (i + 1) (word j rest)
    | _, _, _ => 0
  word f.defId (word f.blockIdx (word f.stmtIdx (many localSlot f.locals saved)))

private def alloc (x : Allocation) (rest : Nat) :=
  let write := match x.mutability with | .mut => 1 | .shared => 0
  word x.allocId (word x.alignLog2 (word write (word x.live.toNat (bytes x.bytes rest))))

def pack : Option State → Nat
  | some s =>
    if s.mem.exposedAllocs.isEmpty then
      many frame s.frames (word s.mem.nextAllocId (many alloc s.mem.allocations 1))
    else 0
  | none => 0

-- Along with the tag trees, protectors and locals, save the frame
-- that owns the loans of an Option::map callback during lookup.
-- Other suspended calls and exposed pointers remain unsupported.
private def refTag : Nat → TbTagVal → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, .none, rest => word 0 rest
  | _ + 1, .ptrTag t, rest => word 1 (word ((t.map Nat.succ).getD 0) rest)
  | n + 1, .seq xs, rest => word 2 (many (refTag n) xs rest)
  | n + 1, .some x, rest => word 3 (refTag n x rest)

private def entry (e : MiriTagEntry) (rest : Nat) :=
  let p := match e.loc.perm with
    | .cell => 0
    | .reservedFrz b => 1 + b.toNat
    | .reservedIM => 3
    | .unique => 4
    | .frozen => 5
    | .disabled => 6
  let skip := match e.loc.sifa with
    | .none => 0
    | .read => 1
    | .write => 2
  word (e.tag * 64 + p * 8 + skip * 2 + e.loc.accessed.toNat) rest

private def tree (x : MiriAllocTree) (rest : Nat) :=
  let node := fun (a : MiriTopoNode) r =>
    word a.tag (word ((a.parent.map Nat.succ).getD 0) (many word a.children r))
  let range := fun (a : MiriSegment) r =>
    word a.offset (word a.size (many entry a.entries r))
  word x.allocId (many node x.tree (many range x.segments rest))

private def roots := many fun (p : AllocId × Nat) r => word p.1 (word p.2 r)

def tagged : Option StateTb → Nat
  | none => 0
  | some s =>
    let extra := fun (f : FrameTb) r =>
      let fields := many (refTag 16) f.localTags r
      match f.pending with
      | none => word f.frameId (word 0 fields)
      | some (.optionMap id) => word f.frameId (word (id + 1) fields)
      | _ => 0
    let saved := fun (f : MiriFrameProtectors) r =>
      word f.frameId (roots f.protectedTags r)
    let ptr := fun (p : MemPtrTag) r => word p.allocId (word p.byteOffset (word p.tag r))
    let base := pack (some ⟨s.frames.map FrameTb.frame, s.callerMem, s.mem⟩)
    let provenance := many ptr s.memTags (roots s.allocRootTags base)
    let borrows := many saved s.tbState.frames (many tree s.tbState.allocTrees provenance)
    if s.exposedTags.isEmpty then
      many extra s.frames (word s.nextFrameId (word s.nextTag borrows))
    else 0

end CutState
