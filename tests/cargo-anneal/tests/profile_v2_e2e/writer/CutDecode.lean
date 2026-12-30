-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutEncode

namespace CutState
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- This reader is local to the examples. Equality of the complete
-- machine state is checked directly, independently of this format.
private abbrev Read := StateM Nat

private def read : Read Nat := fun n => (n % 4294967296, n / 4294967296)

private def getMany {α : Type} (elem : Read α) : Read (List α) := do
  let n ← read
  let mut xs := []
  for _ in [:n] do
    xs := (← elem) :: xs
  return xs.reverse

private def getOpt : Read (Option Nat) := do
  let n ← read
  return if n == 0 then none else some (n - 1)

private def getBytes : Read (List AllocByte) := getMany do
  let n ← read
  if n == 0 then return .uninit
  let p := (n - 1) / 256
  return .init (UInt8.ofNat (n - 1)) (if p == 0 then none else some (p - 1))

private def getWidth : Read IntWidth := do
  match ← read with
  | 8 => return .i8
  | 16 => return .i16
  | 32 => return .i32
  | 64 => return .i64
  | 128 => return .i128
  | _ => return .isize

private def getPair : Read Nat := do
  return (← read) + 4294967296 * (← read)

private def getPtr : Read PtrVal := do
  return ⟨← getOpt, UInt64.ofNat (← getPair), ← getWidth⟩

private def getValue : Nat → Read Val
  | 0 => pure .unit
  | n + 1 => do
    match ← read with
    | 1 =>
      let width ← getWidth
      let signed ← read
      let bits := (← getPair) + 18446744073709551616 * (← getPair)
      return .scalar ⟨width, signed == 1, BitVec.ofNat 128 bits⟩
    | 2 => return .ptr (← getPtr)
    | 3 => return .slicePtr (← getPtr) (UInt64.ofNat (← getPair))
    | 4 => return .vec (← getPtr) (UInt64.ofNat (← getPair)) (UInt64.ofNat (← getPair))
    | 5 => return .optionVal none
    | 6 => return .optionVal (some (← getValue n))
    | 7 => return .bool ((← read) == 1)
    | 9 => return .adtVal (← read) (← getValue n)
    | 10 => return .tuple (← getMany (getValue n))
    | 11 => return .bytes (← getBytes)
    | 12 => return .range (UInt64.ofNat (← getPair)) (UInt64.ofNat (← getPair))
    | 13 => return .array (← getMany (getValue n))
    | _ => return .unit

private def getMaybe : Read (Option Val) := do
  if (← read) == 0 then return none else return some (← getValue 16)

private def getLocal : Read LocalSlot := do
  match ← read with
  | 1 => return .immediate (← getMaybe)
  | 2 => return .indirect ⟨← read, ← read⟩
  | 3 => return .partialTuple (← getMany getMaybe)
  | 4 => return .movedEnumDiscr (← read)
  | _ => return .dead

private def getFrame : Read FrameState := do
  let f ← read
  let pc ← read
  let i ← read
  let xs ← getMany getLocal
  let dst ← getOpt
  let next ← if dst.isSome then some <$> read else pure none
  return ⟨f, pc, i, xs, none, dst.map (fun j => ⟨j, []⟩), next⟩

private def getAlloc : Read Allocation := do
  let index ← read
  let align ← read
  let mutability := if (← read) == 1 then Mutability.mut else .shared
  let live ← read
  return ⟨index, align, mutability, ← getBytes, live == 1⟩

private def load (q : Query) : Read State := do
  let frames ← getMany getFrame
  let next ← read
  return ⟨frames, q.callerMem, ⟨next, ← getMany getAlloc, []⟩⟩

def unpack (q : Query) (n : Nat) := (load q n).1

private def getRefTag : Nat → Read TbTagVal
  | 0 => pure .none
  | n + 1 => do
    match ← read with
    | 1 => return .ptrTag (← getOpt)
    | 2 => return .seq (← getMany (getRefTag n))
    | 3 => return .some (← getRefTag n)
    | _ => return .none

private def getEntry : Read MiriTagEntry := do
  let n ← read
  let p := match (n / 8) % 8 with
    | 1 => MiriPerm.reservedFrz false
    | 2 => .reservedFrz true
    | 3 => .reservedIM
    | 4 => .unique
    | 5 => .frozen
    | 6 => .disabled
    | _ => .cell
  let skip := match (n / 2) % 4 with
    | 1 => MiriSifa.read
    | 2 => .write
    | _ => .none
  return ⟨n / 64, p, n % 2 == 1, skip⟩

private def getTree : Read MiriAllocTree := do
  let id ← read
  let nodes ← getMany (do return MiriTopoNode.mk (← read) (← getOpt) (← getMany read))
  let segments ← getMany (do return MiriSegment.mk (← read) (← read) (← getMany getEntry))
  return ⟨id, nodes, segments⟩

private def getRoots : Read (List (AllocId × Nat)) := getMany (do return (← read, ← read))

private def loadTb (q : Query) : Read StateTb := do
  let tags ← getMany (do
    let id ← read
    let pending := (← getOpt).map IteratorFoldTb.optionMap
    return (id, pending, ← getMany (getRefTag 16)))
  let fid ← read
  let tid ← read
  let saved ← getMany (do return MiriFrameProtectors.mk (← read) (← getRoots))
  let trees ← getMany getTree
  let ptrs ← getMany (do return MemPtrTag.mk (← read) (← read) (← read))
  let roots ← getRoots
  let base ← load q
  let frames := base.frames.zipWith (fun f t =>
    FrameTb.mkState t.1 f t.2.2 t.2.1) tags
  return { frames, nextFrameId := fid, nextTag := tid, tbState := ⟨saved, trees⟩,
           memTags := ptrs, allocRootTags := roots, callerMem := q.callerMem,
           mem := base.mem }

def unpackTb (q : Query) (n : Nat) := (loadTb q n).1

end CutState
