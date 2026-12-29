-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterPage

namespace Hit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open EmptyEdit (ptr)
open WriterPage (page token raw rawPage readPage fromTable)

-- The middle row has the same value as the last. Its slot and
-- offset distinguish which value was actually borrowed.
def original := Val.adtVal 1 (.tuple [.tuple [rawPage, raw .i128 5, raw .i64 3]])
def word (n : Nat) : List Nat := n :: List.replicate 7 0
def bytes := [1, 0, 3, 0] ++ [0, 1, 2, 8, 9, 9].flatMap word ++ List.replicate 12 0
def image : Spec.Bytes := bytes.map (BitVec.ofNat 8)
def inputBytes : List AllocByte := bytes.map (fun x => .init (UInt8.ofNat x) none)
noncomputable def query (k : Nat) : Query :=
  let t := EmptyEdit.call WriteSeq.body_11 true original k
  { t with callerMem := ⟨t.callerMem.allocations ++ [⟨14, 3, .mut, inputBytes, true⟩]⟩ }

noncomputable def input := query 1
noncomputable def engine := sequential 11

def handle : Val → Bool
  | .bytes h => token 32 1 h
  | _ => false

-- Read handles used by get_page and by the recursive worker.
-- A successful service call alone does not determine this image.
noncomputable def pinned (cm : CallerMemory) (h : List AllocByte) :=
  if token 32 1 h then
    (Memory.buffer cm (ptr 14) 64).map fun bs => (page, bs)
  else none

-- Service 40 lends the bytes at allocation 14. Resolve the pending
-- handle only if the caller can still read that very image.
noncomputable def resolve : Memory.Pages :=
  ⟨pinned,
    fun cm h => if token 48 2 h then
      if Memory.buffer cm (ptr 14) 64 = some image then some (page, image) else none
    else none,
    fun _ _ => none⟩

private def ok (x : Val) := Val.adtVal 0 (.tuple [x])

noncomputable def supplyPage (m : MemoryState) (id : Nat) (xs : List (MirTy × Val)) :
    Option Val :=
  match id, argValues xs with
  | 47, [a, p, .enumVal _ 0] =>
    if fromTable a && readPage p then
      some (ok (.bytes (List.replicate 32 (.init 1 none))))
    else none
  | 40, [v] | 104, [v] => do
    let (.ref .shared ty, _) ← xs.head? | none
    let arg ← Memory.load ⟨m.allocations⟩ ty v
    if handle arg then
      if Nat.beq id 40 then some (.slicePtr (ptr 14) 64) else some rawPage
    else none
  | 100, [a] => if fromTable a then some (usizeScalarVal 64) else none
  | 106, [a, p] => if fromTable a && readPage p then some (.bool true) else none
  | 14, [v] => if handle v then some .unit else none
  | 108, [a, p] =>
    if fromTable a && readPage p then
      some (ok (.bytes (List.replicate 48 (.init 2 none))))
    else none
  | _, _ => none

-- A different receiver, page index or handle must not authorize
-- a loan, even when the caller presents the right byte count.
example (m : MemoryState) (a p : MirTy) :
    supplyPage m 108 [(a, .ptr ⟨some 9, 87, .isize⟩), (p, rawPage)] = none := by
  rfl

example (m : MemoryState) (a p : MirTy) :
    supplyPage m 108 [(a, .ptr ⟨some 9, 88, .isize⟩),
      (p, .tuple [raw .i32 0, raw .i32 2, raw .i8 0])] = none := by
  rfl

example : token 48 2 (List.replicate 47 (.init 2 none) ++ [.init 1 none]) = false := by
  rfl

noncomputable def resume := WriterPage.resume engine supplyPage

end Hit
