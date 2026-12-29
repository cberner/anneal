-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitLayout
import GuardPublishSpec

namespace Hit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Update Update.Machine
open EmptyEdit (ptr)

-- Call AccessGuard<u64>::drop itself. The caller moves the returned
-- guard into fresh storage and leaves every original allocation alone.
-- The subsequent drop of the PageMut field and the allocator's release
-- are separate obligations of the storage adapter.
noncomputable def destructor := sequential 139

noncomputable def receiver (m : CallerMemory) (g : Val) : Option Query := do
  let .ref .mut ty ← WriteSeq.body_139.locals[1]? | none
  let payload := EmptyEdit.encode ty g
  if m.allocations.any (fun a => Nat.beq a.allocId 15) || payload.isEmpty then none
  else some ⟨[.ptr (ptr 15)], ⟨m.allocations ++ [⟨15, 3, .mut, payload, true⟩]⟩⟩

-- The page handle begins 32 bytes into the guard. Lend the backing
-- allocation only on the original token and all 64 original bytes.
private noncomputable def lend (m : MemoryState) (id : Nat) (xs : List (MirTy × Val)) :
    Option Val := do
  let 64 := id | none
  let [(.ref .mut ty, .ptr ⟨some 15, 32, .isize⟩)] := xs | none
  let .bytes h ← Memory.load ⟨m.allocations⟩ ty (.ptr ⟨some 15, 32, .isize⟩) | none
  if WriterPage.token 48 2 h && decide (Memory.buffer ⟨m.allocations⟩ (ptr 14) 64 = some image)
  then some (.slicePtr (ptr 14) 64)
  else none

-- Keep well-formed bytes at both offsets. A different receiver
-- must still fail independently of the token and original image.
private noncomputable def checkLoan (atByte : UInt64) (tok : UInt8)
    (data : List AllocByte) : Option Val := do
  let ty ← WriteSeq.body_64.locals[1]?
  let mem : MemoryState :=
    ⟨16, [⟨14, 3, .mut, data, true⟩,
      ⟨15, 3, .mut, List.replicate 96 (.init tok none), true⟩], []⟩
  lend mem 64 [(ty, .ptr ⟨some 15, atByte, .isize⟩)]

example : checkLoan 32 2 inputBytes = some (.slicePtr (ptr 14) 64) := by
  redb_kernel_refl

example : checkLoan 0 2 inputBytes = none := by redb_kernel_refl

example : checkLoan 32 1 inputBytes = none := by redb_kernel_refl

example : checkLoan 32 2 (inputBytes.set 12 (.init 0 none)) = none := by
  redb_kernel_refl

noncomputable def onDrop := WriterPage.resume destructor lend

noncomputable def release (out : Out) : Option Bytes := do
  let .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) := out.ret | none
  let q ← receiver out.callerMem g
  let result ← EmptyEdit.record destructor onDrop q [64]
  let .unit := result.ret | none
  Memory.buffer result.callerMem (ptr 14) 64

def Released (out : Out) (pageBytes : Option Bytes) :=
  ∃ g q s done, out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) ∧
    receiver out.callerMem g = some q ∧ destructor.initial q s ∧
    EmptyEdit.Calls destructor onDrop done [64] s ∧
    Run destructor (EmptyEdit.serve destructor onDrop) (.done (.returned done)) s ∧
    ∀ v, Run destructor (EmptyEdit.serve destructor onDrop) (.done (.returned v)) s →
      v.ret = .unit ∧ Memory.buffer v.callerMem (ptr 14) 64 = pageBytes

theorem released {out : Out} {bs : Bytes} (seen : release out = some bs) :
    Released out (some bs) := by
  unfold release at seen
  split at seen
  · rename_i g ret
    cases arg : receiver out.callerMem g with
    | none => rw [arg] at seen; cases seen
    | some q =>
      simp only [arg, Option.bind_eq_bind, Option.bind_some] at seen
      unfold EmptyEdit.record at seen
      cases start : destructor.boot q with
      | error => rw [start] at seen; cases seen
      | ok s =>
        simp only [start] at seen
        cases last : EmptyEdit.execute destructor onDrop 3600 [64] s with
        | none => rw [last] at seen; cases seen
        | some done =>
          simp only [last, Option.bind_some] at seen
          split at seen
          · rename_i unitRet
            have h := EmptyEdit.executed last
            refine ⟨g, q, s, done, ret, arg, start, h, h.run, ?_⟩
            intro v run
            rw [h.agrees run]
            exact ⟨unitRet, seen⟩
          · cases seen
  · cases seen

end Hit
