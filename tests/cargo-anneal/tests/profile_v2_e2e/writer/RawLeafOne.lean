-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedbKernel
import WriterBridge
import WriterSlots

/-!
Check the real RawLeafBuilder constructor and append as two calls.
The constructor receives all fourteen bytes of a writable window.
No input byte, including the unused flag, is fixed. The inputs to
append contain the encoded returned builder and initialized page.
-/

namespace RedbWriters.One

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.Redb Anneal.Redb.Encode Captured

abbrev Image := Fin 14 → UInt8
abbrev space (s : Image) : Bytes := [s 4,s 5,s 6,s 7,s 8,s 9,s 10,s 11,s 12,s 13]
abbrev fresh (s : Image) : Bytes := [s 0,s 1,s 2,s 3] ++ space s
abbrev initial (s : Image) : Bytes := header 1 (s 1) 1 ++ space s
abbrev complete (s : Image) (k v : UInt8) : Bytes := leaf variableWidth (s 1) [([k],[v])]

abbrev placed (id : Nat) (xs : Bytes) : Allocation :=
  ⟨id,0,.mut,xs.map (fun x => .init x none),true⟩

abbrev pointer (id n : Nat) := Val.slicePtr ⟨some id,0,.isize⟩ (UInt64.ofNat n)
abbrev wordVal (n : Nat) := Val.scalar ⟨.isize,false,BitVec.ofNat 128 n⟩
abbrev missing := Val.optionVal none
abbrev builder (n : Nat) := Val.tuple [pointer 2 14,missing,missing,wordVal 1,wordVal 1,wordVal n]

noncomputable abbrev create : Program := {program with entryDefId := 1}
noncomputable abbrev append : Program := {program with entryDefId := 5}

abbrev openPage (s : Image) : Query :=
  ⟨[pointer 2 14,wordVal 1,missing,missing,wordVal 1],⟨[placed 2 (fresh s)]⟩⟩

noncomputable abbrev localSlot (n : Nat) : Allocation :=
  ⟨1,3,.mut,(match encodeValV2 .little ty_2 (builder n) with | .ok bs => bs | _ => []),true⟩

noncomputable abbrev frame (n : Nat) (raw : Bytes) (k v : UInt8) : CallerMemory :=
  ⟨[localSlot n,placed 2 raw,placed 3 [k],placed 4 [v]]⟩

noncomputable abbrev push (s : Image) (k v : UInt8) : Query :=
  ⟨[.ptr ⟨some 1,0,.isize⟩,pointer 3 1,pointer 4 1],frame 0 (initial s) k v⟩

theorem encoded : encodeValV2 .little ty_2 (builder 0) = .ok (localSlot 0).bytes ∧
    (localSlot 0).bytes.length = 72 := ⟨rfl, rfl⟩

theorem accepts_new (s : Image) : ValidEntryArgsTb body_1 (openPage s) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

theorem accepts_append (s : Image) (k v : UInt8) : ValidEntryArgsTb body_5 (push s k v) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

private theorem constructor_run : ∀ s : Image,
    runProgramTbWith create tbProgramMeta (openPage s) 100 =
      .done (.returned ⟨builder 0,⟨[placed 2 (initial s)]⟩⟩) := by redb_kernel_refl

private theorem append_run : ∀ (s : Image) (k v : UInt8),
    Slots.run append tbProgramMeta body_5 (push s k v) 900 =
      .done (.returned ⟨.unit,frame 1 (complete s k v) k v⟩) := by redb_kernel_refl

theorem created (s : Image) : Returns create (openPage s) (builder 0) ⟨[placed 2 (initial s)]⟩ :=
  returned (constructor_run s)

theorem appended (s : Image) (k v : UInt8) :
    Returns append (push s k v) .unit (frame 1 (complete s k v) k v) :=
  returned (Eq.trans (Slots.run_eq (p := append) (body := body_5) rfl).symm (append_run s k v))

#print axioms encoded
#print axioms accepts_new
#print axioms accepts_append
#print axioms created
#print axioms appended

end RedbWriters.One
