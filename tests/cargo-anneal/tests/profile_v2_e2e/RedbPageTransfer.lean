-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbTb

/-!
These selected methods move one page into or out of a wrapper. Check
the page number, the allocation id and length of the handle, the other
fields, and all caller bytes. Also inspect the provenance tag just
before return, after any projected move through temporary stack memory.
-/

namespace RedbPageTransfer

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def page (n : UInt64) : Val :=
  .tuple [.tuple [.slicePtr (ptr 2) n], .tuple [.scalar ⟨.i32, false, 5⟩,
    .scalar ⟨.i32, false, 17⟩, .scalar ⟨.i8, false, 2⟩]]

private noncomputable def query (pack branch : Bool) : Query :=
  let bytes := if branch then [] else List.replicate 8 (AllocByte.init 42 none)
  let count := encode (.int .isize false) (usizeScalarVal 2)
  let weak := encode (.int .isize false) (usizeScalarVal 1)
  let args :=
    if branch then [page 0, usizeScalarVal 13]
    else [page 8, .range 2 4, .range 4 8]
  let markers := if branch then [] else [Val.unit, .unit]
  { args := if pack then args else [.tuple (args ++ markers)]
    callerMem := ⟨[⟨2, 3, .mut, count ++ weak ++ bytes, true⟩]⟩ }

private noncomputable def pageOk (n : UInt64) : Val → Bool
  | .tuple [.tuple [.slicePtr p len], .tuple [.scalar ⟨.i32, false, r⟩,
      .scalar ⟨.i32, false, i⟩, .scalar ⟨.i8, false, o⟩]] =>
    p.allocId == some 2 && p.offsetBytes == 0 && IntWidth.beq p.width .isize &&
      len == n && Nat.beq r.toNat 5 && Nat.beq i.toNat 17 && Nat.beq o.toNat 2
  | _ => false

private noncomputable def valueOk (pack branch : Bool) : Val → Bool
  | .tuple [p, .scalar ⟨.isize, false, i⟩] =>
    branch && pageOk 0 p && Nat.beq i.toNat 13
  | .tuple (p :: .range a b :: .range c d :: rest) =>
    !branch && pageOk 8 p && a == 2 && b == 4 && c == 4 && d == 8 &&
      match rest with
      | [.unit, .unit] => pack
      | [] => !pack
      | _ => false
  | _ => false

private noncomputable def tagsOk (id : Nat) (q : Query) : Bool :=
  match Trusted.MirSemantics.getElem? program.bodies id with
  | some body =>
    match body.basicBlocks with
    | [bb] =>
      match run id q bb.statements.length with
      | .step st =>
        match st.frames with
        | [frame] =>
          match frame.localTags with
          | .seq (.seq (.seq [.ptrTag (some tag)] :: _) :: _) :: _ =>
            tbLookupRootTag 2 st.allocRootTags == some tag
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

private noncomputable def check (id : Nat) (pack branch : Bool) : Bool :=
  let q := query pack branch
  match run id q 25 with
  | .done (.returned ⟨v, mem⟩) =>
    valueOk pack branch v && sameAllocations mem.allocations q.callerMem.allocations &&
      tagsOk id q
  | _ => false

-- Branch::new
example : ValidEntryArgsTb body_0 (query true true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 0 true true = true := by decide +kernel

-- Branch::into_parts
example : ValidEntryArgsTb body_1 (query false true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 1 false true = true := by decide +kernel

-- EntryGuard::<&[u8], &[u8]>::into_raw
example : ValidEntryArgsTb body_2 (query false false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 2 false false = true := by decide +kernel

-- EntryGuard::<u64, u64>::into_raw
example : ValidEntryArgsTb body_3 (query false false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 3 false false = true := by decide +kernel

-- EntryGuard::<&[u8], &[u8]>::new
example : ValidEntryArgsTb body_4 (query true false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 4 true false = true := by decide +kernel

-- EntryGuard::<u64, u64>::new
example : ValidEntryArgsTb body_5 (query true false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 5 true false = true := by decide +kernel

end RedbPageTransfer
