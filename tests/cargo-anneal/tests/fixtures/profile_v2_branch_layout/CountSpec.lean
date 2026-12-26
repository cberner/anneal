-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec
import ReadMir

namespace Count
open Trusted.MirAst Trusted.MirSemantics Spec

-- The usize field in the returned LeafAccessor occupies bytes 48 to 55
-- of the in-memory Rust record. These are separate from the u16 in the
-- serialized leaf. Integers supplied to Tree Borrows carry no provenance.
def Clean (cm : CallerMemory) (p : PtrVal) : Prop :=
  ∀ id a, p.allocId = some id → findAllocation id cm.allocations = some a →
    tbBytesHaveNoProv ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) = true

def Cached (cm : CallerMemory) (p : PtrVal) (count : Nat) : Prop :=
  ∃ id a xs, p.allocId = some id ∧ findAllocation id cm.allocations = some a ∧
    initBytes? ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) = some xs ∧
    xs.length = 8 ∧ count = readNat 8 (xs.map UInt8.toBitVec)

def ReadCount (prog : Program) (info : TbProgramMeta)
    (q : Query) (count : Nat) : Prop :=
  let ep := entryProgForBody prog 3
  WellFormedTbWith ep info q ∧ ¬ DivergesTbWith ep info q ∧
    BehaviorTbWith ep info q (.returned ⟨word count, q.callerMem⟩) ∧
    ∀ out, BehaviorTbWith ep info q out →
      out = .returned ⟨word count, q.callerMem⟩

-- A separate Tree Borrows capture supplies the body that reads through
-- the reference to the accessor. Its contract is conditional on Clean.
def CountLaw (prog : Program) (info : TbProgramMeta) : Prop :=
  ∀ b q p, Trusted.MirSemantics.getElem? prog.bodies 3 = some b →
    ValidEntryArgsTb b q → q.args = [.ptr p] → Clean q.callerMem p →
      ∃ count, Cached q.callerMem p count ∧ count < 18446744073709551616 ∧
        ReadCount prog info q count

def Accessor : Prop :=
  let prog := ReadMir.program
  Trusted.MirSemantics.getElem? prog.bodies 3 = some ReadMir.body_3 ∧
    ReadMir.body_3.identity =
      "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::num_pairs" ∧
    BodyStaticAdmittedTb prog ReadMir.body_3 = true ∧
    CountLaw prog ReadMir.tbProgramMeta

-- Materialize the constructor result in a fresh allocation. Keep the
-- backing slice at allocation 1, where the constructor borrowed it.
def ptr : PtrVal := ⟨some 2, 0, .isize⟩

def receiver (xs : Bytes) (bs : List AllocByte) : Query :=
  ⟨[.ptr ptr], ⟨⟨2, 3, .shared, bs, true⟩ ::
    (PageInput.supplied .shared xs).allocations⟩⟩

end Count
