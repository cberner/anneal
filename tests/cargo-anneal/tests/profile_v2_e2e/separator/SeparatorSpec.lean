-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import ByteMir

namespace Separator
open Spec Trusted.MirAst Trusted.MirSemantics

-- Run checks_pinned_redb_byte_separator in the profile_v2_e2e test binary
-- with ANNEAL_TEST_REDB pointing to cberner/redb at
-- c64caaa41b960e0daa5bb3e06e91f88387c39dda. Use the nightly-2026-05-31
-- x86_64-unknown-linux-gnu toolchain and Lean 4.35.0. All captures use
-- no_std, overflow checks and panic abort, with debug assertions off.
-- The test checks the source digest and executes branch_separator::<&[u8]>
-- in Profile v2. It also captures the same specialization under experimental
-- Tree Borrows, checks equality with ByteMir and runs
-- cargo anneal verify for Separator.verify. The receipt's selected roots
-- are the Profile v2 unit. Its spec closure includes the byte program and
-- metadata. The byte claim covers the call from the wrapper, including
-- the predicate, with no claim about unrelated calls into these bodies.

-- Plain byte slices of a valid caller. Only the two visible spans have to
-- be free of symbolic pointers. Shared slices may overlap, and an empty
-- slice may dangle. Neither key needs a page-store contract.
def Input (cm : CallerMemory) (p : PtrVal) (n : UInt64) (xs : List UInt8) : Prop :=
  let m := entryMemoryWithCaller cm
  checkValV2 (.slicePtr p n) (.ref .shared (.slice (.int .i8 false))) = true ∧
  refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr p n) = .ok () ∧
  n.toNat = xs.length ∧
  ∀ id a, p.allocId = some id → findAllocation id m.allocations = some a →
    (a.bytes.drop p.offsetBytes.toNat).take n.toNat =
      xs.map (fun x => .init x none)

-- The caller can route every key in either group of children using this
-- separator. In a merge, it can join the two existing partitions with it.
def Routes (a b k : Bytes) : Prop :=
  (a = k ∨ compareBytes a k = .less) ∧ compareBytes k b = .less ∧
  k.length ≤ a.length ∧
  ∀ c l r ks js, Partition (byteKeys c) l ks → Partition (byteKeys c) r js →
    live l →
    (∀ x, x ∈ contents l → x.1 = a ∨ compareBytes x.1 a = .less) →
    (∀ y, y ∈ contents r → b = y.1 ∨ compareBytes b y.1 = .less) →
    divides (byteKeys c) l k r ∧
    Partition (byteKeys c) (l ++ r) (ks ++ (k :: js))

-- The branch stores the right prefix only when it saves space. Preserve
-- the complete pointer (including allocation and offset) in either case.
def borrow (p : PtrVal) (n : UInt64) (q : PtrVal) (k : Bytes) : Val :=
  if k.length < n.toNat then .slicePtr q (UInt64.ofNat k.length)
  else .slicePtr p n

def Exact (p : Program) (tb : TbProgramMeta) (arg : Query) (v : Val) : Prop :=
  WellFormedTbWith p tb arg ∧ ¬ DivergesTbWith p tb arg ∧
    ∀ out, BehaviorTbWith p tb arg out ↔
      out = .returned ⟨.adtVal 0 (.tuple [v]), arg.callerMem⟩

def Law (p : Program) (tb : TbProgramMeta) : Prop :=
  p.mirProfileVersion = 3 ∧ p.pointerWidthBits = 64 ∧
  p.bodies.all (MirBodyAdmittedTb p) = true ∧
  p.bodies.all (fun b => !b.isExternal) = true ∧
  ∃ root method, p.bodies[0]? = some root ∧ p.bodies[3]? = some method ∧
    root.identity =
      "rust-path-v1::tree_store::btree_base::branch_separator::<&[u8]>" ∧
    method.identity = "rust-path-v1::<&[u8] as types::Key>::separator" ∧
    ∀ cm l n r m xs ys, validCallerMemory cm = true →
      Input cm l n xs → Input cm r m ys →
      let a := xs.map UInt8.toBitVec
      let b := ys.map UInt8.toBitVec
      let k := byteSeparator none a b
      let v := borrow l n r k
      let arg : Query := ⟨[.slicePtr l n, .slicePtr r m], cm⟩
      compareBytes a b = .less →
      ValidEntryArgsTb root arg ∧ Exact (entryProgForBody p 0) tb arg v ∧
      Reads cm v k ∧ Routes a b k

-- The primary selection includes the fixed-width separator. The byte
-- specialization uses Tree Borrows for the general callback proof.
-- Capture it from the same source tree and include that program in the
-- audited specification so the receipt binds both specializations.
noncomputable def specs : SpecsV2 :=
  { Spec.specs with property := fun p =>
      Spec.specs.property p ∧ Law ByteMir.program ByteMir.tbProgramMeta }

end Separator
