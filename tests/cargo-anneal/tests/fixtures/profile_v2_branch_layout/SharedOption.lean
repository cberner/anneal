-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TbSteps
import CountRoots
import SharedHeap

namespace SharedOption
open SharedHeap Trusted.MirAst Trusted.MirSemantics

variable {s : StateTb} {x y : Loans} {id size t len : Nat} {p : PtrVal}

/-- Entry protects the full shared receiver. Pass `none` for a thin
pointer or `some n` for a slice of `n` elements. -/
theorem beginCall (rules : Rules) (tm : TbTypeMeta) (pt : MirTy)
    (count : Option UInt64) (valid : Valid s.mem x)
    (found : Found s.mem id size) (known : x.known id t)
    (alloc : p.allocId = some id)
    (bytes : tbPointeeSize pt (count.map UInt64.toNat) none = some len)
    (bound : p.offsetBytes.toNat + len ≤ size) :
    ∃ y, tbBeginTransientSliceCall tm {} (x.apply s) (.ref .shared pt)
        (count.elim (.ptr p) (Val.slicePtr p)) (TbTrace.tag t) [] =
        .ok (x.frame, y.apply s, TbTrace.tag x.next) ∧
      Valid s.mem y ∧ Active x y id := by
  let ⟨tree, y, start, borrow, frame, next, validY, active⟩ :=
    rules.beginCall s.mem x valid id size found t p.offsetBytes.toNat len
      tm.implicitWrites known bound
  refine ⟨y, ?_, validY, active⟩
  -- Reduce just the two receiver shapes. Unfolding the recursive reborrow
  -- in the simplifier would also pull in the aggregate cases.
  have retag (st : StateTb) :
      tbReborrowVal st (some x.frame) .fnEntry tm.implicitWrites
          (.ref .shared pt) (count.elim (.ptr p) (Val.slicePtr p))
          (TbTrace.tag t) {} none =
        match tbPointeeSize pt (count.map UInt64.toNat) none with
        | none => .error .unsupported
        | some k => tbReborrowOnePtr st (some x.frame) .fnEntry
            tm.implicitWrites .shared false p (TbTrace.tag t) {} k := by
    cases count <;> rfl
  simp only [tbBeginTransientSliceCall, Loans.apply, start, retag, bytes,
    tbReborrowOnePtr, alloc, tbExtractPtrTag?, borrow, Nat.beq_refl, ite_true,
    frame, next]

/-- Integer reads check provenance only on the bytes the decoder consumes. -/
theorem readIntegerBytes (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (known : x.known id t)
    (alloc : p.allocId = some id) (bound : p.offsetBytes.toNat + len ≤ size)
    (noProv : ∀ a, findAllocation id s.mem.allocations = some a →
      tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take len) = true) :
    ∃ y, tbReadIntegerBytes (x.apply s) p (TbTrace.tag t) len =
        .ok (y.apply s) ∧
      Valid s.mem y ∧ Extends x y := by
  let ⟨y, read, frame, next, validY, extendsY⟩ :=
    rules.read s.mem x valid id size found t p.offsetBytes.toNat len known bound
  let ⟨a, lookup, _, _⟩ := found
  have hit : findAllocation id s.mem.allocations = some a :=
    (CountRoots.miriFindAllocation_eq id _).symm.trans lookup
  refine ⟨y, ?_, validY, extendsY⟩
  simp only [tbReadIntegerBytes, tbAccessMem, Loans.apply, alloc,
    tbExtractPtrTag?, read, hit, noProv a hit, ite_true, frame, next]

/-- Releasing the protector preserves all known tags, including those
acquired during the call. -/
theorem endCall (rules : Rules) (valid : Valid s.mem x)
    (validY : Valid s.mem y) (found : Found s.mem id size)
    (active : Active x y id) (v : Val) (tag : TbTagVal) :
    ∃ z, tbEndTransientSliceCall x.frame (.ok v s.mem, tag, y.apply s) =
        (.ok v s.mem, tag, z.apply s) ∧
      Valid s.mem z ∧ Extends x z ∧ Includes y z := by
  let ⟨z, exit, frame, next, validZ, extendsZ, keep⟩ :=
    rules.exitCall s.mem x y valid validY id size found active
  refine ⟨z, ?_, validZ, extendsZ, keep⟩
  simp only [tbEndTransientSliceCall, Loans.apply, exit, frame, next]

/-- The receiver loan covers all 16 bytes of `Option<usize>`. Tree Borrows
checks the read of the 8-byte discriminant. The memory semantics supplies
both the result and the unchanged memory. -/
theorem optionIsNone (rules : Rules) (s : StateTb) (x : Loans)
    (valid : Valid s.mem x) (id size t : Nat) (found : Found s.mem id size)
    (known : x.known id t) (p : PtrVal) (alloc : p.allocId = some id)
    (bound : p.offsetBytes.toNat + 16 ≤ size) (tm : TbTypeMeta)
    (dst : Nat) (answer : Bool)
    (noProv : ∀ a, findAllocation id s.mem.allocations = some a →
      tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take 8) = true)
    (outcome : execCoreCallOpWithMemOutcome s.mem
        (.optionIsNone (.int .isize false))
        [(.ref .shared (.option (.int .isize false)), .ptr p)] .bool =
      .ok (.bool answer) s.mem) :
    ∃ y, execCoreCallTb tm dst {} (x.apply s)
        (.optionIsNone (.int .isize false))
        [(.ref .shared (.option (.int .isize false)), .ptr p)] [TbTrace.tag t]
        .bool [] = (.ok (.bool answer) s.mem, .none, y.apply s) ∧
      Valid s.mem y ∧ Extends x y := by
  let ⟨y, start, validY, active⟩ := beginCall rules tm
    (.option (.int .isize false)) none valid found known alloc rfl bound
  have fits : p.offsetBytes.toNat + 8 ≤ size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) bound
  let ⟨z, read, validZ, more⟩ :=
    readIntegerBytes rules validY found active.tagged alloc fits noProv
  let ⟨w, finish, validW, kept, _⟩ :=
    endCall rules valid validZ found (active.extend more) (.bool answer) .none
  refine ⟨w, ?_, validW, kept⟩
  dsimp only [Option.elim] at start
  dsimp only [execCoreCallTb]
  let ty := MirTy.option (.int .isize false)
  rw [show layoutOfTyV2 ty = some ⟨16, 3⟩ from rfl, start]
  dsimp only
  rw [Anneal.MirWp.ite_bool_false (b := Nat.beq 16 0) rfl,
    Anneal.MirWp.ite_bool_true (b := MirTy.beq ty ty ||
      MirTy.beq ty (.option (.vec (.int .i8 false)))) rfl,
    show IntWidth.isize.byteSize = 8 from rfl, read]
  dsimp only
  rw [show (z.apply s).mem = s.mem from rfl, outcome]
  exact finish

end SharedOption
