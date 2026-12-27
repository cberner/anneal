-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.CollectionContracts
import CollectionContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.CollectionContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `btree_set_elem_type`: a `BTreeSet<i8>` is no `BTreeSet<u8>`. -/
theorem refute_btree_set_elem_type :
    isBTreeSetTyV2 ccU8Ty (ccSetTy (.int .i8 true)) = false :=
  rfl

/-- Guard `btree_set_layout`: the elements must be at offset `0` of the set,
where the contracts read them. -/
theorem refute_btree_set_layout :
    isBTreeSetTyV2 ccU8Ty (.struct_ ⟨5, 32, 3, [8]⟩ [.vec ccU8Ty]) = false :=
  rfl

/-- Guard `btree_set_contains_absent`: `{2, 5}` does not contain `3`. -/
theorem refute_btree_set_contains_absent :
    ccContains 3 = .ok (.bool false) (ccMem 3) :=
  rfl

/-- Guard `btree_set_contains_scans`: `{2, 5}` contains its last element. -/
theorem refute_btree_set_contains_scans :
    ccContains 5 = .ok (.bool true) (ccMem 5) :=
  rfl

/-- Guard `btree_set_insert_sorted`: a new element goes before the first
greater one. -/
theorem refute_btree_set_insert_sorted :
    ccInsert 3 = some (.bool true, .ok [ccU8 2, ccU8 3, ccU8 5]) :=
  rfl

/-- Guard `btree_set_insert_index`: an element greater than all others goes
last. -/
theorem refute_btree_set_insert_index :
    ccInsert 9 = some (.bool true, .ok [ccU8 2, ccU8 5, ccU8 9]) :=
  rfl

/-- Guard `btree_set_insert_present`: inserting an element that the set already
has returns `false` and changes nothing. -/
theorem refute_btree_set_insert_present :
    ccInsert 5 = some (.bool false, .ok [ccU8 2, ccU8 5]) :=
  rfl

/-- Guard `btree_set_insert_unique_receiver`: a `&mut BTreeSet` in read-only
memory is `.undefined`, even when the set does not change. -/
theorem refute_btree_set_insert_unique_receiver :
    execBTreeSetOpOutcome
        { nextAllocId := 4,
          allocations := [{ ccHandle 1 2 4 2 with mutability := .shared },
            ccBuf 2 [ccB 2, ccB 5, .uninit, .uninit]] } (.insert ccU8Ty)
        [(.ref .mut (ccSetTy ccU8Ty), .ptr (ccPtr 1)), (ccU8Ty, ccU8 5)]
        .bool = .fault .undefined :=
  rfl

/-- Set `{[7]}` of `Vec<u8>`s in allocation `1`, whose element (allocation `2`)
owns the byte `7` in allocation `3`. Allocation `4` holds another `7`. -/
noncomputable def crNestedMem : MemoryState :=
  { nextAllocId := 5,
    allocations := [ccHandle 1 2 1 1, ccHandle 2 3 1 1, ccBuf 3 [ccB 7],
      ccBuf 4 [ccB 7]] }

/-- Guard `btree_set_insert_drops_present`: and it drops the rejected value,
which frees its buffer (allocation `4`). -/
theorem refute_btree_set_insert_drops_present :
    (match execBTreeSetOpOutcome crNestedMem (.insert (.vec ccU8Ty))
        [(.ref .mut (ccSetTy (.vec ccU8Ty)), .ptr (ccPtr 1)),
          (.vec ccU8Ty, .vec (ccPtr 4) 1 1)] .bool with
     | .ok v m =>
       match findAllocation 4 m.allocations with
       | some a => some (v, a.live)
       | none => none
     | _ => none) = some (.bool false, false) :=
  rfl

/-- Guard `btree_set_pointer_width`: with 32-bit pointers a set can be too large
for its representation, so no operation has a contract there. -/
theorem refute_btree_set_pointer_width :
    @execBTreeSetOpOutcome littleEndian arm32Layout (ccMem 0) (.new ccU8Ty) []
      (ccSetTy ccU8Ty) = .fault .unsupported :=
  rfl

/-- Guard `btree_set_new_type`: `.new elem` writes only a `BTreeSet<elem>`. -/
theorem refute_btree_set_new_type :
    execBTreeSetOpOutcome (ccMem 0) (.new ccU8Ty) [] (.vec ccU8Ty) =
      .fault .unsupported :=
  rfl

/-- Guard `btree_set_len_type`: `.len elem` refuses a set of another element
type. -/
theorem refute_btree_set_len_type :
    execBTreeSetOpOutcome (ccMem 0) (.len ccU8Ty)
      [(.ref .shared (ccSetTy (.int .i8 true)), .ptr (ccPtr 1))]
      (.int .isize false) = .fault .unsupported :=
  rfl

/-- Guard `btree_set_contains_set_type`: `.contains elem` refuses a set of
another element type. -/
theorem refute_btree_set_contains_set_type :
    execBTreeSetOpOutcome (ccMem 2) (.contains ccU8Ty)
      [(.ref .shared (ccSetTy (.int .i8 true)), .ptr (ccPtr 1)),
        (.ref .shared ccU8Ty, .ptr (ccPtr 3))] .bool = .fault .unsupported :=
  rfl

/-- Guard `btree_set_contains_value_type`: `.contains elem` refuses a reference
to a value of another type. -/
theorem refute_btree_set_contains_value_type :
    execBTreeSetOpOutcome (ccMem 2) (.contains ccU8Ty)
      [(.ref .shared (ccSetTy ccU8Ty), .ptr (ccPtr 1)),
        (.ref .shared (.int .i8 true), .ptr (ccPtr 3))] .bool =
      .fault .unsupported :=
  rfl

/-- Guard `btree_set_insert_set_type`: `.insert elem` refuses a set of another
element type. -/
theorem refute_btree_set_insert_set_type :
    execBTreeSetOpOutcome (ccMem 0) (.insert ccU8Ty)
      [(.ref .mut (ccSetTy (.int .i8 true)), .ptr (ccPtr 1)),
        (ccU8Ty, ccU8 3)] .bool = .fault .unsupported :=
  rfl

/-- Guard `btree_set_insert_value_type`: `.insert elem` refuses a value of
another type. -/
theorem refute_btree_set_insert_value_type :
    execBTreeSetOpOutcome (ccMem 0) (.insert ccU8Ty)
      [(.ref .mut (ccSetTy ccU8Ty), .ptr (ccPtr 1)),
        (.int .i8 true, ccU8 3)] .bool = .fault .unsupported :=
  rfl

end GuardMutation
