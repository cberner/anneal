-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WordDecode
import WordOrder
import Anneal.MirSymExec.V2.Program.Read
import Anneal.MirSymExec.V2.Program.Reclaim
import Anneal.MirSymExec.V2.Program.Steps

/-!
# Comparing little-endian keys

The comparator borrows the first decoded value before decoding the
second one. Keep both stack slots separate from the input slices and
check both reads before freeing the two slots in reverse order.
-/

namespace WordCompare
open Spec Captured Trusted.MirAst Trusted.MirSemantics WordDecode
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

private abbrev word := MirTy.int .i64 false
private abbrev refWord := MirTy.ref .shared word
private noncomputable abbrev layout := intLayout .i64
private noncomputable abbrev push (m : MemoryState) (x : Nat) :=
  spill m word (uint64 x) layout

theorem stable {m next : MemoryState} {p : PtrVal} {n : UInt64}
    (hv : valid m p n)
    (extra : ∃ xs, next.allocations = m.allocations ++ xs) :
    valid next p n ∧
      wordSource next (key p n) = wordSource m (key p n) := by
  let ⟨xs, added⟩ := extra
  have h := sliceCheck_of_refValidInMem hv
  let ⟨_, _, _, full⟩ := sliceFromRawPartsCheck_u8_inv h
  have same (id : AllocId) (hid : p.allocId = some id) :
      findAllocation id next.allocations =
        findAllocation id m.allocations := by
    let ⟨a, find, _⟩ := full id hid
    rw [added]
    exact findAllocation_append_left_eq ⟨a, find⟩
  have raw : sliceRefRawCheck next false 1 0 p n =
      sliceRefRawCheck m false 1 0 p n := by
    unfold sliceRefRawCheck
    cases hid : p.allocId with
    | none => rfl
    | some id =>
      dsimp only
      rw [same id hid]
  refine ⟨refValidInMem_of_sliceCheck (v := key p n) ?_, ?_⟩
  · change sliceFromRawPartsCheck next false 1 0 p n = _
    unfold sliceFromRawPartsCheck
    rw [raw]
    exact h
  · dsimp only [wordSource, key]
    cases hid : p.allocId with
    | none => rfl
    | some id =>
      dsimp only [readBytes]
      rw [same id hid]

private theorem load_again {m : MemoryState} (fresh : Fresh m)
    {x : Nat} (small : x < intWidthModulus .i64) (y : Nat) :
    loadIndirectV2 (push (push m x) y) word (address m) =
      .ok (some (uint64 x)) := by
  have get : findAllocation (address m).allocId (push m x).allocations =
      some (stackAlloc m layout (stored word (uint64 x)) true) :=
    find_extend fresh _ _ _
  have same :
      findAllocation (address m).allocId (push (push m x) y).allocations =
      findAllocation (address m).allocId (push m x).allocations :=
    findAllocation_append_left_eq ⟨_, get⟩
  have eq : loadIndirectV2 (push (push m x) y) word (address m) =
      loadIndirectV2 (push m x) word (address m) := by
    unfold loadIndirectV2
    rw [show layoutOfTyV2 word = some layout from rfl]
    dsimp only [readBytes]
    rw [same]
  rw [eq]
  exact load_fresh fresh (readable_int (typed small)).1

private theorem scalar {x : Nat} (h : x < intWidthModulus .i64) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  have bits : (BitVec.ofNat 128 x).toNat = x :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))
  rw [decodeScalar_unsigned, bits]
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt h)

private theorem cmp {a b : Bytes} (ha : a.length = 8) (hb : b.length = 8)
    (hx : readNat 8 a < intWidthModulus .i64)
    (hy : readNat 8 b < intWidthModulus .i64) :
    evalBinOp .cmp (uint64 (readNat 8 a)) (uint64 (readNat 8 b)) =
      .ok (.ordering (compareWords a b)) := by
  change Except.ok (Val.ordering (cmpOrderingOfInt
    (decodeScalar ⟨.i64, false, BitVec.ofNat 128 (readNat 8 a)⟩)
    (decodeScalar ⟨.i64, false, BitVec.ofNat 128 (readNat 8 b)⟩))) = _
  rw [scalar hx, scalar hy, WordOrder.numbers ha hb]
  have lt (x y : Nat) : Int.ofNat x < Int.ofNat y ↔ x < y := Int.ofNat_lt
  simp only [cmpOrderingOfInt, decide_eq_true_eq, lt, Int.ofNat.injEq]

private theorem compare {m : MemoryState} (fresh : Fresh m)
    {a b : Bytes} (ha : a.length = 8) (hb : b.length = 8)
    (hx : readNat 8 a < intWidthModulus .i64)
    (hy : readNat 8 b < intWidthModulus .i64) :
    let m₁ := push m (readNat 8 a)
    let m₂ := push m₁ (readNat 8 b)
    execCoreCallOpWithMemOutcome m₂ (.refIntOrdCmp .i64 false)
      [(refWord, .ptr (pointer m)), (refWord, .ptr (pointer m₁))]
      .ordering = .ok (.ordering (compareWords a b)) m₂ := by
  intro m₁ m₂
  have l : loadIntRefV2 m₂ .i64 false (pointer m) =
      .ok (uint64 (readNat 8 a)) := by
    change (match loadIndirectV2 m₂ word (address m) with
      | .error k => Except.error k
      | .ok (some (.scalar v)) => .ok (Val.scalar v)
      | .ok _ => .error .undefined) = _
    unfold m₂ m₁
    rw [load_again fresh hx]
    rfl
  have r : loadIntRefV2 m₂ .i64 false (pointer m₁) =
      .ok (uint64 (readNat 8 b)) := by
    have f : Fresh m₁ := fresh_extend fresh _ _ _
    change (match loadIndirectV2 m₂ word (address m₁) with
      | .error k => Except.error k
      | .ok (some (.scalar v)) => .ok (Val.scalar v)
      | .ok _ => .error .undefined) = _
    have loaded : loadIndirectV2 m₂ word (address m₁) =
        .ok (some (uint64 (readNat 8 b))) :=
      load_fresh f (readable_int (typed hy)).1
    rw [loaded]
    rfl
  change CoreCallOutcome.ofExcept (match loadIntRefV2 m₂ .i64 false (pointer m),
      loadIntRefV2 m₂ .i64 false (pointer m₁) with
    | .error k, _ | _, .error k => Except.error k
    | .ok v, .ok w =>
      match evalBinOp .cmp v w with
      | .error k => .error k
      | .ok res => .ok (res, m₂)) = _
  rw [l, r]
  dsimp only
  rw [cmp ha hb hx hy]
  rfl

private def answer (cm : CallerMemory) : Option Bytes → Option Bytes →
    TerminalOut
  | some a, some b => .returned ⟨.ordering (compareWords a b), cm⟩
  | _, _ => .aborted cm

private noncomputable abbrev cmpProg := entryProgForBody program 6

private abbrev val (v : Val) := LocalSlot.immediate (some v)

-- Block 1, statement 6. The first u64 is on the stack, the slice
-- local used to call from_bytes is dead and the second group of
-- temporaries has been made live.
private noncomputable def middle (m : MemoryState) (cm : CallerMemory)
    (v w : Val) (x : Nat) :=
  stateV2 (frameV2 6 1 6 [
    .immediate none, val v, val w, val (.ptr (pointer m)),
    .indirect (address m), .dead, .immediate none, .immediate none,
    .immediate none, .immediate none]) cm (push m x)

-- Block 2, statement 2. Both borrows are live. The comparator
-- reborrows the second one before calling Ord::cmp.
private noncomputable def loaded (m : MemoryState) (cm : CallerMemory)
    (v w : Val) (x y : Nat) :=
  let m₁ := push m x
  stateV2 (frameV2 6 2 2 [
    .immediate none, val v, val w, val (.ptr (pointer m)),
    .indirect (address m), .dead, .immediate none,
    val (.ptr (pointer m₁)), .indirect (address m₁), .dead])
    cm (push m₁ y)

private theorem finish {cm : CallerMemory} (hc : validCallerMemory cm = true)
    (v w : Val) {a b : Bytes}
    (lenA : a.length = 8) (lenB : b.length = 8)
    (smallA : readNat 8 a < intWidthModulus .i64)
    (smallB : readNat 8 b < intWidthModulus .i64) :
    RunsV2 cmpProg (fun o => o = answer cm (some a) (some b))
      (loaded (entryMemoryWithCaller cm) cm v w (readNat 8 a)
        (readNat 8 b)) := by
  let m := entryMemoryWithCaller cm
  let x := readNat 8 a
  let m₁ := push m x
  have restored := restored_entry hc
  have prefix₁ : SpillPrefix cm m₁ :=
    restored.prefix.push word (uint64 x) layout
  let y := readNat 8 b
  let m₂ := push m₁ y
  have second := valid_spill prefix₁.fresh (readable_int (typed smallB))
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m₂)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl second rfl)
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl
    rfl rfl (compare (fresh_entry cm) lenA lenB smallA smallB) rfl) ?_
  let bs := stored word (uint64 x)
  let cs := stored word (uint64 y)
  let idle := extend m layout bs false
  -- StorageDead frees local 8, then local 4. Dead allocations still
  -- occupy their slots when redb returns control to the caller.
  have freeLast : deallocateStack m₂ (address m₁) =
      .ok (extend m₁ layout cs false) :=
    deallocate_extend prefix₁.fresh layout cs
  have freeFirst : deallocateStack (extend m₁ layout cs false) (address m) =
      .ok (extend idle layout cs false) :=
    release_first (fresh_entry cm) layout bs [stackAlloc m₁ layout cs false]
      m₂.nextAllocId m₂.exposedAllocs
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl
    freeLast) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl
    freeFirst) ?_
  refine runsV2_step rfl ?_
  have clean := (restored.extend_dead layout bs).extend_dead layout cs
  refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl) ?_
  rw [clean.extract]
  rfl

private theorem second {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {j : Option AllocId} {off' n' : UInt64}
    (hb : valid (entryMemoryWithCaller cm) ⟨j, off', .isize⟩ n')
    (v : Val) {a : Bytes} (lenA : a.length = 8)
    (smallA : readNat 8 a < intWidthModulus .i64) :
    let w := key ⟨j, off', .isize⟩ n'
    RunsV2 cmpProg (fun o => o = answer cm (some a) (wordInput cm w))
      (middle (entryMemoryWithCaller cm) cm v w (readNat 8 a)) := by
  intro w
  let m := entryMemoryWithCaller cm
  let q : PtrVal := ⟨j, off', .isize⟩
  have restored := restored_entry hc
  let x := readNat 8 a
  let m₁ := push m x
  have prefix₁ : SpillPrefix cm m₁ :=
    restored.prefix.push word (uint64 x) layout
  let ⟨hb', same⟩ := stable (next := m₁) hb ⟨_, rfl⟩
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m₁)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hb' rfl)
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_call_ok_imm (calleeBody := body_8)
    (typedArgs := [(sharedTy, w)]) (vals := [w])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Bool.and_eq_true_iff.mpr ⟨refsValidInMem_of_refValid hb', rfl⟩)
    (by cases j <;> rfl) rfl rfl rfl rfl) ?_
  refine WordDecode.run 6 ⟨[_], some ⟨8, []⟩, some 2⟩ cm m₁ q n' rfl hb'
    (input := wordInput cm w) same ?_
  cases wordInput cm w with
  | none =>
    dsimp only [After]
    rw [prefix₁.abort]
    rfl
  | some b =>
    intro lenB smallB
    refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok (typed smallB) rfl rfl)) ?_
    refine runsV2_step rfl ?_
    apply segment_sound (stop := fun _ => false) (fuel := 1)
    refine ⟨⟨prefix₁.fresh, readable_int (typed smallB)⟩, rfl, ?_⟩
    exact finish hc v w lenA lenB smallA smallB

private theorem run {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {i j : Option AllocId} {off off' n n' : UInt64}
    (ha : valid (entryMemoryWithCaller cm) ⟨i, off, .isize⟩ n)
    (hb : valid (entryMemoryWithCaller cm) ⟨j, off', .isize⟩ n') :
    let v := key ⟨i, off, .isize⟩ n
    let w := key ⟨j, off', .isize⟩ n'
    RunsV2 cmpProg (fun o => o = answer cm (wordInput cm v) (wordInput cm w))
      (enter root 6 body_6 cm (entryMemoryWithCaller cm) [v, w]) := by
  intro v w
  let m := entryMemoryWithCaller cm
  let p : PtrVal := ⟨i, off, .isize⟩
  let q : PtrVal := ⟨j, off', .isize⟩
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl ha rfl)
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_call_ok_imm (calleeBody := body_8)
    (typedArgs := [(sharedTy, v)]) (vals := [v])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Bool.and_eq_true_iff.mpr ⟨refsValidInMem_of_refValid ha, rfl⟩)
    (by cases i <;> rfl) rfl rfl rfl rfl) ?_
  refine WordDecode.run 6 ⟨[_], some ⟨4, []⟩, some 1⟩ cm m p n rfl ha
    (input := wordInput cm v) rfl ?_
  cases wordInput cm v with
  | none =>
    dsimp only [After]
    rw [extractCallerMemory_entry _ hc]
    rfl
  | some a =>
    intro lenA smallA
    refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok (typed smallA) rfl rfl)) ?_
    apply segment_sound (stop := fun _ => false) (fuel := 6)
    refine ⟨⟨fresh_entry cm, readable_int (typed smallA)⟩, rfl, ?_⟩
    exact second hc hb v lenA smallA

private theorem ref_ok {m : MemoryState} {p : PtrVal} {n : UInt64}
    (h : refsValidInMem m sharedTy (key p n) = true) : valid m p n := by
  change (match refValidInMem m .shared (.slice WordDecode.u8Ty) (key p n) with
    | .ok () => true
    | .error _ => false) = true at h
  unfold valid
  cases he : refValidInMem m .shared (.slice WordDecode.u8Ty) (key p n) with
  | ok u => cases u; rfl
  | error e => rw [he] at h; cases h

theorem slices {q : Query}
    (typed : checkArgsMatchV2 q.args [sharedTy, sharedTy] = true)
    (refs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [sharedTy, sharedTy] q.args = true) :
    ∃ i off n j off' n',
      q.args = [key ⟨i, off, .isize⟩ n, key ⟨j, off', .isize⟩ n'] ∧
      valid (entryMemoryWithCaller q.callerMem) ⟨i, off, .isize⟩ n ∧
      valid (entryMemoryWithCaller q.callerMem) ⟨j, off', .isize⟩ n' := by
  let ⟨v, w, args, a, b⟩ :=
    checkArgsMatchV2_pair_inv (t0 := sharedTy) (t1 := sharedTy) typed
  let ⟨p, n, hv, hp⟩ := checkValV2_slice_u8_inv a
  let ⟨r, n', hw, hr⟩ := checkValV2_slice_u8_inv b
  cases p
  rename_i i off pw
  cases r
  rename_i j off' rw'
  change pw = .isize at hp
  change rw' = .isize at hr
  subst pw rw' v w
  let v := key ⟨i, off, .isize⟩ n
  let w := key ⟨j, off', .isize⟩ n'
  rw [args] at refs
  change (refsValidInMem (entryMemoryWithCaller q.callerMem) sharedTy v &&
    (refsValidInMem (entryMemoryWithCaller q.callerMem) sharedTy w &&
      true)) = true at refs
  have ha := ref_ok (bool_and_left refs)
  have hb := ref_ok (bool_and_left (bool_and_right refs))
  exact ⟨_, _, _, _, _, _, args, ha, hb⟩

theorem comparator : Establishes program 6 body_6 compareWord := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨i, off, n, j, off', n', args, ha, hb⟩ :=
    slices (q := q) hq.2.1 hq.2.2.1
  let v := key ⟨i, off, .isize⟩ n
  let w := key ⟨j, off', .isize⟩ n'
  refine ⟨answer q.callerMem (wordInput q.callerMem v)
    (wordInput q.callerMem w), ?_, ?_⟩
  · unfold compareWord
    rw [args]
    rfl
  · rw [args]
    exact run hq.1 ha hb

end WordCompare
