-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderSlice
import Anneal.MirWp.ProofErgonomics
import Anneal.MirSymExec.V2.Program.Contract

namespace Header
open Spec PageInput Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

noncomputable abbrev caller := entryProgForBody program 0
abbrev ptr (id : Option AllocId) (off : UInt64) : PtrVal := ⟨id, off, .isize⟩
abbrev slot (v : Val) := LocalSlot.immediate (some v)
abbrev empty := LocalSlot.immediate none

-- The release path leaves the debug assertion's temporaries untouched.
-- Only the count conversion and the return value use locals 28 to 39.
noncomputable def atBlock (b i : Nat) (cm : CallerMemory) (v kw vw : Val)
    (temps : List LocalSlot) :=
  let ls := initLocalsLoop body_0 [v, kw, vw] 0 body_0.locals
  stateV2 (frameV2 0 b i (ls.take 28 ++ temps ++ [empty, empty, empty])) cm
    (entryMemoryWithCaller cm)

noncomputable def index (cm : CallerMemory) (v kw vw : Val) :=
  atBlock 6 12 cm v kw vw [empty, empty, empty, empty, empty, empty,
    slot v, slot (.range 2 4), .dead, .dead, .dead, .dead]

private theorem begin_read {cm : CallerMemory} {id : Option AllocId}
    {off n : UInt64} {kw vw : Val}
    (hv : valid (entryMemoryWithCaller cm) (ptr id off) n)
    {post : TerminalOut → Prop}
    (next : RunsV2 caller post (index cm (.slicePtr (ptr id off) n) kw vw)) :
    RunsV2 caller post (enter root 0 body_0 cm (entryMemoryWithCaller cm)
      [.slicePtr (ptr id off) n, kw, vw]) := by
  apply segment_sound (stop := fun _ => false) (fuel := 15)
  refine ⟨rfl, rfl, ?_⟩
  change RunsV2 caller post (atBlock 6 9 cm (.slicePtr (ptr id off) n) kw vw
    [empty, empty, empty, empty, empty, empty, empty,
      .dead, .dead, .dead, .dead, .dead])
  refine runsV2_step (evalStepV2_assign_local (cm := cm)
    (m := entryMemoryWithCaller cm) rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hv rfl)
    rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact next

private theorem abort_read {cm : CallerMemory} {id : Option AllocId}
    {off n : UInt64} (kw vw : Val) (hc : validCallerMemory cm = true)
    (hv : valid (entryMemoryWithCaller cm) (ptr id off) n)
    (small : ¬4 ≤ n.toNat) :
    RunsV2 caller (fun o => o = .aborted cm)
      (index cm (.slicePtr (ptr id off) n) kw vw) := by
  refine runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by intro h; cases h) (short hv small) rfl rfl rfl) ?_
  rw [extractCallerMemory_entry _ hc]

private theorem read_count {cm : CallerMemory} {id : Option AllocId}
    {off n : UInt64} {kw vw : Val} {sub : PtrVal} {aid : AllocId}
    {a b : UInt8} {pa pb : Option AllocId} (hw : sub.width = .isize)
    (hid : sub.allocId = some aid)
    (get : slice (entryMemoryWithCaller cm) (ptr id off) n =
      .ok (.slicePtr sub 2) (entryMemoryWithCaller cm))
    (hv : valid (entryMemoryWithCaller cm) sub 2)
    (read : readBytes (entryMemoryWithCaller cm) ⟨aid, sub.offsetBytes.toNat⟩
      2 0 = .ok [.init a pa, .init b pb]) {post : TerminalOut → Prop}
    (next : RunsV2 caller post (atBlock 10 1 cm (.slicePtr (ptr id off) n) kw vw
      [empty, slot (half (natOfLeBytes [a, b])), .dead, .dead, .dead,
        slot (.slicePtr sub 2), .dead, .dead, .dead, .dead, .dead, .dead])) :
    RunsV2 caller post (index cm (.slicePtr (ptr id off) n) kw vw) := by
  cases sub
  rename_i k addr w
  change w = .isize at hw
  subst w
  let m := entryMemoryWithCaller cm
  have checked : checkValV2 (success a b) ty_4 = true :=
    Bool.and_eq_true_iff.mpr ⟨pair_ok a b, rfl⟩
  have typed : checkValV2 (half (natOfLeBytes [a, b])) (.int .i16 false) =
      true := unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (half_small a b))
  unfold slice at get
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl get rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hv rfl)
    rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl (array_copy hv hid read)
    (writePlaceV2_immediate_ok checked rfl rfl)) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl (unpack m a b) (writePlaceV2_immediate_ok (pair_ok a b) rfl rfl)) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl (decode m a b) (writePlaceV2_immediate_ok typed rfl rfl)) ?_
  refine runsV2_step rfl ?_
  exact next

private theorem cast_count {ts : List MirTy} {ls ls' : List LocalSlot}
    {m : MemoryState} {op : Operand} {tables : List VTableDesc} {x : Nat}
    (h : x < intWidthModulus .i16)
    (read : evalOperandToSlotV2 ts ls m op =
      .ok (.int .i16 false, some (half x), ls', m)) :
    evalRvalueV2 ts ls m sizeTy (.cast .intToInt op sizeTy) tables =
      .ok (word x, ls', m) := by
  have z : x < intWidthModulus .isize :=
    Nat.lt_of_lt_of_le h (by decide)
  dsimp only [evalRvalueV2]
  rw [read]
  dsimp only [evalIntToIntCast, intLikeBits, half, sizeTy]
  rw [truncateBits_ofNat_of_lt .i16 h,
    toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 .i16))]
  change Except.ok (Val.scalar ⟨.isize, false,
    truncateBits .isize (BitVec.ofNat 128 x)⟩, ls', m) = _
  rw [truncateBits_ofNat_of_lt .isize z]
  rfl

abbrev widthTy := MirTy.option sizeTy

private theorem plain_width {v : Val} (h : checkValV2 v widthTy = true)
    (m : MemoryState) : refsValidInMem m widthTy v = true ∧
    refAllocIds widthTy v = [] ∧ refAccessSpans widthTy v = [] := by
  cases checkValV2_option_iff.mp h with
  | inl e => cases e; exact ⟨rfl, rfl, rfl⟩
  | inr someValue =>
    let ⟨val, e, ok⟩ := someValue
    let ⟨_, he, _⟩ := unsigned_inv ok
    rw [e, he]
    exact ⟨rfl, rfl, rfl⟩

noncomputable def atReturn (cm : CallerMemory) (v kw vw : Val) (x : Nat) :=
  let ls := initLocalsLoop body_0 [v, kw, vw] 0 body_0.locals
  stateV2 (frameV2 0 10 18 (slot (.tuple [v, kw, vw, word x]) ::
    ((ls.drop 1).take 27 ++ List.replicate 12 .dead ++ [empty, empty, empty])))
      cm (entryMemoryWithCaller cm)

private theorem finish {cm : CallerMemory} {id : Option AllocId}
    {off n : UInt64} {kw vw : Val} {x : Nat} (sub : PtrVal)
    (hc : validCallerMemory cm = true)
    (hv : valid (entryMemoryWithCaller cm) (ptr id off) n)
    (hk : checkValV2 kw widthTy = true) (hw : checkValV2 vw widthTy = true)
    (h : x < intWidthModulus .i16) :
    let v := Val.slicePtr (ptr id off) n
    RunsV2 caller (fun o => o = opened cm v kw vw x) (atBlock 10 1 cm v kw vw
      [empty, slot (half x), .dead, .dead, .dead, slot (.slicePtr sub 2),
        .dead, .dead, .dead, .dead, .dead, .dead]) := by
  intro v
  let m := entryMemoryWithCaller cm
  have tx : checkValV2 (word x) sizeTy = true :=
    unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.lt_of_lt_of_le h (by decide)))
  have checked : checkValV2List [v, kw, vw, word x]
      [pageTy, widthTy, widthTy, sizeTy] = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
      ⟨hk, Bool.and_eq_true_iff.mpr
        ⟨hw, Bool.and_eq_true_iff.mpr ⟨tx, rfl⟩⟩⟩⟩
  have ok : checkValV2 (.tuple [v, kw, vw, word x]) ty_1 = true :=
    checkValV2_struct_iff.mpr ⟨_, rfl, checked⟩
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m)
    rfl rfl rfl rfl (cast_count h rfl)
    (writePlaceDestV2_immediate_ok tx rfl rfl) rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hv rfl)
    rfl rfl) ?_
  apply segment_sound (stop := fun _ => false) (fuel := 12)
  refine ⟨hk, hw, tx, checked, ok, ?_⟩
  change RunsV2 caller (fun o => o = opened cm v kw vw x)
    (atReturn cm v kw vw x)
  let ⟨rk, ak, sk⟩ := plain_width hk m
  let ⟨rv, aw, sw⟩ := plain_width hw m
  have stayed := refsStayInCallerMem_of_refValid hv
  have good := refsValidInMem_of_refValid hv
  refine runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl
    rfl rfl rfl rfl ?_ ?_ ?_ rfl rfl) rfl
  · unfold refsStayInCallerMem
    change ((refAllocIds pageTy v ++ (refAllocIds widthTy kw ++
      (refAllocIds widthTy vw ++ []))).all _) = true
    rw [ak, aw]
    cases id <;> exact stayed
  · change (refsValidInMem m pageTy v && (refsValidInMem m widthTy kw &&
      (refsValidInMem m widthTy vw && true))) = true
    rw [rk, rv]
    exact Bool.and_eq_true_iff.mpr ⟨good, rfl⟩
  · change spansPairwiseDisjoint (refAccessSpans pageTy v ++
      (refAccessSpans widthTy kw ++ (refAccessSpans widthTy vw ++ []))) = true
    rw [sk, sw]
    cases id <;> rfl

private theorem ref_ok {m : MemoryState} {p : PtrVal} {n : UInt64}
    (h : refsValidInMem m pageTy (.slicePtr p n) = true) : valid m p n := by
  change (match refValidInMem m .shared (.slice byteTy) (.slicePtr p n) with
    | .ok () => true
    | .error _ => false) = true at h
  unfold valid
  cases he : refValidInMem m .shared (.slice byteTy) (.slicePtr p n) with
  | ok u => cases u; rfl
  | error e => rw [he] at h; cases h

private theorem arguments {q : Query} (hq : ValidEntryArgsV2 body_0 q) :
    ∃ id off n kw vw, q.args = [.slicePtr (ptr id off) n, kw, vw] ∧
      valid (entryMemoryWithCaller q.callerMem) (ptr id off) n ∧
      checkValV2 kw widthTy = true ∧ checkValV2 vw widthTy = true := by
  have args : checkArgsMatchV2 q.args [pageTy, widthTy, widthTy] = true :=
    hq.2.1
  have refs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [pageTy, widthTy, widthTy] q.args = true := hq.2.2.1
  let ⟨v, rest, eq, ty, tail⟩ := checkArgsMatchV2_cons_iff.mp args
  let ⟨kw, vw, pair, hk, hw⟩ := checkArgsMatchV2_pair_inv tail
  let ⟨p, n, hv, hp⟩ := checkValV2_slice_u8_inv ty
  cases p
  rename_i id off w
  change w = .isize at hp
  subst w v
  rw [eq, pair] at refs
  exact ⟨id, off, n, kw, vw, by rw [eq, pair],
    ref_ok (bool_and_left refs), hk, hw⟩

theorem constructor : Establishes program 0 body_0 openLeaf := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨id, off, n, kw, vw, args, hv, hk, hw⟩ := arguments hq
  by_cases room : 4 ≤ n.toNat
  · let ⟨sub, aid, xs, a, b, pa, pb, width, alloc, get, ok, page, count,
        bytes⟩ := count_slice hq.1 hv room
    refine ⟨opened q.callerMem (.slicePtr (ptr id off) n) kw vw
      (natOfLeBytes [a, b]), ?_, ?_⟩
    · unfold openLeaf
      rw [args]
      dsimp only
      rw [ite_eq_left room, page]
      dsimp only [Option.map]
      rw [count]
    rw [args]
    exact begin_read hv (read_count width alloc get ok bytes
      (finish sub hq.1 hv hk hw (half_small a b)))
  · refine ⟨.aborted q.callerMem, ?_, ?_⟩
    · unfold openLeaf
      rw [args]
      dsimp only
      rw [ite_eq_right room]
    rw [args]
    exact begin_read hv (abort_read kw vw hq.1 hv room)

end Header
