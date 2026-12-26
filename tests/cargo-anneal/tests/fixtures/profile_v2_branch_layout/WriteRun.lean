-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteTag
import WriteCopy

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Captured
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

noncomputable abbrev caller := entryProgForBody program 0
abbrev slot (v : Val) := LocalSlot.immediate (some v)
abbrev empty := LocalSlot.immediate none

structure Args where
  id : Option AllocId
  off : UInt64
  n : UInt64
  count : BitVec 128
  kw : Val
  vw : Val
  budget : Val

abbrev Args.ptr (a : Args) : PtrVal := ⟨a.id, a.off, .isize⟩
abbrev Args.page (a : Args) := Val.slicePtr a.ptr a.n
abbrev Args.num (a : Args) := unsigned .isize a.count
abbrev Args.field (a : Args) := Val.slicePtr (countPtr a.ptr) 2

-- Both constructors use the same checked tag store and u16 copy.
-- The branch constructor has a leading assertion, two fewer arguments
-- and four extra assertion temporaries. These constants locate the
-- common instructions in each independently captured body.
abbrev branchBuilder := Nat.beq body_0.argumentCount 3
abbrev tag : BitVec 8 := if branchBuilder then 2 else 1
abbrev block := if branchBuilder then 3 else 1
abbrev retTemps := if branchBuilder then 3 else 5
abbrev firstBlock := if branchBuilder then 1 else 0
abbrev firstIndex := if branchBuilder then 6 else 2

def head (a : Args) : List LocalSlot :=
  if branchBuilder then
    [empty, slot a.page, slot a.num, slot a.kw, .dead, .dead, .dead, .dead]
  else [empty, slot a.page, slot a.num, slot a.kw, slot a.vw, slot a.budget]

noncomputable def beginWrite (cm : CallerMemory) (a : Args) : State :=
  stateV2 (frameV2 0 firstBlock firstIndex (head a ++
    [slot (word 0), empty, empty, empty] ++ List.replicate (12 + retTemps) .dead))
    cm (entryMemoryWithCaller cm)

noncomputable def checked (cm : CallerMemory) (a : Args) (ok : Bool) : State :=
  stateV2 (frameV2 0 firstBlock (firstIndex + 3) (head a ++
    [slot (word 0), empty, slot (word a.n.toNat), slot (.bool ok)] ++
    List.replicate (12 + retTemps) .dead)) cm (entryMemoryWithCaller cm)

private theorem metadata {ts : List MirTy} {ls ls' : List LocalSlot}
    {m : MemoryState} {p : PtrVal} {n : UInt64} {op : Operand}
    {vt : List VTableDesc}
    (get : evalOperandToSlotV2 ts ls m op =
      .ok (.rawPtr .shared (.slice byteTy), some (.slicePtr p n), ls', m)) :
    evalRvalueV2 ts ls m sizeTy (.unaryOp .ptrMetadata op) vt =
      .ok (word n.toNat, ls', m) := by
  dsimp only [evalRvalueV2]
  rw [get]
  dsimp only
  rw [truncateBits_ofNat_of_lt .isize n.toNat_lt]
  rfl

private theorem has_room {ts : List MirTy} {ls : List LocalSlot}
    {m : MemoryState} {a b : Operand} {n : UInt64} {ok : Bool}
    {vt : List VTableDesc}
    (test : decide (0 < n.toNat) = ok)
    (left : evalPrimitiveOperandV2 ts ls m a = .ok (word 0, ls, m))
    (right : evalPrimitiveOperandV2 ts ls m b = .ok (word n.toNat, ls, m)) :
    evalRvalueV2 ts ls m .bool (.binaryOp .lt a b) vt =
      .ok (.bool ok, ls, m) := by
  have num := toNat_bvOfNat_128 (Nat.lt_of_lt_of_le n.toNat_lt
    (intWidthModulus_le_2_128 .isize))
  have eq : evalBinOp .lt (word 0) (word n.toNat) = .ok (.bool ok) := by
    rw [show word 0 = unsigned .isize 0 from rfl,
      show word n.toNat = unsigned .isize (BitVec.ofNat 128 n.toNat) from rfl,
      lt_unsigned (by decide) (by rw [num]; exact n.toNat_lt), num,
      show (0 : BitVec 128).toNat = 0 from rfl, test]
  dsimp only [evalRvalueV2]
  rw [left]
  dsimp only
  rw [right]
  dsimp only
  rw [eq]

theorem length_check {cm : CallerMemory} {a : Args} {ok : Bool}
    {post : TerminalOut → Prop}
    (hv : valid (heap cm cm) a.ptr a.n)
    (test : decide (0 < a.n.toNat) = ok)
    (next : RunsV2 caller post (checked cm a ok)) :
    RunsV2 caller post (beginWrite cm a) := by
  have typed : checkValV2 (word a.n.toNat) sizeTy = true :=
    unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.n.toNat_lt)
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := heap cm cm)
    rfl rfl rfl rfl (address_of hv rfl rfl) rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := heap cm cm)
    rfl rfl rfl rfl (metadata (p := a.ptr) (n := a.n) rfl)
    (writePlaceDestV2_immediate_ok typed rfl rfl) rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := heap cm cm)
    rfl rfl rfl rfl (has_room test rfl rfl) rfl rfl) ?_
  exact next

theorem no_space {cm : CallerMemory} {a : Args} (hc : validCallerMemory cm = true)
    (hv : valid (heap cm cm) a.ptr a.n) (zero : a.n.toNat = 0) :
    RunsV2 caller (fun out => out = .aborted cm) (beginWrite cm a) := by
  refine length_check hv (show decide (0 < a.n.toNat) = false by rw [zero]; rfl) ?_
  refine runsV2_done rfl ?_
  change TerminalOut.aborted (extractCallerMemory cm (heap cm cm)) = _
  rw [Same.abort (cm := cm) (after := cm) ⟨hc, rfl⟩]

noncomputable def atBlock (b i : Nat) (cm : CallerMemory) (m : MemoryState)
    (a : Args) (temps : List LocalSlot) :=
  stateV2 (frameV2 0 (block + b) i (head a ++
    [.dead, empty, slot (word a.n.toNat), empty] ++ temps ++
      List.replicate retTemps .dead)) cm m

noncomputable def index (cm tagged : CallerMemory) (a : Args) :=
  atBlock 0 9 cm (heap cm tagged) a
    [slot .unit, empty, empty, slot a.page, slot (.range 2 4),
      .dead, .dead, .dead, .dead, .dead, .dead, .dead]

theorem tag_write {cm tagged : CallerMemory} {a : Args} {id : AllocId}
    {post : TerminalOut → Prop} (hv : valid (heap cm cm) a.ptr a.n)
    (pos : 0 < a.n.toNat)
    (hw : Written cm cm tagged a.ptr a.n id 0 [tag])
    (next : RunsV2 caller post (index cm tagged a)) :
    RunsV2 caller post (beginWrite cm a) := by
  refine length_check hv (decide_eq_true pos) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (tag_step hv pos hw rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := heap cm tagged)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .mut) rfl rfl rfl hw.validAfter rfl)
    rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact next

theorem small_buffer {cm tagged : CallerMemory} {a : Args}
    (hc : Same cm tagged) (hv : valid (heap cm tagged) a.ptr a.n)
    (small : ¬4 ≤ a.n.toNat) :
    RunsV2 caller (fun o => o = .aborted tagged) (index cm tagged a) := by
  refine runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by intro h; cases h) (short hv small) rfl rfl rfl) ?_
  rw [hc.abort]

noncomputable def convert (cm tagged : CallerMemory) (a : Args) :=
  atBlock 1 11 cm (heap cm tagged) a
    [slot .unit, slot a.field, slot a.field, .dead, .dead,
      empty, empty, empty, empty, empty, empty, slot a.num]

theorem locate {cm tagged : CallerMemory} {a : Args}
    {post : TerminalOut → Prop}
    (call : sub (heap cm tagged) a.ptr a.n = .ok a.field (heap cm tagged))
    (field : valid (heap cm tagged) (countPtr a.ptr) 2)
    (small : a.count.toNat < intWidthModulus .isize)
    (next : RunsV2 caller post (convert cm tagged a)) :
    RunsV2 caller post (index cm tagged a) := by
  unfold sub at call
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl call rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := heap cm tagged)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .mut) rfl rfl rfl field rfl)
    rfl rfl) ?_
  apply segment_sound (stop := fun _ => false) (fuel := 10)
  exact ⟨unsigned_ok small, next⟩

theorem too_many {cm tagged : CallerMemory} {a : Args}
    (hc : Same cm tagged) (small : a.count.toNat < intWidthModulus .isize)
    (large : ¬a.count.toNat < 65536) :
    RunsV2 caller (fun o => o = .aborted tagged) (convert cm tagged a) := by
  have call := narrow (heap cm tagged) small
  rw [ite_eq_right large] at call
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl call rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by intro h; cases h) (unwrap_bad _) rfl rfl rfl) ?_
  rw [hc.abort]

noncomputable def encoded (cm tagged : CallerMemory) (a : Args) :=
  atBlock 4 1 cm (heap cm tagged) a
    [slot .unit, slot a.field, slot a.field, .dead, .dead, empty, empty, empty,
      slot (arrayVal (little 2 a.count.toNat)), .dead, .dead, .dead]

theorem encode_count {cm tagged : CallerMemory} {a : Args}
    {post : TerminalOut → Prop}
    (small : a.count.toNat < intWidthModulus .isize)
    (fit : a.count.toNat < 65536)
    (next : RunsV2 caller post (encoded cm tagged a)) :
    RunsV2 caller post (convert cm tagged a) := by
  have call := narrow (heap cm tagged) small
  rw [ite_eq_left fit] at call
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl call (writePlaceV2_immediate_ok (success_ok fit) rfl rfl)) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl (unwrap_ok _ fit) (writePlaceV2_immediate_ok (half_ok fit) rfl rfl)) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl (encode _ fit) (writePlaceV2_immediate_ok (pair_ok _ _) rfl rfl)) ?_
  refine runsV2_step rfl ?_
  exact next

abbrev Args.lo (a : Args) := BitVec.ofNat 8 a.count.toNat
abbrev Args.hi (a : Args) := BitVec.ofNat 8 (Nat.div a.count.toNat 256)

noncomputable def released (cm after : CallerMemory) (a : Args) :=
  extend (heap cm after) pairLayout (storage [a.lo, a.hi]) false

noncomputable def copied (cm after : CallerMemory) (a : Args) :=
  atBlock 5 6 cm (released cm after a) a (List.replicate 12 .dead)

theorem transfer {cm tagged after : CallerMemory} {a : Args} {id : AllocId}
    {post : TerminalOut → Prop} (hc : Same cm tagged)
    (field : valid (heap cm tagged) (countPtr a.ptr) 2)
    (offset : (countPtr a.ptr).offsetBytes.toNat = a.off.toNat + 2)
    (write : Written cm tagged after a.ptr a.n id 2 (little 2 a.count.toNat))
    (next : RunsV2 caller post (copied cm after a)) :
    RunsV2 caller post (encoded cm tagged a) := by
  let m := heap cm tagged
  let tmp := temp m a.lo a.hi
  have ref := temp_ref hc.fresh a.lo a.hi
  have call := copy_count (p := a.ptr) (x := a.lo) (y := a.hi) hc
    field write.alloc rfl offset write
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := m)
    rfl rfl rfl rfl
    (borrow_pair (x := a.lo) (y := a.hi) hc.fresh rfl rfl rfl) rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := tmp)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl ref rfl)
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm) (m := tmp)
    rfl rfl rfl rfl (unsize (x := a.lo) (y := a.hi) hc.fresh rfl) rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
    rfl call rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_storageDead (cm := cm)
    (m := temp (heap cm after) a.lo a.hi) rfl rfl rfl rfl rfl rfl
    (deallocate_extend write.same.fresh pairLayout (storage [a.lo, a.hi]))) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact next

theorem initialize_header {cm : CallerMemory} {a : Args}
    (hc : validCallerMemory cm = true) (hv : valid (heap cm cm) a.ptr a.n)
    (small : a.count.toNat < intWidthModulus .isize) (builder : Val)
    (finish : ∀ after, Same cm after → valid (released cm after a) a.ptr a.n →
      RunsV2 caller (fun o => o = .returned ⟨builder, after⟩)
        (copied cm after a)) :
    ∃ out, start cm a.ptr a.n tag a.count.toNat builder = some out ∧
      RunsV2 caller (fun o => o = out) (beginWrite cm a) := by
  unfold start
  by_cases zero : a.n.toNat = 0
  · refine ⟨.aborted cm, ?_, no_space hc hv zero⟩
    rw [ite_eq_left zero]
    rfl
  rw [ite_eq_right zero]
  have pos := Nat.pos_of_ne_zero zero
  let ⟨id, tagged, first⟩ := write_in_page (i := 0) (xs := [tag])
    (before := cm) ⟨hc, rfl⟩ hv (by decide) pos
  rw [first.effect]
  dsimp only [Bind.bind, Option.bind]
  by_cases room : 4 ≤ a.n.toNat
  · let ⟨call, field, offset⟩ := count_field first.same first.validAfter room
    by_cases fit : a.count.toNat < 65536
    · rw [ite_eq_left (And.intro room fit)]
      let ⟨id', after, second⟩ :=
        write_in_page (i := 2) (xs := little 2 a.count.toNat)
          first.same first.validAfter (show 0 < 2 by decide) room
      refine ⟨.returned ⟨builder, after⟩, ?_, tag_write hv pos first
        (locate call field small (encode_count small fit
          (transfer first.same field offset second
            (finish after second.same (stays second.validAfter pos _)))))⟩
      rw [second.effect]
      rfl
    · refine ⟨.aborted tagged, ?_, tag_write hv pos first
        (locate call field small (too_many first.same small fit))⟩
      rw [ite_eq_right (fun h => fit h.2)]
      rfl
  · refine ⟨.aborted tagged, ?_, tag_write hv pos first
      (small_buffer first.same first.validAfter room)⟩
    rw [ite_eq_right (fun h => room h.1)]
    rfl

theorem plain_width {v : Val} (h : checkValV2 v widthTy = true)
    (m : MemoryState) : refsValidInMem m widthTy v = true ∧
    refAllocIds widthTy v = [] ∧ refAccessSpans widthTy v = [] := by
  cases checkValV2_option_iff.mp h with
  | inl e => cases e; exact ⟨rfl, rfl, rfl⟩
  | inr someValue =>
    let ⟨val, e, ok⟩ := someValue
    let ⟨_, he, _⟩ := unsigned_inv ok
    rw [e, he]
    exact ⟨rfl, rfl, rfl⟩

theorem valid_arg {m : MemoryState} {p : PtrVal} {n : UInt64}
    (h : refsValidInMem m mutTy (.slicePtr p n) = true) : valid m p n := by
  change (match refValidInMem m .mut (.slice byteTy) (.slicePtr p n) with
    | .ok () => true
    | .error _ => false) = true at h
  unfold valid
  cases he : refValidInMem m .mut (.slice byteTy) (.slicePtr p n) with
  | ok u => cases u; rfl
  | error e => rw [he] at h; cases h

end Write
