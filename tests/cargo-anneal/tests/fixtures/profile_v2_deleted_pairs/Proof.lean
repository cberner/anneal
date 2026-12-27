-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirWp
import Init.Data.List.TakeDrop

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas Captured

abbrev uint := MirTy.int .isize false
abbrev vec := MirTy.vec uint
abbrev ptr (aid : AllocId) (off : UInt64) : PtrVal := ⟨some aid, off, .isize⟩
abbrev loc (aid : AllocId) (off : UInt64) : MemPlace := ⟨aid, off.toNat⟩
abbrev batch (v : Val) : Val := .adtVal 1 (.tuple [v])

theorem static_ok : BodyStaticAdmittedV2 program body_0 = true := by
  unfold BodyStaticAdmittedV2
  decide

theorem plain : PlainEntry program 0 body_0 := fun _ => rfl

-- Record the allocation bounds once. The vector header in Many has
-- precisely the same address, size, and alignment as the whole enum.
structure Header (m : MemoryState) (aid : AllocId) (off : UInt64)
    (a : Allocation) : Prop where
  found : findAllocation aid m.allocations = some a
  live : a.live = true
  bounds : isInBounds a off.toNat 24 = true
  aligned : isAligned a off.toNat 3 = true

abbrev bytes (a : Allocation) (off : UInt64) := (a.bytes.drop off.toNat).take 24

variable {m : MemoryState} {aid : AllocId} {off : UInt64} {a : Allocation}

theorem Header.load (h : Header m aid off a) {t : MirTy}
    (hl : layoutOfTyV2 t = some ⟨24, 3⟩) :
    loadIndirectV2 m t (loc aid off) = decodeValV2 profileV2TargetEndian t (bytes a off) := by
  unfold loadIndirectV2
  rw [hl]
  dsimp only
  rw [readBytes_ok_of_alloc h.found h.live h.bounds h.aligned]

-- The ordinary shared-reference check for a 24-byte value.
noncomputable def headerCheck (m : MemoryState) (aid : AllocId) (off : UInt64)
    (t : MirTy) : Except FaultKind Unit :=
  match findAllocation aid m.allocations with
  | none => .error .undefined
  | some a =>
    if !a.live || !isInBounds a off.toNat 24 || !isAligned a off.toNat 3 then
      .error .undefined
    else
      match decodeValV2 profileV2TargetEndian t (bytes a off) with
      | .ok (some v) => recOwnedValidFromV2 m false [aid] t v
      | .ok none => .error .undefined
      | .error k => .error k

theorem receiver {q : Query} (h : ValidEntryArgsV2 body_0 q) :
    ∃ aid off a v, q.args = [.ptr (ptr aid off)] ∧
      Header (entryMemoryWithCaller q.callerMem) aid off a ∧
      decodeValV2 profileV2TargetEndian Spec.pairs (bytes a off) = .ok (some v) ∧
      recOwnedValidFromV2 (entryMemoryWithCaller q.callerMem)
        false [aid] Spec.pairs v = .ok () := by
  let m := entryMemoryWithCaller q.callerMem
  have ha : checkArgsMatchV2 q.args [.ref .shared Spec.pairs] = true := h.2.1
  have hr : refsValidInMemList m [.ref .shared Spec.pairs] q.args = true := h.2.2.1
  let ⟨v, eq, hv⟩ := checkArgsMatchV2_singleton_inv ha
  let ⟨⟨id, off, w⟩, ev, ew⟩ :=
    (checkValV2_ref_sized_iff (pt := Spec.pairs) (reqMut := .shared)).mp hv
  change w = .isize at ew
  subst w
  rw [ev] at eq
  rw [eq] at hr
  unfold refsValidInMemList refsValidInMem at hr
  cases he : refValidInMem m .shared Spec.pairs (.ptr ⟨id, off, .isize⟩) with
  | error _ => rw [he] at hr; cases hr
  | ok u =>
    cases u
    cases id with
    | none =>
      have hn : refValidInMem m .shared Spec.pairs (.ptr ⟨none, off, .isize⟩) =
          if Nat.beq off.toNat 0 || true then .error .undefined
          else if !Nat.beq (Nat.mod off.toNat 8) 0 then .error .undefined
          else .error .unsupported := rfl
      rw [hn, Bool.or_true] at he
      cases he
    | some aid =>
      change headerCheck m aid off Spec.pairs = .ok () at he
      unfold headerCheck at he
      cases hf : findAllocation aid m.allocations with
      | none => rw [hf] at he; cases he
      | some a =>
        rw [hf] at he
        dsimp only at he
        let ⟨hc, hok⟩ := V2Memory.Internal.ite_err_eq_ok he
        have hh : Header m aid off a := by
          cases hl : a.live <;> cases hb : isInBounds a off.toNat 24 <;>
            cases hal : isAligned a off.toNat 3 <;>
            first | exact ⟨hf, hl, hb, hal⟩ | rw [hl, hb, hal] at hc; cases hc
        cases hd : decodeValV2 profileV2TargetEndian Spec.pairs (bytes a off) with
        | error _ => rw [hd] at hok; cases hok
        | ok ov =>
          rw [hd] at hok
          cases ov with
          | none => cases hok
          | some x => exact ⟨aid, off, a, x, eq, hh, hd, hok⟩

-- Invert the tag and the active variant. This also relates reading the
-- whole Many payload to reading Vec directly at the same address.
noncomputable def asPayload (i : Nat) :
    Except FaultKind (Option Val) → Except FaultKind (Option Val)
  | .error k => .error k
  | .ok none => .ok none
  | .ok (some v) => .ok (some (.adtVal i v))

-- Keep both failure cases of the struct decoder, including undefined
-- bytes in the sole field. The decoder skips any padding.
noncomputable def asField (d : Except FaultKind (Option Val)) :
    Except FaultKind (Option Val) :=
  let fields : Except FaultKind (Option (List Val)) :=
    match d, (Except.ok (some []) : Except FaultKind (Option (List Val))) with
    | .error k, _ => .error k
    | _, .error k => .error k
    | .ok none, _ => .ok none
    | _, .ok none => .ok none
    | .ok (some v), .ok (some vs) => .ok (some (v :: vs))
  match fields with
  | .error k => .error k
  | .ok none => .ok none
  | .ok (some vs) => .ok (some (.tuple vs))

theorem field_inv {v : Val} {d : Except FaultKind (Option Val)}
    (h : asField d = .ok (some v)) :
    ∃ x, v = .tuple [x] ∧ d = .ok (some x) := by
  cases d with
  | error _ => cases h
  | ok r =>
    cases r with
    | none => cases h
    | some x => cases h; exact ⟨x, rfl, rfl⟩

theorem vec_inv {v : Val} {bs : List AllocByte}
    (h : decodeValV2 profileV2TargetEndian vec bs = .ok (some v)) :
    ∃ bp cap len, v = .vec bp cap len := by
  change (if !Nat.beq bs.length 24 then Except.error FaultKind.unsupported
    else .ok (decodeVecHandleV2 profileV2TargetEndian bs)) = _ at h
  let ⟨_, he⟩ := V2Memory.Internal.ite_err_eq_ok h
  injection he with he
  unfold decodeVecHandleV2 at he
  dsimp only at he
  split at he
  · split at he
    · cases he
    · injection he with he
      exact ⟨_, _, _, he.symm⟩
  · cases he

theorem decode_inv {v : Val} {bs : List AllocByte}
    (h : decodeValV2 profileV2TargetEndian Spec.pairs bs = .ok (some v)) :
    (∃ idx, v = .adtVal 0 (.tuple [idx])) ∨
      (∃ bp c n, v = batch (.vec bp c n) ∧
        decodeValV2 profileV2TargetEndian vec bs = .ok (some (.vec bp c n))) := by
  change (if !Nat.beq bs.length 24 then Except.error FaultKind.unsupported
    else match adtDecodeVariantV2 profileV2TargetEndian Spec.layout bs with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some i) =>
        asPayload i (decodeValNthV2 profileV2TargetEndian bs i [ty_0, ty_1])) = _ at h
  let ⟨hlen, he⟩ := V2Memory.Internal.ite_err_eq_ok h
  cases ht : adtDecodeVariantV2 profileV2TargetEndian Spec.layout bs with
  | error _ => rw [ht] at he; cases he
  | ok o =>
    rw [ht] at he
    cases o with
    | none => cases he
    | some i =>
      dsimp only at he
      cases hd : decodeValNthV2 profileV2TargetEndian bs i [ty_0, ty_1] with
      | error _ => rw [hd] at he; cases he
      | ok ov =>
        rw [hd] at he
        cases ov with
        | none => cases he
        | some field =>
          cases he
          cases i with
          | zero =>
            change (if !Nat.beq bs.length 24 then Except.error FaultKind.unsupported
              else asField (decodeValV2 profileV2TargetEndian uint
                ((bs.drop 8).take 8))) = _ at hd
            let ⟨idx, eq, _⟩ := field_inv (V2Memory.Internal.ite_err_eq_ok hd).2
            exact .inl ⟨idx, congrArg (Val.adtVal 0) eq⟩
          | succ i =>
            cases i with
            | succ _ => cases hd
            | zero =>
              change (if !Nat.beq bs.length 24 then Except.error FaultKind.unsupported
                else asField (decodeValV2 profileV2TargetEndian vec
                  ((bs.drop 0).take 24))) = _ at hd
              let ⟨x, eq, hx⟩ := field_inv (V2Memory.Internal.ite_err_eq_ok hd).2
              rw [Bool.not_eq_false'] at hlen
              rw [List.drop_zero, List.take_of_length_le
                (Nat.le_of_eq (Nat.eq_of_beq_eq_true hlen))] at hx
              let ⟨bp, c, n, ex⟩ := vec_inv hx
              rw [ex] at hx eq
              exact .inr ⟨bp, c, n, congrArg (Val.adtVal 1) eq, hx⟩

-- Reusing the vector from Many requires the original ownership walk,
-- with the enclosing allocation still in its visited set.
theorem batch_owned {v : Val}
    (h : recOwnedValidFromV2 m false [aid] Spec.pairs (batch v) = .ok ()) :
    recOwnedValidFromV2 m false [aid] vec v = .ok () := by
  change (match recOwnedWalkListV2 m false
    (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [aid]
      [vec] [v] with
    | .ok _ => Except.ok ()
    | .error k => .error k) = _ at h
  unfold recOwnedWalkListV2 at h
  unfold recOwnedValidFromV2 recOwnedValidAtV2
  cases hw : recOwnedWalkV2 m false
      (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [aid] vec v with
  | error _ => rw [hw] at h; cases h
  | ok _ => rfl

theorem vec_valid {bp : PtrVal} {c n : UInt64}
    (h : recOwnedValidFromV2 m false [aid] vec (.vec bp c n) = .ok ()) :
    vecValidInMem m false ⟨uint, bp, c, n⟩ = .ok () := by
  unfold recOwnedValidFromV2 recOwnedValidAtV2 at h
  dsimp only [recOwnedWalkV2, vec] at h
  rw [show recResolveV2 none uint = some uint from rfl] at h
  dsimp only at h
  change (if !Nat.blt c.toNat isizeMaxBytes then Except.error FaultKind.undefined
    else ownedHeapBufValidInMem m false uint bp c n) = _
  cases hc : (!Nat.blt c.toNat isizeMaxBytes) with
  | true => rw [hc] at h; cases h
  | false =>
    rw [hc, ite_bool_false rfl] at h
    unfold recEnterBufV2 at h
    cases hh : ownedHeapBufValidInMem m false uint bp c n with
    | ok u => cases u; rfl
    | error _ =>
      rw [hh] at h
      cases hp : bp.allocId with
      | none => rw [hp] at h; cases h
      | some bid =>
        rw [hp] at h
        dsimp only at h
        cases hv : allocIdListContains bid [aid] <;> rw [hv] at h <;> cases h

theorem Header.vec_ref (h : Header m aid off a) {v : Val}
    (hd : decodeValV2 profileV2TargetEndian vec (bytes a off) = .ok (some v))
    (ho : recOwnedValidFromV2 m false [aid] vec v = .ok ()) :
    refValidInMem m .shared vec (.ptr (ptr aid off)) = .ok () := by
  change headerCheck m aid off vec = .ok ()
  unfold headerCheck
  rw [h.found]
  dsimp only
  rw [h.live, h.bounds, h.aligned, hd]
  exact ho

theorem Header.vec_len (h : Header m aid off a) {bp : PtrVal} {c n : UInt64}
    (hd : decodeValV2 profileV2TargetEndian vec (bytes a off) = .ok (some (.vec bp c n)))
    (ho : recOwnedValidFromV2 m false [aid] vec (.vec bp c n) = .ok ()) :
    execCoreCallOpWithMemOutcome m .vecLen
      [(.ref .shared vec, .ptr (ptr aid off))] uint =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 n.toNat⟩) m := by
  have hread : readVecFromRef m false uint (ptr aid off) = .ok ⟨uint, bp, c, n⟩ := by
    unfold readVecFromRef
    rw [ite_bool_false (rfl : (!isVectorElementV2 uint) = false)]
    dsimp only [ptr]
    rw [ite_bool_false (rfl : false = false), h.vec_ref hd ho]
    dsimp only
    rw [h.load (t := vec) rfl, hd]
    dsimp only
    have valid : vecRefValidInMem m false ⟨uint, bp, c, n⟩ = .ok () := vec_valid ho
    rw [valid]
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible evalVecLen
  dsimp only [vec]
  rw [ite_bool_false (rfl : (!MirTy.beq uint (.int .isize false)) = false), hread]
  dsimp only [usizeScalarVal]
  rw [truncateBits_ofNat_of_lt .isize (n := n.toNat) n.toBitVec.isLt]
  rfl

-- The MIR switches on the discriminant of *self. Reading the entire
-- initialized value makes the fallback tag-only read unnecessary.
abbrev slot (p : PtrVal) := LocalSlot.immediate (some (.ptr p))
abbrev fresh := LocalSlot.immediate none
abbrev initial (p : PtrVal) : List LocalSlot := [fresh, slot p, fresh, .dead, .dead]
abbrev fieldLocals (p : PtrVal) : List LocalSlot := [fresh, slot p, fresh, fresh, .dead]

theorem read_pairs {v : Val}
    (hl : loadIndirectV2 m Spec.pairs (loc aid off) = .ok (some v)) :
    readPlaceV2 body_0.locals (initial (ptr aid off)) m false ⟨1, [.deref]⟩ =
      .ok (Spec.pairs, some v, initial (ptr aid off), m) := by
  change (match loadIndirectV2 m Spec.pairs (loc aid off) with
    | .error k => Except.error k
    | .ok val => .ok (Spec.pairs, val, initial (ptr aid off), m)) = _
  rw [hl]

abbrev discVal (n : Nat) : Val := .scalar ⟨.isize, true, BitVec.ofNat 128 n⟩

theorem discr {v : Val} {i : Nat} (hi : i = 0 ∨ i = 1)
    (hl : loadIndirectV2 m Spec.pairs (loc aid off) = .ok (some (.adtVal i v))) :
    evalRvalueV2 body_0.locals (initial (ptr aid off)) m (.int .isize true)
      (.discriminant ⟨1, [.deref]⟩) body_0.vtables =
      .ok (discVal i, initial (ptr aid off), m) := by
  unfold evalRvalueV2
  dsimp only
  rw [read_pairs hl]
  cases hi with
  | inl h => subst i; rfl
  | inr h => subst i; rfl

-- The checked downcast is justified by the same load as the switch.
abbrev down : List ProjectionElem := [.downcast 1, .field 0 vec]

theorem project_batch {v : Val}
    (hl : loadIndirectV2 m Spec.pairs (loc aid off) = .ok (some (batch v))) :
    projectMemoryPlaceV2 m aid off.toNat Spec.pairs [] down =
      .ok (vec, off.toNat) := by
  change (match loadIndirectV2 m Spec.pairs (loc aid off) with
    | .error k => Except.error k
    | .ok (some (.adtVal w _)) =>
      if !Nat.beq w 1 then .error .unsupported else .ok (vec, off.toNat)
    | .ok none => .error .unsupported
    | .ok (some _) => .error .unsupported) = _
  rw [hl]
  rfl

theorem Header.address (h : Header m aid off a) {v : Val}
    (hl : loadIndirectV2 m Spec.pairs (loc aid off) = .ok (some (batch v))) :
    placeAddrV2 body_0.locals (fieldLocals (ptr aid off)) m true 1 (.deref :: down) =
      .ok (vec, .shared, ptr aid off, fieldLocals (ptr aid off), m) := by
  change (match projectMemoryPlaceV2 m aid off.toNat Spec.pairs [] down with
    | .error k => Except.error k
    | .ok (t, addr) =>
      match findAllocation aid m.allocations with
      | none => .error .undefined
      | some b =>
        if !b.live || !isInBounds b off.toNat 24 || !isAligned b off.toNat 3 then
          .error .undefined
        else .ok (t, Mutability.shared, ptr aid (UInt64.ofNat addr),
          fieldLocals (ptr aid off), m)) = _
  rw [project_batch hl, h.found]
  dsimp only
  rw [h.live, h.bounds, h.aligned, uint64_ofNat_toNat]
  rfl

theorem Header.borrow (h : Header m aid off a) {v : Val}
    (hl : loadIndirectV2 m Spec.pairs (loc aid off) = .ok (some (batch v)))
    (hr : refValidInMem m .shared vec (.ptr (ptr aid off)) = .ok ()) :
    evalRvalueV2 body_0.locals (fieldLocals (ptr aid off)) m (.ref .shared vec)
      (.ref .shared ⟨1, .deref :: down⟩) body_0.vtables =
      .ok (.ptr (ptr aid off), fieldLocals (ptr aid off), m) := by
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [show resolveIndexProjsV2 body_0.locals (fieldLocals (ptr aid off)) m
    (.deref :: down) = .ok (.deref :: down) from rfl]
  dsimp only
  rw [h.address hl]
  dsimp only
  rw [hr]
  rfl

noncomputable abbrev entry := entryProgForBody program 0
abbrev ret (n : Nat) := Val.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

variable {cm : CallerMemory}

theorem finish (hc : validCallerMemory cm = true) (p : PtrVal) (n : Nat) :
    RunsV2 entry (fun out => out = Spec.result cm n)
      (stateV2 (frameV2 0 5 0 [.immediate (some (ret n)), slot p, fresh, .dead, .dead])
        cm (entryMemoryWithCaller cm)) := by
  refine runsV2_done (out := Spec.result cm n) ?_ rfl
  exact evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem one (hc : validCallerMemory cm = true) {idx : Val}
    (hl : loadIndirectV2 (entryMemoryWithCaller cm) Spec.pairs (loc aid off) =
      .ok (some (.adtVal 0 (.tuple [idx])))) :
    RunsV2 entry (fun out => out = Spec.result cm 1)
      (enter root 0 body_0 cm (entryMemoryWithCaller cm) [.ptr (ptr aid off)]) := by
  apply runsV2_step (by rfl)
  apply runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (discr (.inl rfl) hl) rfl)
  -- Switch to block 3, set the count to one and return.
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  exact finish hc (ptr aid off) 1

theorem many (hc : validCallerMemory cm = true) {bp : PtrVal} {c n : UInt64}
    (h : Header (entryMemoryWithCaller cm) aid off a)
    (hl : loadIndirectV2 (entryMemoryWithCaller cm) Spec.pairs (loc aid off) =
      .ok (some (batch (.vec bp c n))))
    (hd : decodeValV2 profileV2TargetEndian vec (bytes a off) = .ok (some (.vec bp c n)))
    (ho : recOwnedValidFromV2 (entryMemoryWithCaller cm)
      false [aid] vec (.vec bp c n) = .ok ()) :
    RunsV2 entry (fun out => out = Spec.result cm n.toNat)
      (enter root 0 body_0 cm (entryMemoryWithCaller cm) [.ptr (ptr aid off)]) := by
  have hr := h.vec_ref hd ho
  have hret : checkValV2 (ret n.toNat) uint = true :=
    checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt .isize n.toBitVec.isLt⟩
  apply runsV2_step (by rfl)
  apply runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (discr (.inr rfl) hl) rfl)
  -- Block 2 borrows the vector at the active variant's first field.
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (h.borrow hl hr) rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl)
  apply runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (h.vec_len hd ho) (writePlaceV2_immediate_ok hret rfl rfl))
  -- Block 4 ends the lifetimes of the two temporary references.
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  exact finish hc (ptr aid off) n.toNat

theorem run_model (q : Query) (h : ValidEntryArgsV2 body_0 q) :
    ∃ out, Spec.model q = some out ∧
      RunsV2 entry (fun o => o = out)
        (enter root 0 body_0 q.callerMem (entryMemoryWithCaller q.callerMem) q.args) := by
  let ⟨aid, off, a, v, eq, hh, hd, ho⟩ := receiver h
  have hl := (hh.load (t := Spec.pairs) rfl).trans hd
  unfold Spec.model
  rw [eq]
  dsimp only [ptr]
  rw [hl]
  cases decode_inv hd with
  | inl hx =>
    let ⟨idx, ev⟩ := hx
    subst v
    exact ⟨_, rfl, one h.1 hl⟩
  | inr hx =>
    let ⟨bp, c, n, ev, hv⟩ := hx
    subst v
    exact ⟨_, rfl, many h.1 hh hl hv (batch_owned ho)⟩

theorem len_ok : Establishes program 0 body_0 Spec.model := by
  refine ⟨rfl, static_ok, ?_⟩
  intro q h
  let ⟨out, hm, hr⟩ := run_model q h
  let ⟨_, he⟩ := execProgV2_of_runsV2 (plain.init h) hr
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq he
  exact ⟨hw, out, hm, hb, hn, hp _ rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact len_ok.safe
    | succ _ => cases h
  · exact ⟨rfl, body_0, rfl, rfl, fun q h => (len_ok.2.2 q h).2⟩

end Proof
