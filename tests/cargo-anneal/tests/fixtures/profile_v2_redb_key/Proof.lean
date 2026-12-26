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
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.V2Memory.Refs
import Anneal.MirWp.LeBytesBridge
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirSymExec.V2.Program.Tags
import Anneal.MirSymExec.V2.MemLawsCodec
import Anneal.Redb.KeyOrder

namespace Proof

open Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec Anneal.Redb.KeyOrder
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Captured

abbrev byteTy : MirTy := .int .i8 false
abbrev bytes : MirTy := .slice byteTy
abbrev octet : MirTy := .array byteTy 8
abbrev arr (xs : List UInt8) : Val := .array (xs.map byteValue)

-- Loading an initialized [u8; 8] reads each byte in order, at the
-- original slice offset. The byte values can carry arbitrary provenance.
private theorem chunks (bs : List AllocByte) (h : isSliceAllInit bs = true) :
    ∃ xs, initBytes? bs = some xs ∧ xs.length = bs.length ∧
      decodeFixedChunks 1 (decodeValV2 .little byteTy) bs.length bs =
        .ok (some (xs.map byteValue)) ∧
      checkValUniformV2 (fun v => checkValV2 v byteTy) (xs.map byteValue) = true := by
  induction bs with
  | nil => exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    cases b with
    | uninit => cases h
    | init x prov =>
      let ⟨xs, hi, hl, hd, hc⟩ := ih h
      let ⟨hv, hw⟩ := LeBytesBridge.decodeVal_int_of_initBytes? .little .i8 false
        (bs := [.init x prov]) (raw := [x]) rfl rfl
      have eq : decodeUInt .little [x] = x.toNat :=
        Nat.add_zero _
      rw [eq] at hv hw
      have read : decodeValV2 .little byteTy [.init x prov] =
          .ok (some (byteValue x)) := hv
      have check : checkValV2 (byteValue x) byteTy = true := hw
      refine ⟨x :: xs, ?_, congrArg Nat.succ hl, ?_, ?_⟩
      · rw [initBytes?, hi]
      · dsimp only [List.length, decodeFixedChunks, List.take, List.drop, List.map]
        rw [read, hd]
      · dsimp only [List.map, checkValUniformV2]
        rw [check, hc]
        rfl

private theorem load (m : MemoryState) (a : Allocation) (aid : Nat) (off : Nat)
    (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (bound : off + 8 ≤ a.bytes.length)
    (init : isSliceAllInit ((a.bytes.drop off).take 8) = true) :
    ∃ xs, initBytes? ((a.bytes.drop off).take 8) = some xs ∧ xs.length = 8 ∧
      loadIndirectV2 m octet ⟨aid, off⟩ = .ok (some (arr xs)) ∧
      checkValV2 (arr xs) octet = true := by
  let ⟨xs, hi, hl, hd, hc⟩ := chunks _ init
  have len := list_drop_take_len off 8 a.bytes bound
  rw [len] at hl hd
  refine ⟨xs, hi, hl, ?_, ?_⟩
  · have h := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off⟩) (size := 8)
      find live (nat_ble_true bound) (isAligned_zero a off)
    unfold loadIndirectV2
    rw [show layoutOfTyV2 octet = some ⟨8, 0⟩ from rfl]
    dsimp only
    rw [h]
    dsimp only
    let bs := (a.bytes.drop off).take 8
    change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
      else match decodeFixedChunks 1 (decodeValV2 .little byteTy) 8 bs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.array vs))) = _
    unfold bs
    rw [len, ite_bool_false (show (!Nat.beq 8 8) = false from rfl), hd]
  · have mapLen : ∀ ys : List UInt8, (ys.map byteValue).length = ys.length := by
      intro ys
      induction ys with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    change (Nat.beq (xs.map byteValue).length 8 &&
      checkValUniformV2 (fun v => checkValV2 v byteTy) (xs.map byteValue)) = true
    rw [hc, mapLen, hl]
    rfl

abbrev ok (xs : List UInt8) : Val := .adtVal 0 (.tuple [arr xs])
abbrev err : Val := .adtVal 1 (.tuple [.tuple [.unit]])
noncomputable abbrev conversion (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  execCoreCallOpWithMemOutcome m (.arrayTryFromSlice byteTy 8)
    [(.ref .shared bytes, .slicePtr p n)] ty_3

private theorem precheck {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ()) :
    sliceChunkPrecheckV2 m byteTy 8 p n = .ok 1 := by
  change (match refValidInMem m .shared bytes (.slicePtr p n) with
    | .error k => Except.error k | .ok () => .ok 1) = _
  rw [hr]

private theorem conversion_guard :
    (!byteTy.beq byteTy || !byteTy.beq (.int .i8 false) || !Nat.beq 8 8 ||
      !isTryFromSliceErrorTyV2 ty_0 || !isSupportedV2DataTy octet) = false := rfl

private theorem bad_length {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ())
    (hn : Nat.beq n.toNat 8 = false) :
    conversion m p n = .ok err m := by
  change execSliceToArrayCall m (.arrayTryFromSlice byteTy 8)
    [(.ref .shared bytes, .slicePtr p n)] ty_3 = _
  dsimp only [execSliceToArrayCall, ty_3, ty_2, ty_1, bytes]
  rw [ite_bool_false conversion_guard, precheck hr]
  dsimp only
  rw [hn]
  rfl

private theorem good_length {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ())
    (hn : Nat.beq n.toNat 8 = true)
    {aid : Nat} (hp : p.allocId = some aid) {xs : List UInt8}
    (hl : loadIndirectV2 m octet ⟨aid, p.offsetBytes.toNat⟩ = .ok (some (arr xs)))
    (hc : checkValV2 (arr xs) octet = true) :
    conversion m p n = .ok (ok xs) m := by
  change execSliceToArrayCall m (.arrayTryFromSlice byteTy 8)
    [(.ref .shared bytes, .slicePtr p n)] ty_3 = _
  dsimp only [execSliceToArrayCall, ty_3, ty_2, ty_1, bytes]
  rw [ite_bool_false conversion_guard, precheck hr]
  dsimp only
  rw [hn, ite_bool_false (show (!true) = false from rfl), hp]
  dsimp only
  rw [hl]
  dsimp only
  rw [hc]
  rfl

private theorem unwrap (m : MemoryState) {xs : List UInt8}
    (hc : checkValV2 (arr xs) octet = true) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap octet ty_0) [(ty_3, ok xs)] octet =
      .ok (arr xs) m := by
  have refs : refsValidInMemArray m byteTy (xs.map byteValue) = true := by
    clear hc
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.map, refsValidInMemArray]
      rw [ih]
      rfl
  have hv : refsValidInMem m octet (arr xs) = true := refs
  change (if !checkValV2 (arr xs) octet || !refsValidInMem m octet (arr xs)
    then CoreCallOutcome.fault .undefined else .ok (arr xs) m) = _
  rw [hc, hv]
  rfl

private theorem decode (m : MemoryState) {xs : List UInt8} (hl : xs.length = 8) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i64 false)
      [(octet, arr xs)] (.int .i64 false) = .ok (word xs) m := by
  change (match execIntFromBytes .little .i64 false
      [(.array (.int .i8 false) 8, .array (xs.map byteValue))] (.int .i64 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [exec_from_le hl]

abbrev key (id : Option AllocId) (off len : UInt64) : Val :=
  .slicePtr ⟨id, off, .isize⟩ len

abbrev wordTy : MirTy := .int .i64 false

private theorem word_valid {xs : List UInt8} (len : xs.length = 8) :
    checkValV2 (word xs) wordTy = true := by
  have h := u64_bound len
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 64 < Nat.pow 2 128 from by decide))
  apply checkVal_scalar_of_toNat_lt
  rw [small]
  exact h

-- The second decoder call executes while the first result lives on the
-- stack. Appending allocations preserves the slice and every byte read.
private theorem valid_after {cm : CallerMemory} {id : Option AllocId} {off n : UInt64}
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off n) = .ok ())
    {m : MemoryState} {extra : List Allocation}
    (he : m.allocations = cm.allocations ++ extra) :
    refValidInMem m .shared bytes (key id off n) = .ok () := by
  have h := sliceCheck_of_refValidInMem hr
  apply refValidInMem_of_sliceCheck (v := key id off n)
  cases id with
  | none => exact h
  | some aid =>
    let ⟨a, find, _⟩ := (sliceFromRawPartsCheck_u8_inv h).2.2.2 aid rfl
    have hf : findAllocation aid m.allocations =
        findAllocation aid (entryMemoryWithCaller cm).allocations := by
      rw [he]
      exact findAllocation_append_left_eq ⟨a, find⟩
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only
    rw [hf]
    exact h

private structure Input (cm : CallerMemory) (id : Option AllocId) (off n : UInt64)
    (d : Option (List UInt8)) : Prop where
  valid : refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off n) = .ok ()
  content : match d with
    | none => Nat.beq n.toNat 8 = false
    | some xs =>
      Nat.beq n.toNat 8 = true ∧ xs.length = 8 ∧
      checkValV2 (arr xs) octet = true ∧
      ∃ aid, id = some aid ∧
        ∀ m extra, m.allocations = cm.allocations ++ extra →
          loadIndirectV2 m octet ⟨aid, off.toNat⟩ = .ok (some (arr xs))

private theorem argument {cm : CallerMemory} {v : Val}
    (hv : checkValV2 v (.ref .shared bytes) = true)
    (hr : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared bytes) v = true) :
    ∃ id off n d, v = key id off n ∧
      Spec.readKey cm v = some d ∧ Input cm id off n d := by
  cases checkValV2_ref_iff.mp hv with
  | inl thin => cases thin.1
  | inr wide =>
    cases wide with
    | inr dyn =>
      let ⟨_, bad⟩ := dyn.1
      cases bad
    | inl slice =>
      let ⟨p, n, ex, width⟩ := slice.2
      subst v
      cases p with
      | mk id off w =>
        change w = .isize at width
        subst w
        change (match refValidInMem (entryMemoryWithCaller cm)
            .shared bytes (key id off n) with
          | .ok () => true
          | .error _ => false) = true at hr
        cases e : refValidInMem (entryMemoryWithCaller cm) .shared bytes
            (key id off n) with
        | error _ => rw [e] at hr; cases hr
        | ok u =>
          cases u
          cases hn : Nat.beq n.toNat 8 with
          | false =>
            refine ⟨id, off, n, none, rfl, ?_, e, hn⟩
            dsimp only [Spec.readKey]
            rw [hn]
            rfl
          | true =>
            have width := Nat.eq_of_beq_eq_true hn
            let ⟨_, _, noId, full⟩ := sliceFromRawPartsCheck_u8_inv
              (sliceCheck_of_refValidInMem e)
            cases id with
            | none =>
              have bad := (noId rfl).2
              rw [width] at bad
              cases bad
            | some aid =>
              let ⟨a, find, live, bound, _, init⟩ := full aid rfl
              rw [width] at bound init
              let ⟨xs, hi, hl, _, check⟩ := load (entryMemoryWithCaller cm) a aid off.toNat
                find live bound init
              change findAllocation aid cm.allocations = some a at find
              refine ⟨some aid, off, n, some xs, rfl, ?_, e,
                show _ ∧ _ ∧ _ ∧ _ from ⟨hn, hl, check, aid, rfl, ?_⟩⟩
              · dsimp only [Spec.readKey]
                rw [hn, ite_bool_true rfl, find]
                dsimp only
                rw [hi]
              · intro m extra he
                have find' : findAllocation aid m.allocations = some a := by
                  rw [he]
                  exact findAllocation_append_left find
                let ⟨ys, heq, _, hd, _⟩ := load m a aid off.toNat find' live bound init
                rw [hi] at heq
                cases heq
                exact hd

private abbrev run (entry : DefId) (link : Link) (cm : CallerMemory)
    (m : MemoryState) (arg : Val) (post : TerminalOut → Prop) : Prop :=
  RunsV2 (entryProgForBody program entry) post (enter link 1 body_1 cm m [arg])

private abbrev finish (entry : DefId) (link : Link) (cm : CallerMemory)
    (m : MemoryState) (arg ret : Val) (post : TerminalOut → Prop) : Prop :=
  RunsV2 (entryProgForBody program entry) post (stackStateV2
    (callFrameV2 1 3 1 [.immediate (some ret), .immediate (some arg), .dead, .dead, .dead]
      link.dst link.target :: link.callers) cm m)

local macro "step_stmt" : tactic =>
  `(tactic| (refine runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_;
             try dsimp only))

-- Run from_bytes as a root or with its caller suspended, up to the
-- return terminator. A panic on an invalid width aborts the whole stack.
private theorem decoder {entry : DefId} {link : Link} {cm : CallerMemory}
    {m : MemoryState} {extra : List Allocation}
    {id : Option AllocId} {off n : UInt64} {d : Option (List UInt8)}
    {post : TerminalOut → Prop} (hc : validCallerMemory cm = true)
    (he : m.allocations = cm.allocations ++ extra) (input : Input cm id off n d)
    (next : match d with
      | none => post (.aborted cm)
      | some xs => xs.length = 8 → finish entry link cm m (key id off n) (word xs) post) :
    run entry link cm m (key id off n) post := by
  have hr := valid_after input.valid he
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl) ?_
  cases d with
  | none =>
    have hn : Nat.beq n.toNat 8 = false := input.content
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (bad_length hr hn) rfl) ?_
    step_stmt
    refine runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (by intro h; cases h) rfl rfl rfl rfl) ?_
    have extract : extractCallerMemory cm m = cm := by
      cases m with
      | mk n allocs exposed =>
        change allocs = _ at he
        rw [he, extractCallerMemory_append extra hc]
    rw [extract]
    exact next
  | some xs =>
    have content := input.content
    dsimp only at content next
    let ⟨hn, len, vh, aid, hp, read⟩ := content
    have hv : checkValV2 (ok xs) ty_3 = true := by
      change (checkValV2 (arr xs) octet && true) = true
      rw [vh]
      rfl
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (good_length hr hn hp (read m extra he) vh) (writePlaceV2_immediate_ok hv rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ vh) (writePlaceV2_immediate_ok vh rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (decode _ len) (writePlaceV2_immediate_ok (word_valid len) rfl rfl)) ?_
    step_stmt
    exact next len

noncomputable abbrev layout : LayoutData := intLayout .i64
noncomputable abbrev save (m : MemoryState) (xs : List UInt8) :=
  spill m wordTy (word xs) layout

private theorem readable {xs : List UInt8} (h : xs.length = 8) :
    Readable wordTy (word xs) layout := by
  refine ⟨⟨rfl, rfl, ?_⟩, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  exact Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int (word_valid h)

private theorem borrow_word {m : MemoryState} {ls ls' : List LocalSlot} {id : Nat}
    {xs : List UInt8} (hf : Fresh m) (hx : xs.length = 8)
    (ht : Trusted.MirSemantics.getElem? body_0.locals id = some wordTy)
    (hv : Trusted.MirSemantics.getElem? ls id = some (.immediate (some (word xs))))
    (hw : Trusted.MirSemantics.setElem? ls id (.indirect (address m)) = some ls') :
    evalRvalueV2 body_0.locals ls m (.ref .shared wordTy)
      (.ref .shared ⟨id, []⟩) body_0.vtables =
      .ok (.ptr (pointer m), ls', save m xs) := by
  apply borrow_sound body_0 ls m (.ref .shared wordTy) id
    (fun r => r = .ok (.ptr (pointer m), ls', save m xs))
  unfold borrow
  rw [ht, hv]
  dsimp only
  rw [ite_bool_true (show MirTy.beq (.ref .shared wordTy)
    (.ref .shared wordTy) = true from rfl),
    show layoutOfTyV2 wordTy = some layout from rfl]
  dsimp only
  rw [hw]
  exact ⟨⟨hf, readable hx⟩, rfl⟩

-- The two promoted locals have distinct fresh allocations. Reading the
-- first through its shared reference remains valid after the second spill.
private theorem read_word {m : MemoryState} {xs : List UInt8} (hf : Fresh m)
    (hx : xs.length = 8) {m' : MemoryState} {extra : List Allocation}
    (he : m'.allocations = (save m xs).allocations ++ extra) :
    loadIntRefV2 m' .i64 false (pointer m) = .ok (word xs) := by
  have find : findAllocation m.nextAllocId (save m xs).allocations =
      some (stackAlloc m layout (stored wordTy (word xs)) true) :=
    find_extend hf _ _ _
  have hload : loadIndirectV2 m' wordTy (address m) = .ok (some (word xs)) := by
    have hs := load_fresh hf (readable hx).1
    unfold loadIndirectV2 at hs ⊢
    unfold readBytes at hs ⊢
    rw [he, show (address m).allocId = m.nextAllocId from rfl,
      findAllocation_append_left_eq ⟨_, find⟩]
    exact hs
  unfold loadIntRefV2
  dsimp only [pointer]
  rw (config := { transparency := .default }) [hload]

private theorem compare_word {m : MemoryState} {xs ys : List UInt8} (hf : Fresh m)
    (hx : xs.length = 8) (hy : ys.length = 8) :
    execCoreCallOpWithMemOutcome (save (save m xs) ys) (.refIntOrdCmp .i64 false)
      [(.ref .shared wordTy, .ptr (pointer m)),
       (.ref .shared wordTy, .ptr (pointer (save m xs)))] .ordering =
       .ok (.ordering (natOrder (littleEndian xs) (littleEndian ys))) (save (save m xs) ys) := by
  let m' := save (save m xs) ys
  have left : loadIntRefV2 m' .i64 false (pointer m) = .ok (word xs) :=
    read_word hf hx (extra := [stackAlloc (save m xs) layout
      (stored wordTy (word ys)) true]) rfl
  have right : loadIntRefV2 m' .i64 false (pointer (save m xs)) = .ok (word ys) :=
    read_word (m := save m xs) (fresh_extend hf _ _ _) hy
      (extra := []) (List.append_nil _).symm
  change CoreCallOutcome.ofExcept
    (match loadIntRefV2 m' .i64 false (pointer m),
        loadIntRefV2 m' .i64 false (pointer (save m xs)) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok v1, .ok v2 =>
        match evalBinOp .cmp v1 v2 with
        | .error k => .error k
        | .ok res => .ok (res, m')) = _
  rw [left, right]
  dsimp only
  rw [exec_u64_cmp hx hy]
  rfl

private theorem valid_arg {m : MemoryState} {id : Option AllocId} {off n : UInt64}
    (hr : refValidInMem m .shared bytes (key id off n) = .ok ()) :
    refsValidInMemList m [.ref .shared bytes] [key id off n] = true := by
  change ((match refValidInMem m .shared bytes (key id off n) with
    | .ok () => true
    | .error _ => false) && true) = true
  rw [hr]
  rfl

private theorem disjoint_arg {m : MemoryState} {v : Val} :
    spansPairwiseDisjoint (valueAccessSpansList m [.ref .shared bytes] [v]) = true := by
  change spansPairwiseDisjoint (refAccessSpans (.ref .shared bytes) v ++ []) = true
  rw [List.append_nil]
  exact spansDisjoint_single

noncomputable abbrev answer (cm : CallerMemory) :
    Option (List UInt8) → Option (List UInt8) → TerminalOut
  | some xs, some ys =>
    .returned ⟨.ordering (natOrder (littleEndian xs) (littleEndian ys)), cm⟩
  | _, _ => .aborted cm

-- Run the left decoder, spill its successful result and call the right
-- decoder with that slot still live. On success, release both slots in
-- reverse order and recover the exact caller memory.
private theorem compare_run {cm : CallerMemory} {a b : Option AllocId}
    {i j n m : UInt64} {x y : Option (List UInt8)}
    (hc : validCallerMemory cm = true) (left : Input cm a i n x) (right : Input cm b j m y) :
    RunsV2 (entryProgForBody program 0) (fun o => o = answer cm x y)
      (enter root 0 body_0 cm (entryMemoryWithCaller cm) [key a i n, key b j m]) := by
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl left.valid) rfl) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (valid_arg left.valid) disjoint_arg rfl rfl rfl rfl) ?_
  refine decoder (entry := 0) (link := ⟨?_, ?_, ?_⟩) (m := entryMemoryWithCaller cm) hc
    (extra := []) (List.append_nil _).symm left ?_
  cases x with
  | none => exact rfl
  | some xs =>
    intro hx
    refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok (word_valid hx) rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (borrow_word (fresh_entry cm) hx rfl rfl rfl) rfl) ?_
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    let base := entryMemoryWithCaller cm
    let first := save base xs
    let bx := stored wordTy (word xs)
    let stack := [stackAlloc base layout bx true]
    have expanded : first.allocations = cm.allocations ++ stack := rfl
    have valid := valid_after right.valid expanded
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl valid) rfl) ?_
    refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (valid_arg valid) disjoint_arg rfl rfl rfl rfl) ?_
    refine decoder (entry := 0) (link := ⟨?_, ?_, ?_⟩) hc expanded right ?_
    cases y with
    | none => exact rfl
    | some ys =>
      intro hy
      refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (writePlaceV2_immediate_ok (word_valid hy) rfl rfl)) ?_
      step_stmt
      have hf : Fresh first := fresh_extend (fresh_entry cm) _ _ _
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
        (borrow_word hf hy rfl rfl rfl) rfl) ?_
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl (valid_spill hf (readable hy))) rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (compare_word (fresh_entry cm) hx hy) rfl) ?_
      let bys := stored wordTy (word ys)
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl
        (deallocate_extend hf layout bys)) ?_
      step_stmt
      step_stmt
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl
        (release_first (fresh_entry cm) layout bx [stackAlloc first layout bys false]
          (first.nextAllocId + 1) first.exposedAllocs)) ?_
      step_stmt
      refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl) ?_
      have restored := ((restored_entry hc).extend_dead layout bx).extend_dead layout bys
      exact congrArg (fun c => TerminalOut.returned
        ⟨.ordering (natOrder (littleEndian xs) (littleEndian ys)), c⟩) (restored.extract _)

noncomputable abbrev decoded (cm : CallerMemory) : Option (List UInt8) → TerminalOut
  | none => .aborted cm
  | some xs => .returned ⟨word xs, cm⟩

private theorem decoder_run {cm : CallerMemory} {id : Option AllocId} {off n : UInt64}
    {d : Option (List UInt8)} (hc : validCallerMemory cm = true)
    (input : Input cm id off n d) :
    run 1 root cm (entryMemoryWithCaller cm) (key id off n) (fun o => o = decoded cm d) := by
  refine decoder (m := entryMemoryWithCaller cm) hc (extra := [])
    (List.append_nil cm.allocations).symm input ?_
  cases d with
  | none => exact rfl
  | some xs =>
    intro _
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl) rfl

private theorem establishes_decoder : Establishes program 1 body_1 Spec.fromBytes := by
  have adm : BodyStaticAdmittedV2 program body_1 = true := by
    unfold BodyStaticAdmittedV2
    decide
  refine ⟨rfl, adm, ?_⟩
  intro q hv
  have hi := PlainEntry.init (p := program) (id := 1) (fun _ => rfl) hv
  let ⟨hc, ha, hr, _, _⟩ := hv
  change checkArgsMatchV2 q.args [.ref .shared bytes] = true at ha
  let ⟨v, args, h⟩ := checkArgsMatchV2_singleton_inv ha
  rw [args] at hr hi
  change (refsValidInMem (entryMemoryWithCaller q.callerMem)
    (.ref .shared bytes) v && true) = true at hr
  let ⟨id, off, n, d, ex, eq, input⟩ := argument h (bool_and_left hr)
  rw [ex] at hi
  let ⟨_, runResult⟩ := execProgV2_of_runsV2 hi (decoder_run hc input)
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq runResult
  refine ⟨hw, decoded q.callerMem d, ?_, hb, hn, hp _ rfl⟩
  unfold Spec.fromBytes
  rw [args]
  dsimp only
  rw [eq]
  cases d <;> rfl

private theorem establishes_compare : Establishes program 0 body_0 Spec.compareKeys := by
  have adm : BodyStaticAdmittedV2 program body_0 = true := by
    unfold BodyStaticAdmittedV2
    decide
  refine ⟨rfl, adm, ?_⟩
  intro q hv
  have hi := PlainEntry.init (p := program) (id := 0) (fun _ => rfl) hv
  let ⟨hc, ha, hr, _, _⟩ := hv
  change checkArgsMatchV2 q.args [.ref .shared bytes, .ref .shared bytes] = true at ha
  let ⟨u, _, args, h, rest⟩ := checkArgsMatchV2_cons_iff.mp ha
  let ⟨v, tail, k⟩ := checkArgsMatchV2_singleton_inv rest
  rw [tail] at args
  rw [args] at hr hi
  change (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes) u &&
    (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes) v && true)) =
      true at hr
  let ⟨_, _, _, x, ex, left, first⟩ := argument h (bool_and_left hr)
  let ⟨_, _, _, y, ey, right, second⟩ := argument k (bool_and_left (bool_and_right hr))
  rw [ex, ey] at hi
  let ⟨_, runResult⟩ := execProgV2_of_runsV2 hi (compare_run hc first second)
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq runResult
  refine ⟨hw, answer q.callerMem x y, ?_, hb, hn, hp _ rfl⟩
  unfold Spec.compareKeys
  rw [args]
  dsimp only
  rw [left, right]
  cases x <;> cases y <;> rfl

-- Both separators return a borrowed reference to the left input.
-- The right input can overlap the left one or be empty.
private theorem establishes_borrowed {i : DefId} {b : Body}
    (body : Trusted.MirSemantics.getElem? program.bodies i = some b)
    (adm : BodyStaticAdmittedV2 program b = true)
    (plain : PlainEntry program i b)
    (params : (b.locals.drop 1).take b.argumentCount = [.ref .shared bytes, .ref .shared bytes])
    (runLeft : ∀ cm, validCallerMemory cm = true → ∀ id off n right,
      refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off n) = .ok () →
      RunsV2 (entryProgForBody program i)
        (fun o => o = .returned ⟨.adtVal 0 (.tuple [key id off n]), cm⟩)
        (enter root i b cm (entryMemoryWithCaller cm) [key id off n, right])) :
    Establishes program i b Spec.borrowedLeft := by
  refine ⟨body, adm, ?_⟩
  intro q hv
  have hi := plain.init hv
  let ⟨hc, ha, hr, _, _⟩ := hv
  rw [params] at ha hr
  let ⟨u, v, args, h, _⟩ := checkArgsMatchV2_pair_inv ha
  rw [args] at hr hi
  change (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes) u &&
    (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes) v && true)) =
      true at hr
  let ⟨_, _, _, _, eq, _, left⟩ := argument h (bool_and_left hr)
  rw [eq] at hi
  let ⟨_, result⟩ := execProgV2_of_runsV2 hi (runLeft _ hc _ _ _ v left.valid)
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq result
  refine ⟨hw, _, ?_, hb, hn, hp _ rfl⟩
  unfold Spec.borrowedLeft
  rw [args, eq]

-- In this capture debug assertions are disabled. The first switch
-- selects block 6, then block 7 reborrows the left slice for Cow::Borrowed.
private theorem establishes_separator : Establishes program 4 body_4 Spec.borrowedLeft := by
  refine establishes_borrowed rfl (by unfold BodyStaticAdmittedV2; decide)
    (fun _ => rfl) rfl ?_
  intro cm hc id off n right hr
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl) ?_
  step_stmt
  step_stmt
  have stay := refsStayInCallerMem_of_refValid hr
  have valid := refsValidInMem_of_refValid hr
  refine runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
    rfl ?_ ?_ ?_) rfl
  · cases id <;> exact stay
  · change (refsValidInMem _ (.ref .shared bytes) (key id off n) && true) = true
    rw [valid]
    rfl
  · cases id <;> rfl

private abbrev knownWidth : Val :=
  .optionVal (some (.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩))

-- Compute size_of::<u64>(), then package it as Some. This execution
-- works both at the root and with the branch separator suspended.
private theorem width_run {entry : DefId} {link : Link} {cm : CallerMemory}
    {post : TerminalOut → Prop}
    (next : RunsV2 (entryProgForBody program entry) post (stackStateV2
      (callFrameV2 3 1 2 [.immediate (some knownWidth), .dead]
        link.dst link.target :: link.callers) cm (entryMemoryWithCaller cm))) :
    RunsV2 (entryProgForBody program entry) post
      (enter link 3 body_3 cm (entryMemoryWithCaller cm) []) := by
  refine runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_
  exact runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) next

private theorem establishes_width : Establishes program 3 body_3 Spec.width := by
  have adm : BodyStaticAdmittedV2 program body_3 = true := by
    unfold BodyStaticAdmittedV2
    decide
  refine ⟨rfl, adm, ?_⟩
  intro q hv
  have hi := PlainEntry.init (p := program) (id := 3) (fun _ => rfl) hv
  let ⟨hc, ha, _, _, _⟩ := hv
  have args := checkArgsMatchV2_nil_iff.mp ha
  rw [args] at hi
  have run : RunsV2 (entryProgForBody program 3)
      (fun o => o = .returned ⟨knownWidth, q.callerMem⟩)
      (enter root 3 body_3 q.callerMem (entryMemoryWithCaller q.callerMem) []) := by
    apply width_run
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl) rfl
  let ⟨_, result⟩ := execProgV2_of_runsV2 hi run
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq result
  refine ⟨hw, _, ?_, hb, hn, hp _ rfl⟩
  unfold Spec.width
  rw [args]

private abbrev widthTy : MirTy := .option (.int .isize false)

private theorem width_readable : Readable widthTy knownWidth (optionLayout .isize) :=
  readable_int_option .isize false _ rfl

private theorem width_borrow {m : MemoryState} {ls ls' : List LocalSlot}
    (hf : Fresh m)
    (hv : Trusted.MirSemantics.getElem? ls 14 = some (.immediate (some knownWidth)))
    (hw : Trusted.MirSemantics.setElem? ls 14 (.indirect (address m)) = some ls') :
    evalRvalueV2 body_2.locals ls m (.ref .shared widthTy)
      (.ref .shared ⟨14, []⟩) body_2.vtables =
      .ok (.ptr (pointer m), ls', spill m widthTy knownWidth (optionLayout .isize)) := by
  apply borrow_sound body_2 ls m (.ref .shared widthTy) 14
    (fun r => r = .ok (.ptr (pointer m), ls', spill m widthTy knownWidth (optionLayout .isize)))
  unfold borrow
  rw [show Trusted.MirSemantics.getElem? body_2.locals 14 = some widthTy from rfl, hv]
  dsimp only
  rw [ite_bool_true (show MirTy.beq (.ref .shared widthTy)
    (.ref .shared widthTy) = true from rfl),
    show layoutOfTyV2 widthTy = some (optionLayout .isize) from rfl]
  dsimp only
  rw [hw]
  exact ⟨⟨hf, width_readable⟩, rfl⟩

-- The debug assertion is disabled. Call fixed_width, borrow its option
-- for is_some, then free that local before reborrowing the original key.
private theorem establishes_branch : Establishes program 2 body_2 Spec.borrowedLeft := by
  have adm : BodyStaticAdmittedV2 program body_2 = true := by
    unfold BodyStaticAdmittedV2
    decide
  refine establishes_borrowed rfl adm (fun _ => rfl) rfl ?_
  intro cm hc id off n right hr
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine width_run (entry := 2) (link := ⟨?_, ?_, ?_⟩) ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (width_borrow (fresh_entry cm) rfl rfl) rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (option_isSome (load_option (fresh_entry cm) width_readable rfl rfl) rfl) rfl) ?_
  refine runsV2_step rfl ?_
  let lay := optionLayout .isize
  let bs := stored widthTy knownWidth
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl
    (deallocate_extend (fresh_entry cm) lay bs)) ?_
  step_stmt
  step_stmt
  let base := entryMemoryWithCaller cm
  have valid := valid_after (m := extend base lay bs false) hr
    (extra := [stackAlloc base lay bs false]) rfl
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl valid) rfl) ?_
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step rfl ?_
  have stay := refsStayInCallerMem_of_refValid hr
  have hv := refsValidInMem_of_refValid valid
  refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_) ?_
  · cases id <;> exact stay
  · change (refsValidInMem _ (.ref .shared bytes) (key id off n) && true) = true
    rw [hv]
    rfl
  · cases id <;> rfl
  · have restored := (restored_entry hc).extend_dead lay bs
    exact congrArg (fun c => TerminalOut.returned
      ⟨.adtVal 0 (.tuple [key id off n]), c⟩) (restored.extract _)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact establishes_compare.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact establishes_decoder.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact establishes_branch.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact establishes_width.safe
          | succ i =>
            cases i with
            | zero => injection h with he; subst he; exact establishes_separator.safe
            | succ _ => cases h
  · exact ⟨⟨body_0, rfl, rfl, fun q hv => (establishes_compare.2.2 q hv).2⟩,
      ⟨body_1, rfl, rfl, fun q hv => (establishes_decoder.2.2 q hv).2⟩,
      ⟨body_2, rfl, rfl, fun q hv => (establishes_branch.2.2 q hv).2⟩,
      ⟨body_3, rfl, rfl, fun q hv => (establishes_width.2.2 q hv).2⟩,
      ⟨body_4, rfl, rfl, fun q hv => (establishes_separator.2.2 q hv).2⟩⟩

end Proof
