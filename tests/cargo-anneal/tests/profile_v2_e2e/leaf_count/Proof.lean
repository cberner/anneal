-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Captured
import Spec
import Anneal.MirWp.TbGetter
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.MemLawsCodec
import Anneal.Redb.LeafCount

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp Anneal.MirWp.SharedBorrow Captured

private abbrev usize : MirTy := .int .isize false
private abbrev ptr : MirTy := .ref .shared ty_0
private abbrev fieldsList : List MirTy :=
  [.ref .shared (.slice (.int .i8 false)), .option usize, .option usize, usize]
private abbrev layout : StructLayout := ⟨381141564, 56, 3, [32, 0, 16, 48]⟩
private abbrev value (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private structure Input (q : Query) (aid : AllocId) (off : UInt64) (a : Allocation) (n : Nat) : Prop where
  args : q.args = [argument aid off]
  baseOk : InMemory (entryMemoryWithCaller q.callerMem) aid off.toNat 56 3 a
  decoded : decodeValV2 .little usize ((a.bytes.drop (off.toNat + 48)).take 8) =
    .ok (some (value n))
  valid : checkValV2 (value n) usize = true
  plain : tbBytesHaveNoProv ((a.bytes.drop (off.toNat + 48)).take 8) = true

private theorem shape : PlainStruct layout fieldsList ⟨56,3⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

private theorem scalar {bs : List AllocByte} {v : Val} (len : bs.length = 8)
    (h : decodeValV2 .little usize bs = .ok (some v)) :
    ∃ n, v = value n ∧ checkValV2 (value n) usize = true := by
  cases raw : initBytes? bs with
  | none =>
    change decodeVal .little usize bs = _ at h
    unfold decodeVal at h
    dsimp only [usize] at h
    change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
      else match initBytes? bs with
      | none => .ok none
      | some bytes => match evalConstLit usize (.scalar (BitVec.ofNat 128 (decodeUInt .little bytes))) with
        | .ok val => .ok (some val)
        | .error k => .error k) = _ at h
    rw [len, raw] at h
    cases h
  | some bytes =>
    let ⟨dec, check⟩ := LeBytesBridge.decodeVal_int_of_initBytes? .little .isize false len raw
    change decodeVal .little (.int .isize false) bs = _ at h
    rw [dec] at h
    cases h
    exact ⟨_, rfl, check⟩

private theorem input {q : Query} (valid : ValidEntryArgsTb body_0 q) (plain : Spec.plainCount q) :
    ∃ aid off a n, Input q aid off a n := by
  let ⟨_, args, refs, _⟩ := valid
  change checkArgsMatchV2 q.args [ptr] = true at args
  let ⟨v, eq, hv⟩ := checkArgsMatchV2_singleton_inv args
  cases checkValV2_ref_iff.mp hv with
  | inr other =>
    cases other with
    | inl slice =>
      cases slice.1 with
      | inl arr => let ⟨_, bad⟩ := arr; cases bad
      | inr str => cases str
    | inr dyn => let ⟨_, bad⟩ := dyn.1; cases bad
  | inl thin =>
    let ⟨_, _, ⟨id, off, w⟩, arg, width⟩ := thin
    change w = .isize at width
    subst w v
    rw [eq] at refs
    have good := bool_and_left (bool_and_left (bool_and_left refs))
    let m := entryMemoryWithCaller q.callerMem
    have ref : refValidInMemTb m .shared ty_0 (.ptr ⟨id, off, .isize⟩) {} none [] =
        .ok () := by
      change (match refValidInMemTb m .shared ty_0 (.ptr ⟨id, off, .isize⟩) {} none [] with
        | .ok () => match tbEntryNestedRefsValid m ptr (.ptr ⟨id, off, .isize⟩) with
          | .ok () => true | .error _ => false
        | .error _ => false) = true at good
      cases e : refValidInMemTb m .shared ty_0 (.ptr ⟨id, off, .isize⟩) {} none [] with
      | error _ => rw [e] at good; cases good
      | ok _ => rfl
    let ⟨aid, a, vs, hid, ready, dec⟩ := SharedBorrow.fields shape ref
    change id = some aid at hid
    subst id
    let ⟨v, _, read⟩ := field_bytes (ix := 3) (off := 48) (ty := usize)
      (lay := ⟨8, 3⟩) dec rfl rfl rfl
    change decodeValV2 .little usize
      ((((a.bytes.drop off.toNat).take 56).drop 48).take 8) = _ at read
    rw [subfield (by decide : 48 + 8 ≤ 56)] at read
    have len := list_drop_take_len (off.toNat + 48) 8 a.bytes ready.bound
    let ⟨n, en, check⟩ := scalar len read
    subst v
    exact ⟨aid, off, a, n, eq, ready, read, check, plain _ _ _ eq rfl ready.find⟩

private theorem count_result {q : Query} {aid : AllocId} {off : UInt64} {a : Allocation} {n : Nat}
    (h : Input q aid off a n) : Spec.count q (value n) :=
  ⟨_, aid, a, h.args, rfl, h.baseOk.find, h.decoded⟩

private abbrev slots (arg : Val) (ret : Option Val) : List LocalSlot :=
  [.immediate ret, .immediate (some arg)]
private abbrev tags (c : Nat) : List TbTagVal := [.none, .ptrTag (some c)]
private abbrev call (s : StateTb) (arg : Val) (c i : Nat) (ret : Option Val) :=
  {s with frames := [FrameTb.mk 1
    {defId := 0, blockIdx := 0, stmtIdx := i, locals := slots arg ret} (tags c)]}
private abbrev countPlace : Place := ⟨1, [.deref, .field 3 usize]⟩

private theorem entry {q : Query} {aid : AllocId} {off : UInt64} {a : Allocation} {n : Nat}
    (valid : ValidEntryArgsTb body_0 q) (h : Input q aid off a n) :
    ∃ s r c, initStateTbWith program tbProgramMeta q =
        .ok (call s (argument aid off) c 0 none) ∧
      Shared s.tbState aid r c off.toNat 56 a.bytes.length ∧
      s.mem = entryMemoryWithCaller q.callerMem ∧ s.callerMem = q.callerMem := by
  let ⟨hc, _, refs, disjoint, owned⟩ := valid
  let arg := argument aid off
  let cm := q.callerMem
  let m := entryMemoryWithCaller cm
  rw [h.args] at refs disjoint owned
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 [ptr] [arg] []) = true :=
    disjoint rfl
  have heap : ownedTreeOkWithVTablesV2 [] m [ptr] [arg] = true := owned
  change entryRefsValidTb {} m 1 [ptr] [arg] [] = true at refs
  let ⟨r, c, s, ready, shared, mem, caller⟩ :=
    retag (ty := ty_0) (cm := cm) (size := 56) (off := off) (aid := aid)
      rfl h.baseOk.find h.baseOk.live (by decide) h.baseOk.bound
  refine ⟨s, r, c, ?_, shared, mem, caller⟩
  have begin := beginFrame (st := (rooted cm).tbState) (rooted_preserves cm).2.2
  unfold initStateTbWith
  rw [hc, h.args]
  change (if !entryRefsValidTb {} m 1 [ptr] [arg] [] ||
      !ownedTreeOkWithVTablesV2 [] m [ptr] [arg] then
      Except.error FaultKind.undefined
    else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 [ptr] [arg] []) then
      .error .undefined
    else match miriBeginFrame (rooted cm).tbState 1 with
      | .err _ _ => .error .undefined
      | .ok tb =>
        let st := {seed cm ty_0 arg with tbState := tb}
        match tbRetagParamsLoop {} st (some 1) 1 [ptr] [arg]
            [tbStampValFromRoots st.allocRootTags arg] [] with
        | .error k => .error k
        | .ok (s', ts) => .ok {s' with frames := [FrameTb.mk 1
            {defId := 0, blockIdx := 0, stmtIdx := 0, locals := slots arg none}
            (tbInitCallLocalTags 1 ts 0 body_0.locals)]}) = _
  rw [refs, heap, safe, begin]
  change (match tbRetagParamsLoop {} (seed cm ty_0 arg) (some 1) 1 [.ref .shared ty_0]
      [arg] [tbStampValFromRoots (seed cm ty_0 arg).allocRootTags arg] [] with
    | .error k => Except.error k
    | .ok (s', ts) => .ok {s' with frames := [FrameTb.mk 1
        {defId := 0, blockIdx := 0, stmtIdx := 0, locals := slots arg none}
        (tbInitCallLocalTags 1 ts 0 body_0.locals)]}) = _
  dsimp only at ready
  rw [ready]
  rfl

private theorem load {q : Query} {aid : AllocId} {off : UInt64} {a : Allocation} {n : Nat}
    (h : Input q aid off a n) :
    loadIndirectV2 (entryMemoryWithCaller q.callerMem) usize ⟨aid, off.toNat + 48⟩ =
      .ok (some (value n)) := by
  have aligned : isAligned a (off.toNat + 48) 3 = true := by
    unfold isAligned
    rw [show Nat.mod (off.toNat + 48) (Nat.pow 2 3) = Nat.mod off.toNat (Nat.pow 2 3)
      from Nat.add_mul_mod_self_left off.toNat 8 6]
    exact h.baseOk.aligned
  have read := readBytes_ok_of_alloc (place := ⟨aid, off.toNat + 48⟩)
    (size := 8) h.baseOk.find h.baseOk.live (nat_ble_true h.baseOk.bound) aligned
  unfold loadIndirectV2
  rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [read]
  exact h.decoded

private theorem projected {q : Query} {aid : AllocId} {off : UInt64} {a : Allocation} {n : Nat}
    (hc : validCallerMemory q.callerMem = true) (h : Input q aid off a n) :
    let m := entryMemoryWithCaller q.callerMem
    let locals := slots (argument aid off) none
    readPlaceV2 body_0.locals locals m false countPlace = .ok (usize, some (value n), locals, m) := by
  let m := entryMemoryWithCaller q.callerMem
  let locals := slots (argument aid off) none
  have small : off.toNat + 48 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 48 ≤ 56) _) h.baseOk.bound)
      (entryMemoryWithCaller_bytes_lt _ hc h.baseOk.find)
  change (match findAllocation aid m.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if !isAligned b off.toNat 3 || (true && (!b.live || !isInBounds b off.toNat 56)) ||
          (false && Nat.blt 0 8 && !b.live) || !Nat.blt (off.toNat + 48) (Nat.pow 2 64)
        then .error .undefined
      else match loadIndirectV2 m usize ⟨aid, off.toNat + 48⟩ with
        | .error k => .error k
        | .ok v => .ok (usize, v, locals, m)) = _
  have find : findAllocation aid m.allocations = some a := h.baseOk.find
  rw [find]
  dsimp only
  have bound : isInBounds a off.toNat 56 = true := nat_ble_true h.baseOk.bound
  rw [h.baseOk.aligned, h.baseOk.live, bound, nat_blt_true small]
  have read : loadIndirectV2 m usize ⟨aid, off.toNat + 48⟩ = _ := load h
  rw [read]
  rfl

private theorem operand {q : Query} {aid r c : Nat} {off : UInt64} {a : Allocation} {n : Nat}
    {s : StateTb} (hc : validCallerMemory q.callerMem = true) (h : Input q aid off a n)
    (mem : s.mem = entryMemoryWithCaller q.callerMem)
    (shared : Shared s.tbState aid r c off.toNat 56 a.bytes.length) :
    let ls := slots (argument aid off) none
    ∃ tb, evalOperandToSlotTb body_0.locals ls (tags c) s (.copy countPlace) =
      .ok (usize, some (value n), .none, ls, tags c, {s with tbState := tb}) ∧
      Protected tb aid r c := by
  let ls := slots (argument aid off) none
  let start := off.toNat + 48
  let ⟨tb, touched, allowed⟩ := access (start := start) (width := 8) (st := s)
    shared (Nat.le_add_right _ _) (by decide) (Nat.le_refl _)
  have prov : tbCheckMemProvOk s.mem aid start 8 usize (value n) = true := by
    unfold tbCheckMemProvOk
    rw [mem, h.baseOk.find]
    exact h.plain
  have read : readPlaceV2 body_0.locals ls s.mem false countPlace =
      .ok (usize, some (value n), ls, s.mem) := by rw [mem]; exact projected hc h
  have commit : tbCommitMemRead s s.mem usize aid start (some c) (some (value n)) false =
      .ok (.none, {s with tbState := tb}) := by
    unfold tbCommitMemRead
    rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [touched]
    dsimp only
    rw [prov]
    rfl
  refine ⟨tb, ?_, allowed⟩
  change (match readPlaceV2 body_0.locals ls s.mem false countPlace with
    | .error k => Except.error k
    | .ok (ty, opt, locals, m) =>
      match tbCommitMemRead s m ty aid start (some c) opt false with
      | .error k => .error k
      | .ok (tv, st) => .ok (ty, opt, tv, locals, tags c, st)) = _
  rw [read]
  dsimp only
  rw [commit]

private abbrev getter : Rvalue := .use (.copy countPlace)

private theorem first {q : Query} {aid r c : Nat} {off : UInt64} {a : Allocation} {n : Nat}
    {s : StateTb} (hc : validCallerMemory q.callerMem = true) (h : Input q aid off a n)
    (mem : s.mem = entryMemoryWithCaller q.callerMem)
    (shared : Shared s.tbState aid r c off.toNat 56 a.bytes.length) :
    let arg := argument aid off
    ∃ tb, evalStepTbWith program tbProgramMeta 0 (call s arg c 0 none) =
      .step (call {s with tbState := tb} arg c 1 (some (value n))) ∧
      Protected tb aid r c := by
  let arg := argument aid off
  let t := call s arg c 0 none
  let ls := slots arg none
  let ⟨tb, read, ready⟩ := operand (s := t) hc h mem shared
  let u := {t with tbState := tb}
  have rhs : evalRvalueTb {} (some 0) body_0.locals ls (tags c) t usize getter [] =
      .ok (value n, .none, ls, tags c, u) := by
    unfold evalRvalueTb
    dsimp only [getter]
    rw [read]
    rfl
  let ls' := slots arg (some (value n))
  have write : writePlaceDestTb ls (tags c) u ⟨.local 0, none⟩ usize (value n) .none =
      .ok (ls', tags c, u) := by
    have hv : writePlaceDestV2 ls u.mem (.local 0) usize (value n) = .ok (ls', u.mem) :=
      writePlaceDestV2_immediate_ok h.valid rfl rfl
    unfold writePlaceDestTb
    dsimp only
    rw [hv]
    rfl
  let dest := PlaceDestTb.mk (.local 0) none
  let f := FrameTb.mk 1 {defId := 0, blockIdx := 0, stmtIdx := 0, locals := ls} (tags c)
  have stmt : evalStatementTb {} body_0 f [] t (.assign ⟨0, []⟩ getter) =
      .step (call {s with tbState := tb} arg c 1 (some (value n))) := by
    change (match evalRvalueTb {} (some 0) body_0.locals ls (tags c) t usize getter [] with
      | .error k => StepResult.fault k
      | .ok (v, tv, locals, ts, st) =>
        match writePlaceDestTb locals ts st dest usize v tv with
        | .error k => .fault k
        | .ok (locals', ts', st') => .step {st' with frames := [FrameTb.mk 1
            {defId := 0, blockIdx := 0, stmtIdx := 1, locals := locals'} ts']}) = _
    rw [rhs]
    dsimp only [dest]
    rw [write]
  refine ⟨tb, ?_, ready⟩
  unfold evalStepTbWith
  change (match tbContinueStep (evalStatementTb {} body_0 f [] t (.assign ⟨0, []⟩ getter)) with
    | .step st => StepResult.step st
    | .done (out, _) => .done out
    | .fault k => .fault k) = _
  rw [stmt]
  rfl

private theorem last {q : Query} {aid r c : Nat} {off : UInt64} {a : Allocation} {n : Nat}
    {s : StateTb} (hc : validCallerMemory q.callerMem = true) (h : Input q aid off a n)
    (mem : s.mem = entryMemoryWithCaller q.callerMem) (caller : s.callerMem = q.callerMem)
    (ready : Protected s.tbState aid r c) :
    evalStepTbWith program tbProgramMeta 0 (call s (argument aid off) c 1 (some (value n))) =
      .done (.returned ⟨value n, q.callerMem⟩) := by
  let arg := argument aid off
  let ls := slots arg (some (value n))
  let t := call s arg c 1 (some (value n))
  have find : findAllocation aid t.mem.allocations = some a := by
    change findAllocation aid s.mem.allocations = _
    rw [mem]
    exact h.baseOk.find
  let ⟨tb, released⟩ := SharedBorrow.exit (st := t.tbState) ready find h.baseOk.live
  have clean : tbExitFrameAndClean t 1 ls = .ok {t with tbState := tb} := by
    unfold tbExitFrameAndClean
    rw [released]
    rfl
  have state : evalStepTbWithState program tbProgramMeta 0 t =
      .done (.returned ⟨value n, extractReturnMemoryV2 s.callerMem s.mem ls⟩,
        {t with frames := [], tbState := tb}) := by
    change (match tbExitFrameAndClean t 1 ls with
      | .error k => StepResult.fault k
      | .ok st => .done (TerminalOut.returned ⟨value n,
          extractReturnMemoryV2 st.callerMem st.mem ls⟩, {st with frames := []})) = _
    rw [clean]
  change evalStepTbWith program tbProgramMeta 0 t = _
  unfold evalStepTbWith
  rw [state, mem, caller, extractReturnMemoryV2_entryMemory, extractCallerMemory_entry _ hc]

theorem exact_num_pairs : Spec.exactCount program tbProgramMeta := by
  refine ⟨body_0, rfl, rfl, by decide, ?_⟩
  intro q valid plain
  let ⟨aid, off, a, n, h⟩ := input valid plain
  let ⟨s, r, c, start, shared, mem, caller⟩ := entry valid h
  let ⟨tb, copied, ready⟩ := first valid.1 h mem shared
  have returned := last (s := {s with tbState := tb}) valid.1 h mem caller ready
  let ⟨safe, finite, result⟩ := Run.exact_result start (.step copied (.done returned))
  exact ⟨safe, finite, value n, count_result h, result⟩

private theorem after_store {buf xs ys : List AllocByte} {off : Nat}
    (h : overwriteBytesAt buf off xs = some ys) : (ys.drop off).take xs.length = xs := by
  have extract : ∀ bs rest : List AllocByte, (bs ++ rest).take bs.length = bs := by
    intro bs rest
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (List.cons b) ih
  have drop : ∀ n : Nat, ∀ bs rest : List AllocByte, n ≤ bs.length →
      (bs.take n ++ rest).drop n = rest := by
    intro n
    induction n with
    | zero => intro bs rest _; rfl
    | succ k ih =>
      intro bs rest le
      cases bs with
      | nil => cases le
      | cons _ bs => exact ih bs rest (Nat.le_of_succ_le_succ le)
  unfold overwriteBytesAt at h
  cases test : Nat.ble (off + xs.length) buf.length with
  | false => rw [test] at h; cases h
  | true =>
    rw [test] at h
    cases h
    have le : off ≤ buf.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_ble_eq_true test)
    rw [List.append_assoc, drop _ _ _ le, extract]

private theorem enc_tail {buf out : List AllocByte} {off : Nat} {ty : MirTy} {v : Val}
    {offs : List Nat} {tys : List MirTy} {vs : List Val}
    (h : encodeStructFieldsV2 .little buf (off :: offs) (ty :: tys) (v :: vs) = .ok out) :
    ∃ mid, encodeStructFieldsV2 .little mid offs tys vs = .ok out := by
  rw [encodeStructFieldsV2] at h
  cases e : encodeValV2 .little ty v with
  | error _ => rw [e] at h; cases h
  | ok bs =>
    rw [e] at h
    dsimp only at h
    cases hit : overwriteBytesAt buf off bs with
    | none => rw [hit] at h; cases h
    | some mid => rw [hit] at h; exact ⟨mid, h⟩

private theorem no_provenance (bs : List UInt8) :
    tbBytesHaveNoProv (bs.map (fun b => .init b none)) = true := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem encode_count {bs : List AllocByte} {page k v : Val} {sv : ScalarVal}
    (h : encodeValV2 .little ty_0 (.tuple [page, k, v, .scalar sv]) = .ok bs) :
    tbBytesHaveNoProv ((bs.drop 48).take 8) = true ∧
    decodeValV2 .little usize ((bs.drop 48).take 8) = .ok (some (.scalar sv)) := by
  change (if !checkValV2 (.tuple [page, k, v, .scalar sv]) ty_0 then
      Except.error FaultKind.unsupported
    else encodeStructFieldsV2 .little (List.replicate 56 .uninit) [32, 0, 16, 48]
      fieldsList [page, k, v, .scalar sv]) = .ok bs at h
  have good : checkValV2 (.tuple [page, k, v, .scalar sv]) ty_0 = true := by
    cases test : checkValV2 (.tuple [page, k, v, .scalar sv]) ty_0 with
    | true => rfl
    | false => rw [test] at h; cases h
  have check : checkValV2 (.scalar sv) usize = true :=
    bool_and_left (bool_and_right (bool_and_right (bool_and_right good)))
  let ⟨bytes, enc, len, dec⟩ := Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int check
  change encodeValV2 .little usize (.scalar sv) = .ok bytes at enc
  change bytes.length = 8 at len
  have plain : tbBytesHaveNoProv bytes = true := by
    have hw : checkVal (.scalar sv) usize = true := check
    change (if !checkValV2 (.scalar sv) usize then Except.error FaultKind.unsupported
      else encodeVal .little usize (.scalar sv)) = .ok bytes at enc
    rw [check] at enc
    change encodeVal .little usize (.scalar sv) = .ok bytes at enc
    change (if !checkVal (.scalar sv) usize then Except.error FaultKind.unsupported
      else .ok ((encodeUInt .little 8 sv.bits.toNat).map (fun b => AllocByte.init b none))) =
        .ok bytes at enc
    rw [hw] at enc
    cases enc
    exact no_provenance _
  rw [good] at h
  change encodeStructFieldsV2 .little (List.replicate 56 .uninit) [32, 0, 16, 48]
    fieldsList [page, k, v, .scalar sv] = .ok bs at h
  let ⟨_, one⟩ := enc_tail h
  let ⟨_, two⟩ := enc_tail one
  let ⟨buf, lastField⟩ := enc_tail two
  change encodeStructFieldsV2 .little buf [48] [usize] [.scalar sv] = .ok bs at lastField
  rw [encodeStructFieldsV2, enc] at lastField
  dsimp only at lastField
  cases hit : overwriteBytesAt buf 48 bytes with
  | none => rw [hit] at lastField; cases lastField
  | some ys =>
    rw [hit] at lastField
    cases lastField
    have e := after_store hit
    rw [len] at e
    rw [e]
    exact ⟨plain, dec⟩

/-- Storing the constructor's result through the model's struct codec
ensures the count field is an ordinary integer even when the page itself
contains pointer provenance. The explicit getter precondition follows. -/
theorem stored_count {q : Query} {p : PtrVal} {aid : Nat} {a : Allocation}
    {page k v : Val} {sv : ScalarVal}
    (args : q.args = [.ptr p]) (id : p.allocId = some aid)
    (find : findAllocation aid q.callerMem.allocations = some a)
    (stored : encodeValV2 .little ty_0 (.tuple [page, k, v, .scalar sv]) =
      .ok ((a.bytes.drop p.offsetBytes.toNat).take 56)) :
    Spec.plainCount q ∧ Spec.count q (.scalar sv) := by
  have h := encode_count stored
  rw [subfield (by decide : 48 + 8 ≤ 56)] at h
  refine ⟨?_, p, aid, a, args, id, find, h.2⟩
  intro p' aid' a' args' id' find'
  rw [args] at args'
  cases args'
  rw [id] at id'
  cases id'
  rw [find] at find'
  cases find'
  exact h.1

private theorem count_unique {q : Query} {x y : Val}
    (left : Spec.count q x) (right : Spec.count q y) : x = y := by
  let ⟨_, _, _, args, id, find, dec⟩ := left
  let ⟨_, _, _, args', id', find', dec'⟩ := right
  rw [args] at args'
  cases args'
  rw [id] at id'
  cases id'
  rw [find] at find'
  cases find'
  rw [dec] at dec'
  cases dec'
  rfl

/-- For any valid borrow of an encoded constructor result, no separate
provenance assumption is required. The fourth field is returned intact. -/
theorem num_pairs_of_stored {q : Query} {p : PtrVal} {aid : Nat} {a : Allocation}
    {page k v : Val} {sv : ScalarVal}
    (valid : ValidEntryArgsTb body_0 q)
    (args : q.args = [.ptr p]) (id : p.allocId = some aid)
    (find : findAllocation aid q.callerMem.allocations = some a)
    (stored : encodeValV2 .little ty_0 (.tuple [page, k, v, .scalar sv]) =
      .ok ((a.bytes.drop p.offsetBytes.toNat).take 56)) :
    WellFormedTbWith program tbProgramMeta q ∧ ¬ DivergesTbWith program tbProgramMeta q ∧
      ∀ out, BehaviorTbWith program tbProgramMeta q out ↔
        out = .returned ⟨.scalar sv, q.callerMem⟩ := by
  let ⟨b, body, _, _, run⟩ := exact_num_pairs
  change some body_0 = some b at body
  have defn := Option.some.inj body
  subst b
  let ⟨plain, expected⟩ := stored_count args id find stored
  let ⟨safe, finite, result, isCount, behavior⟩ := run q valid plain
  rw [count_unique isCount expected] at behavior
  exact ⟨safe, finite, behavior⟩

/-- Compose the constructor's decoded-leaf postcondition with a getter
call on its stored result. The two calls may have different caller memories.
Only the canonical representation of the returned struct connects them. -/
theorem num_pairs_after_constructor {ctor : Program} {initial q : Query} {out : Out}
    {page k v : Val} {rows : List Anneal.Redb.Entry}
    {p : PtrVal} {aid : Nat} {a : Allocation}
    (post : SatisfiesPostV2 ctor initial (fun o => o = .returned ⟨.tuple [page, k, v,
      .scalar ⟨.isize, false, BitVec.ofNat 128 rows.length⟩], initial.callerMem⟩))
    (ran : BehaviorV2 ctor initial (.returned out))
    (valid : ValidEntryArgsTb body_0 q)
    (args : q.args = [.ptr p]) (id : p.allocId = some aid)
    (find : findAllocation aid q.callerMem.allocations = some a)
    (stored : encodeValV2 .little ty_0 out.ret = .ok ((a.bytes.drop p.offsetBytes.toNat).take 56)) :
    WellFormedTbWith program tbProgramMeta q ∧ ¬ DivergesTbWith program tbProgramMeta q ∧
      ∀ result, BehaviorTbWith program tbProgramMeta q result ↔
        result = .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 rows.length⟩, q.callerMem⟩ := by
  have eq := post.2 _ ran
  cases eq
  exact num_pairs_of_stored valid args id find stored

end Proof

namespace Regression

open Trusted.MirAst Trusted.MirSemantics Captured

-- One live LeafAccessor with widths None, an empty slice, and a zero
-- count. The sole difference is the provenance of byte 48.
private abbrev zero : AllocByte := .init 0 none
private abbrev bs (prov : Option AllocId) : List AllocByte :=
  List.replicate 32 zero ++ [.init 1 none] ++ List.replicate 15 zero ++
  [.init 0 prov] ++ List.replicate 7 zero
private abbrev arg : Val := .ptr ⟨some 1, 0, .isize⟩
private abbrev q (prov : Option AllocId) : Query :=
  ⟨[arg], ⟨[⟨1, 3, .shared, bs prov, true⟩]⟩⟩

theorem needs_plain_count :
    ValidEntryArgsTb body_0 (q (some 1)) ∧
    ¬ Spec.plainCount (q (some 1)) ∧
    ¬ WellFormedTbWith program tbProgramMeta (q (some 1)) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_, ?_⟩
  · intro h
    have bad : false = true :=
      h ⟨some 1, 0, .isize⟩ 1 ⟨1, 3, .shared, bs (some 1), true⟩ rfl rfl rfl
    cases bad
  · intro safe
    have step : (match initStateTbWith program tbProgramMeta (q (some 1)) with
      | .ok s => evalStepTbWith program tbProgramMeta 0 s
      | .error k => .fault k) = .fault .unsupported := rfl
    let ⟨s, init, _⟩ := safe.1
    rw [init] at step
    apply safe.2 .unsupported
    unfold ReachesResultTbWith
    rw [init]
    exact ⟨s, .refl _, 0, rfl, step⟩

theorem plain_example : (match initStateTbWith program tbProgramMeta (q none) with
  | .ok s => match evalStepTbWith program tbProgramMeta 0 s with
    | .step s' => evalStepTbWith program tbProgramMeta 0 s'
    | result => result
  | .error k => .fault k) =
  .done (.returned ⟨.scalar ⟨.isize, false, 0⟩, (q none).callerMem⟩) := by
  -- Check the concrete bytes here and use the step lemmas to avoid
  -- reducing the full Tree Borrows state twice.
  have valid : ValidEntryArgsTb body_0 (q none) :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
  have h : Proof.Input (q none) 1 0 ⟨1, 3, .shared, bs none, true⟩ 0 :=
    ⟨rfl, ⟨rfl, rfl, by decide, rfl⟩, rfl, rfl, rfl⟩
  let ⟨s, r, c, start, shared, mem, caller⟩ := Proof.entry valid h
  let ⟨tb, copied, ready⟩ := Proof.first valid.1 h mem shared
  have returned := Proof.last (s := {s with tbState := tb}) valid.1 h mem caller ready
  simp only [start, copied]
  exact returned

end Regression
