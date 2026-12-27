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
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirSymExec.V2.Program.Result
import Anneal.MirWp
import Anneal.Redb.Mutation
import Anneal.Redb.Retained
import Init.Data.List.TakeDrop

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured

-- Each summary works at entry and under another frame. Restored includes
-- the caller's memory and any dead stack slots left by earlier calls.
-- Arguments follow the Rust order. The first two words n and a count
-- entries and payload bytes. The options k and v specify column widths.
-- The last word z, where present, is the page size.

noncomputable abbrev M := intWidthModulus .isize
noncomputable abbrev word := unsigned .isize
noncomputable abbrev uint := MirTy.int .isize false
noncomputable abbrev opt := MirTy.option uint

noncomputable abbrev used := checkedSum .isize
abbrev four := BitVec.ofNat 128 4

-- Borrow each option for is_none, then use charge_scaled to sum the
-- four-byte header and the two offset arrays before adding the payload.
-- Each checked operation may abort. Since all terms are nonnegative, an
-- intermediate overflow also means the final mathematical sum is too big.
theorem required_frame (i : Nat)
    {cm : CallerMemory} {m : MemoryState} (hcm : Restored cm m)
    {n a : BitVec 128} {k v : Option Val}
    (hn : n.toNat < M) (ha : a.toNat < M)
    (hk : checkValV2 (.optionVal k) opt = true)
    (hv : checkValV2 (.optionVal v) opt = true) :
    Contract (entryProgForBody program i) 7 body_7 cm m
      [word n, word a, .optionVal k, .optionVal v]
      (used cm (Spec.size n.toNat a.toNat k v)) := by
  intro link post h
  have hw : four.toNat < M := by decide
  apply segment_sound (stop := atReturn (entryProgForBody program i)) (fuel := 96)
  refine ⟨rfl, borrow_none (Restored.prefix hcm) hk (fun sp => ?_)⟩
  apply charge_scaled k.isSome [Spec.offsets n.toNat v, a.toNat] hn hw hw sp h <;>
    intro prev hp h₁ <;> refine ⟨rfl, borrow_none sp hv (fun sp' => ?_)⟩ <;>
    apply charge_scaled v.isSome [a.toNat] hn hw hp sp' h₁ <;>
    intro next hnext h₂ <;> refine ⟨rfl, unsigned_ok ha, ?_⟩ <;>
    apply finish_add sp' hnext ha h₂ <;> intro hret <;>
    refine ⟨scalar_ok _ _, ?_⟩ <;> apply close_frame hret <;>
    first | rfl | apply cleanup_pair hcm <;> rfl

def Decision (id : Nat) (body : Body) (rule : Nat → Nat → Nat → Bool) : Prop :=
  ∀ (i : Nat) {cm : CallerMemory} {m : MemoryState}, Restored cm m →
  ∀ {n a z : BitVec 128} {k v : Option Val},
    n.toNat < M → a.toNat < M → z.toNat < M →
    checkValV2 (.optionVal k) opt = true →
    checkValV2 (.optionVal v) opt = true →
    let bytes := Spec.size n.toNat a.toNat k v
    Contract (entryProgForBody program i) id body cm m
      [word n, word a, .optionVal k, .optionVal v, word z]
      (Spec.outcome cm bytes (.bool (rule n.toNat bytes z.toNat)))

noncomputable abbrev three := BitVec.ofNat 128 3

theorem merge_frame : Decision 5 body_5 Spec.merge := by
  intro i cm m hcm n a z k v hn ha hz hk hv bytes link post h
  have args := ((((PlainArgs.nil m).optInt hv).optInt hk).uint ha).uint hn
  apply segment_sound (stop := reached 7) (fuel := 12)
  apply checked_direct (w := .isize) (fuel := 18) args
    (required_frame i hcm hn ha hk hv) h <;>
    first | rfl | exact scalar_ok _ _ | intro mem hm hf hr
  refine ⟨scalar_ok _ _, unsigned_ok hz, rfl, rfl,
    div_unsigned hz (y := three) (by decide) (by decide), scalar_ok _ _,
    lt_unsigned (fits_pack _ _) (fits_pack _ _), rfl, ?_⟩
  have hy : z.toNat / 3 < M := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hz
  apply close_frame (compare_packed (fun x y => decide (x < y)) hf hy hr) <;>
    first | rfl | apply cleanup_now hm <;> rfl

theorem args_inv {vs : List Val} {ts : List MirTy}
    (h : checkArgsMatchV2 vs (uint :: uint :: opt :: opt :: ts) = true) :
    ∃ n a k v rest,
      vs = word n :: word a :: .optionVal k :: .optionVal v :: rest ∧
      n.toNat < M ∧ a.toNat < M ∧ checkValV2 (.optionVal k) opt = true ∧
      checkValV2 (.optionVal v) opt = true ∧ checkArgsMatchV2 rest ts = true := by
  let ⟨_, _, e₀, h₀, t₀⟩ := checkArgsMatchV2_cons_iff.mp h
  let ⟨_, _, e₁, h₁, t₁⟩ := checkArgsMatchV2_cons_iff.mp t₀
  let ⟨_, _, e₂, h₂, t₂⟩ := checkArgsMatchV2_cons_iff.mp t₁
  let ⟨_, _, e₃, h₃, ht⟩ := checkArgsMatchV2_cons_iff.mp t₂
  let ⟨n, en, hn⟩ := unsigned_inv h₀
  let ⟨a, ea, ha⟩ := unsigned_inv h₁
  let ⟨k, ek, hk⟩ := option_inv h₂
  let ⟨v, ev, hv⟩ := option_inv h₃
  exact ⟨n, a, k, v, _, by rw [e₀, e₁, e₂, e₃, en, ea, ek, ev],
    hn, ha, hk, hv, ht⟩

theorem required_ok : Establishes program 7 body_7 Spec.required := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hargs : checkArgsMatchV2 q.args [uint, uint, opt, opt] = true := hq.2.1
  let ⟨n, a, k, v, _, he, hn, ha, hk, hv, ht⟩ := args_inv hargs
  rw [checkArgsMatchV2_nil_iff.mp ht] at he
  refine ⟨used q.callerMem (Spec.size n.toNat a.toNat k v), ?_, ?_⟩
  · unfold Spec.required
    rw [he]
    unfold used
    rw [checkedSum_eq]
    rfl
  · rw [he]
    exact required_frame 7 (restored_entry hq.1) hn ha hk hv

theorem decision_ok (id : Nat) (b : Body) (rule : Nat → Nat → Nat → Bool)
    (hb : Trusted.MirSemantics.getElem? program.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 program b = true)
    (ht : (b.locals.drop 1).take b.argumentCount =
      [uint, uint, opt, opt, uint])
    (hi : PlainEntry program id b) (run : Decision id b rule) :
    Establishes program id b (Spec.decision rule) := by
  apply by_contract hb hadm hi
  intro q hq
  have hargs := hq.2.1
  rw [ht] at hargs
  let ⟨n, a, k, v, _, he, hn, ha, hk, hv, hr⟩ := args_inv hargs
  let ⟨_, et, hx⟩ := checkArgsMatchV2_singleton_inv hr
  let ⟨z, ez, hz⟩ := unsigned_inv hx
  rw [et, ez] at he
  let bytes := Spec.size n.toNat a.toNat k v
  refine ⟨Spec.outcome q.callerMem bytes (.bool (rule n.toNat bytes z.toNat)),
    ?_, ?_⟩
  · unfold Spec.decision
    rw [he]
    rfl
  · rw [he]
    exact run id (restored_entry hq.1) hn ha hz hk hv

theorem merge_ok : Establishes program 5 body_5 (Spec.decision Spec.merge) :=
  decision_ok 5 body_5 Spec.merge rfl (by unfold BodyStaticAdmittedV2; decide)
    rfl (fun _ => rfl) merge_frame

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : Establishes program i b model) {name : String} (he : b.identity = name) :
    Spec.exactResult program i name model :=
  ⟨b, h.1, he, fun q hv => (h.2.2 q hv).2⟩

abbrev ptr (aid : AllocId) (off : UInt64) : PtrVal := ⟨some aid, off, .isize⟩
abbrev loc (aid : AllocId) (off : UInt64) : MemPlace := ⟨aid, off.toNat⟩
noncomputable abbrev receiver (tag : Nat) := MirTy.struct_ ⟨tag, 8, 3, [0, 8]⟩ [uint, .unit]
noncomputable abbrev indexes := MirTy.slice uint
abbrev view (a : Allocation) (off : UInt64) (size : Nat) :=
  (a.bytes.drop off.toNat).take size

structure Window (m : MemoryState) (aid : AllocId) (off : UInt64)
    (size : Nat) (a : Allocation) : Prop where
  found : findAllocation aid m.allocations = some a
  live : a.live = true
  bounds : isInBounds a off.toNat size = true
  aligned : isAligned a off.toNat 3 = true

variable {m : MemoryState} {aid : AllocId} {off : UInt64}
  {size : Nat} {a : Allocation}

theorem Window.load (h : Window m aid off size a) {ty : MirTy}
    (hl : layoutOfTyV2 ty = some ⟨size, 3⟩) :
    loadIndirectV2 m ty (loc aid off) =
      decodeValV2 profileV2TargetEndian ty (view a off size) := by
  unfold loadIndirectV2
  rw [hl]
  dsimp only
  rw [readBytes_ok_of_alloc h.found h.live h.bounds h.aligned]

-- These are the entry checks for a nonzero, eight-byte-aligned object.
noncomputable def checked (m : MemoryState) (ty : MirTy) (size : Nat)
    (id : Option AllocId) (off : UInt64) : Except FaultKind Unit :=
  match id with
  | none =>
    if Nat.beq off.toNat 0 || true then .error .undefined
    else if !Nat.beq (Nat.mod off.toNat 8) 0 then .error .undefined
    else .error .unsupported
  | some p =>
    match findAllocation p m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isInBounds a off.toNat size || !isAligned a off.toNat 3 then
        .error .undefined
      else
        match decodeValV2 profileV2TargetEndian ty (view a off size) with
        | .ok (some v) => recOwnedValidFromV2 m false [p] ty v
        | .ok none => .error .undefined
        | .error k => .error k

theorem ref_ok {v : Val} {ty : MirTy}
    (hr : refsValidInMem m (.ref .shared ty) v = true) :
    refValidInMem m .shared ty v = .ok () := by
  have h : (match refValidInMem m .shared ty v with
    | .ok () => true | .error _ => false) = true := by cases v <;> exact hr
  cases he : refValidInMem m .shared ty v with
  | ok u => cases u; rfl
  | error _ => rw [he] at h; cases h

theorem shape {v : Val} {ty : MirTy} (size : Nat)
    (hc : checkValV2 v (.ref .shared ty) = true)
    (hr : refsValidInMem m (.ref .shared ty) v = true)
    (hs : isUnsizedTy ty = false)
    (hf : MirTy.beq ty .fmtFormatter = false)
    (eq : ∀ id off, refValidInMem m .shared ty (.ptr ⟨id, off, .isize⟩) =
      checked m ty size id off) :
    ∃ aid off a x, v = .ptr (ptr aid off) ∧ Window m aid off size a ∧
      decodeValV2 profileV2TargetEndian ty (view a off size) = .ok (some x) := by
  let ⟨⟨id, off, w⟩, ev, ew⟩ :=
    (checkValV2_ref_sized_iff hs (by rw [hf]; rfl)).mp hc
  change w = .isize at ew
  subst w v
  have h := ref_ok hr
  rw [eq] at h
  cases id with
  | none => unfold checked at h; rw [Bool.or_true] at h; cases h
  | some p =>
    dsimp only [checked] at h
    cases ha : findAllocation p m.allocations with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      dsimp only at h
      let ⟨hb, hd⟩ := V2Memory.Internal.ite_err_eq_ok h
      have hw : Window m p off size a := by
        cases hl : a.live <;> cases hc : isInBounds a off.toNat size <;>
          cases hal : isAligned a off.toNat 3 <;>
          first | exact ⟨ha, hl, hc, hal⟩ | rw [hl, hc, hal] at hb; cases hb
      cases ex : decodeValV2 profileV2TargetEndian ty (view a off size) with
      | error _ => rw [ex] at hd; cases hd
      | ok optVal =>
        rw [ex] at hd
        cases optVal with
        | none => cases hd
        | some x => exact ⟨p, off, a, x, rfl, hw, ex⟩

theorem word_inv {bs : List AllocByte} {v : Val}
    (hd : decodeValV2 profileV2TargetEndian uint bs = .ok (some v)) :
    ∃ x, v = word x ∧ x.toNat < M := by
  change decodeVal profileV2TargetEndian uint bs = .ok (some v) at hd
  unfold decodeVal at hd
  dsimp only at hd
  let ⟨_, h⟩ := V2Memory.Internal.ite_err_eq_ok hd
  cases hi : initBytes? bs with
  | none => rw [hi] at h; cases h
  | some raw =>
    rw [hi] at h
    dsimp only [evalConstLit, uint] at h
    split at h
    · cases h
    · let n := BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)
      cases e : truncateBits .isize n != n with
      | true =>
        rw [show (truncateBits .isize n != n) = true from e] at h
        cases h
      | false =>
        rw [e] at h
        injection h with h
        injection h with h
        refine ⟨_, h.symm, ?_⟩
        rw [toNat_truncateBits]
        exact Nat.mod_lt _ (intWidth_modulus_pos .isize)

abbrev Decode := Except FaultKind (Option Val)
abbrev DecodeList := Except FaultKind (Option (List Val))

def joinField (x : Decode) (xs : DecodeList) : DecodeList :=
  match x, xs with
  | .error k, _ => .error k
  | _, .error k => .error k
  | .ok none, _ => .ok none
  | _, .ok none => .ok none
  | .ok (some v), .ok (some vs) => .ok (some (v :: vs))

def structOf (fields : DecodeList) : Decode :=
  match fields with
  | .error k => .error k
  | .ok none => .ok none
  | .ok (some vs) => .ok (some (.tuple vs))

theorem two_fields {x y : Decode} {v : Val}
    (h : structOf (joinField x (joinField y (.ok (some [])))) = .ok (some v)) :
    ∃ a b, v = .tuple [a, b] ∧ x = .ok (some a) ∧ y = .ok (some b) := by
  cases x with
  | error _ => cases h
  | ok ox =>
    cases y with
    | error _ => cases ox <;> cases h
    | ok oy =>
      cases ox with
      | none => cases oy <;> cases h
      | some a =>
        cases oy with
        | none => cases h
        | some b => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

theorem pair_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian Spec.pair bs = .ok (some v)) :
    ∃ n a, v = .tuple [word n, word a] ∧ n.toNat < M ∧ a.toNat < M := by
  change (if !Nat.beq bs.length 16 then Except.error FaultKind.unsupported
    else structOf (joinField (decodeValV2 profileV2TargetEndian uint (bs.take 8))
      (joinField (decodeValV2 profileV2TargetEndian uint ((bs.drop 8).take 8))
        (.ok (some []))))) = _ at h
  let ⟨_, hd⟩ := V2Memory.Internal.ite_err_eq_ok h
  let ⟨_, _, eq, hx, hy⟩ := two_fields hd
  let ⟨n, en, hn⟩ := word_inv hx
  let ⟨a, ea, ha⟩ := word_inv hy
  exact ⟨n, a, by rw [eq, en, ea], hn, ha⟩

theorem receiver_inv {tag : Nat} {bs : List AllocByte} {v : Val}
    (hlay : layoutOfTyV2 (receiver tag) = some ⟨8,3⟩)
    (h : decodeValV2 profileV2TargetEndian (receiver tag) bs = .ok (some v)) :
    ∃ z, decodeValV2 profileV2TargetEndian uint bs = .ok (some (word z)) ∧ z.toNat < M := by
  unfold receiver at h hlay
  rw [decodeValV2, hlay] at h
  change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
    else structOf (joinField (decodeValV2 profileV2TargetEndian uint (bs.take 8))
      (joinField (decodeValV2 profileV2TargetEndian .unit ((bs.drop 8).take 0))
        (.ok (some []))))) = _ at h
  let ⟨hl, hd⟩ := V2Memory.Internal.ite_err_eq_ok h
  let ⟨_, _, _, hx, _⟩ := two_fields hd
  rw [Bool.not_eq_false'] at hl
  have len : bs.length = 8 := Nat.eq_of_beq_eq_true hl
  rw [List.take_of_length_le (Nat.le_of_eq len)] at hx
  let ⟨z, hz, hbound⟩ := word_inv hx
  exact ⟨z, by rw [hx, hz], hbound⟩

theorem read_pair {cm : CallerMemory} {v : Val}
    (hc : checkValV2 v (.ref .shared Spec.pair) = true)
    (hr : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared Spec.pair) v = true) :
    ∃ p o n a, v = .ptr (ptr p o) ∧ n.toNat < M ∧ a.toNat < M ∧
      loadIndirectV2 (entryMemoryWithCaller cm) Spec.pair (loc p o) =
        .ok (some (.tuple [word n, word a])) := by
  let ⟨p, o, a, x, ev, hw, hd⟩ := shape 16 hc hr rfl rfl
    (fun id _ => by cases id <;> rfl)
  let ⟨n, payload, eq, hn, ha⟩ := pair_inv hd
  refine ⟨p, o, n, payload, ev, hn, ha, ?_⟩
  rw [hw.load rfl, hd, eq]

local macro "step_stmt" : tactic =>
  `(tactic| (refine runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_; try dsimp only))

theorem copy_value {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
    {op : Operand} {vts : List VTableDesc} {v : Val} {ty : MirTy}
    (h : MirTy.beq ty ty = true)
    (read : evalOperandToSlotV2 tys ls m op = .ok (ty, some v, ls, m)) :
    evalRvalueV2 tys ls m ty (.use op) vts = .ok (v, ls, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [read]
  dsimp only
  rw [h]
  rfl

theorem check_pair {n a : BitVec 128} (hn : n.toNat < M) (ha : a.toNat < M) :
    checkValV2 (.tuple [word n, word a]) Spec.pair = true := by
  change (checkValV2 (word n) uint && (checkValV2 (word a) uint && true)) = true
  rw [unsigned_ok hn, unsigned_ok ha]
  rfl

abbrev valSlot (v : Val) := LocalSlot.immediate (some v)

theorem load_pair {m : MemoryState} {aid : AllocId} {off : UInt64} {v : Val} (xs : Val)
    (hl : loadIndirectV2 m Spec.pair (loc aid off) = .ok (some v)) :
    let ls := [.immediate none, valSlot (.ptr (ptr aid off)), valSlot xs]
    evalOperandToSlotV2 body_2.locals ls m (.copy ⟨1, [.deref]⟩) =
      .ok (Spec.pair, some v, ls, m) := by
  intro ls
  change (match loadIndirectV2 m Spec.pair (loc aid off) with
    | .error k => Except.error k
    | .ok val => .ok (Spec.pair, val, ls, m)) = _
  rw [hl]

theorem retained_ok : Establishes program 2 body_2 Spec.retained := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨v, _, he, hc, t⟩ := checkArgsMatchV2_cons_iff.mp hq.2.1
  let ⟨xs, ex, _⟩ := checkArgsMatchV2_singleton_inv t
  rw [ex] at he
  have hr := hq.2.2.1
  rw [he] at hr
  let ⟨p, o, n, a, ev, hn, ha, hl⟩ := read_pair hc (bool_and_left hr)
  rw [ev] at he
  refine ⟨.returned ⟨.tuple [word n, word a], q.callerMem⟩, ?_, ?_⟩
  · unfold Spec.retained
    rw [he]
    dsimp only [Spec.read, ptr, loc]
    unfold loc at hl
    rw [hl]
  · rw [he]
    intro link post h
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (copy_value rfl (load_pair xs hl))
      (writePlaceDestV2_immediate_ok (check_pair hn ha) rfl rfl)) ?_
    apply close_frame h <;> first | rfl | apply cleanup_now (restored_entry hq.1) <;> rfl

theorem page_ok : Establishes program 4 body_4 Spec.pageSize := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨_, he, hc⟩ := checkArgsMatchV2_singleton_inv hq.2.1
  let ⟨z, ev, hz⟩ := unsigned_inv hc
  rw [ev] at he
  refine ⟨.returned ⟨word z, q.callerMem⟩, ?_, ?_⟩
  · unfold Spec.pageSize
    rw [he]
  · rw [he]
    intro link post h
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (unsigned_ok hz) rfl rfl)) ?_
    apply close_frame h <;> first | rfl | apply cleanup_now (restored_entry hq.1) <;> rfl

theorem variable_ok : Establishes program 3 body_3 (Spec.fixed none) := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have he := checkArgsMatchV2_nil_iff.mp hq.2.1
  refine ⟨.returned ⟨.optionVal none, q.callerMem⟩, ?_, ?_⟩
  · unfold Spec.fixed
    rw [he]
  · rw [he]
    intro link post h
    step_stmt
    apply close_frame h <;> first | rfl | apply cleanup_now (restored_entry hq.1) <;> rfl

theorem fixed_ok : Establishes program 6 body_6 (Spec.fixed Spec.knownWidth) := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have he := checkArgsMatchV2_nil_iff.mp hq.2.1
  refine ⟨.returned ⟨.optionVal Spec.knownWidth, q.callerMem⟩, ?_, ?_⟩
  · unfold Spec.fixed
    rw [he]
  · rw [he]
    intro link post h
    step_stmt
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    step_stmt
    step_stmt
    apply close_frame h <;> first | rfl | apply cleanup_now (restored_entry hq.1) <;> rfl

-- The two specializations have different receiver identities, but the
-- same page-size field at offset zero and a zero-size PhantomData field.
def ReceiverId (tag : Nat) : Prop := tag = 1518699022 ∨ tag = 3476170625

theorem Window.field {tag : Nat} {z : BitVec 128} (ht : ReceiverId tag) (h : Window m aid off 8 a)
    (ls : List LocalSlot)
    (hd : decodeValV2 profileV2TargetEndian uint (view a off 8) = .ok (some (word z))) :
    readDerefProjectedV2 ls m true (receiver tag) (.immediate (some (.ptr (ptr aid off))))
      [.field 0 uint] = .ok (uint, some (word z), ls, m) := by
  have eq : readDerefProjectedV2 ls m true (receiver tag)
      (.immediate (some (.ptr (ptr aid off)))) [.field 0 uint] =
      (match findAllocation aid m.allocations with
      | none => Except.error FaultKind.undefined
      | some b =>
        if !isAligned b off.toNat 3 ||
          (true && (!b.live || !isInBounds b off.toNat 8)) ||
          (!true && Nat.blt 0 8 && !b.live) ||
          !Nat.blt (off.toNat + 0) (Nat.pow 2 64) then .error .undefined
        else match loadIndirectV2 m uint (loc aid off) with
          | .error k => .error k
          | .ok ov => .ok (uint, ov, ls, m)) := by
    cases ht <;> subst tag <;> rfl
  rw [eq, h.found]
  dsimp only
  have bound : off.toNat + 0 < Nat.pow 2 64 := off.toBitVec.isLt
  rw [h.aligned, h.live, h.bounds, nat_blt_true bound]
  rw [h.load rfl, hd]
  rfl

theorem read_receiver {tag : Nat} (ht : ReceiverId tag) {v : Val}
    (hc : checkValV2 v (.ref .shared (receiver tag)) = true)
    (hr : refsValidInMem m (.ref .shared (receiver tag)) v = true) :
    ∃ p o a z, v = .ptr (ptr p o) ∧ Window m p o 8 a ∧
      decodeValV2 profileV2TargetEndian uint (view a o 8) = .ok (some (word z)) ∧
      z.toNat < M := by
  let ⟨p, o, a, x, ev, hw, hd⟩ := shape 8 hc hr
    (by cases ht <;> subst tag <;> rfl) (by cases ht <;> subst tag <;> rfl)
    (fun id _ => by cases ht <;> subst tag <;> cases id <;> rfl)
  let ⟨z, hz, bound⟩ := receiver_inv (by cases ht <;> subst tag <;> rfl) hd
  exact ⟨p, o, a, z, ev, hw, hz, bound⟩

theorem suffix_disjoint {xs ys : List (Bool × AllocId × Nat × Nat)}
    (h : spansPairwiseDisjoint (xs ++ ys) = true) :
    spansPairwiseDisjoint ys = true := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih (bool_and_right h)

noncomputable abbrev paramTys : List MirTy := [.ref .shared Spec.pair, .ref .shared indexes]

def PlanRun (id : Nat) (b : Body) (width : Option Val) : Prop :=
  ∀ (cm : CallerMemory), validCallerMemory cm = true →
    ∀ (aid : AllocId) (off : UInt64) (a : Allocation) (p : AllocId) (o : UInt64)
      (xs : Val) (n r z : BitVec 128),
    let m := entryMemoryWithCaller cm
    let access := Val.ptr (ptr p o)
    Window m aid off 8 a →
    decodeValV2 profileV2TargetEndian uint (view a off 8) = .ok (some (word z)) →
    loadIndirectV2 m Spec.pair (loc p o) = .ok (some (.tuple [word n, word r])) →
    n.toNat < M → r.toNat < M → z.toNat < M →
    checkValV2 xs (.ref .shared indexes) = true →
    refsValidInMem m (.ref .shared Spec.pair) access = true →
    refsValidInMem m (.ref .shared indexes) xs = true →
    spansPairwiseDisjoint (valueAccessSpansList m paramTys [access, xs]) = true →
    Contract (entryProgForBody program id) id b cm m [.ptr (ptr aid off), access, xs]
      (Spec.result cm width n r z)

theorem plan_ok {id : Nat} {b : Body} {tag : Nat} {width : Option Val}
    (hb : Trusted.MirSemantics.getElem? program.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 program b = true)
    (hi : PlainEntry program id b) (ht : ReceiverId tag)
    (htys : (b.locals.drop 1).take b.argumentCount = .ref .shared (receiver tag) :: paramTys)
    (run : PlanRun id b width) : Establishes program id b (Spec.plan width) := by
  apply by_contract hb hadm hi
  intro q hq
  have hargs := hq.2.1
  have hr := hq.2.2.1
  have disj := hq.2.2.2.1
  rw [htys] at hargs hr disj
  let ⟨helper, _, e, hh, t⟩ := checkArgsMatchV2_cons_iff.mp hargs
  let ⟨v, _, ev, hv, t'⟩ := checkArgsMatchV2_cons_iff.mp t
  let ⟨xs, ex, hx⟩ := checkArgsMatchV2_singleton_inv t'
  rw [ev, ex] at e
  rw [e] at hr disj
  let ⟨aid, off, a, z, eh, hw, hd, hz⟩ := read_receiver ht hh (bool_and_left hr)
  let ⟨p, o, n, r, ep, hn, hr', hl⟩ := read_pair hv (bool_and_left (bool_and_right hr))
  rw [eh, ep] at e hr disj
  refine ⟨Spec.result q.callerMem width n r z, ?_, ?_⟩
  · unfold Spec.plan
    rw [e]
    dsimp only [Spec.read, ptr]
    have he := Eq.trans (hw.load (ty := uint) rfl) hd
    unfold loc at he hl
    unfold uint at he
    rw [hl, he]
    rfl
  · rw [e]
    apply run _ hq.1 _ _ _ _ _ _ _ _ _ hw hd hl hn hr' hz hx
      (bool_and_left (bool_and_right hr))
      (bool_and_left (bool_and_right (bool_and_right hr)))
    exact suffix_disjoint (xs := refAccessSpans (.ref .shared (receiver tag))
      (.ptr (ptr aid off))) (ys := refAccessSpansList paramTys [.ptr (ptr p o), xs])
      (by cases ht <;> subst tag <;> exact disj)

theorem zero_test {n : BitVec 128} (hn : n.toNat < M) :
    evalBinOp .eq (word n) (word (BitVec.ofNat 128 0)) =
      .ok (.bool (decide (n.toNat = 0))) := by
  unfold word unsigned
  rw [(evalBinOp_cmp_eq .isize false n (BitVec.ofNat 128 0)).1,
    decodeScalar_unsigned_of_lt hn]
  change Except.ok (α := Val) (ε := FaultKind) (.bool ((Int.ofNat n.toNat) == Int.ofNat 0)) = _
  cases h : n.toNat <;> rfl

theorem call_check {p : AllocId} {o : UInt64} {xs : Val}
    (hx : checkValV2 xs (.ref .shared indexes) = true) :
    checkArgsMatchV2 [.ptr (ptr p o), xs] paramTys = true := by
  change (true && (checkValV2 xs (.ref .shared indexes) && true)) = true
  rw [hx]
  rfl

theorem call_refs {m : MemoryState} {p : AllocId} {o : UInt64} {xs : Val}
    (hp : refsValidInMem m (.ref .shared Spec.pair) (.ptr (ptr p o)) = true)
    (hx : refsValidInMem m (.ref .shared indexes) xs = true) :
    refsValidInMemList m paramTys [.ptr (ptr p o), xs] = true :=
  (Bool.and_eq_true _ _).mpr ⟨hp, (Bool.and_eq_true _ _).mpr ⟨hx, rfl⟩⟩

theorem assembled {n : BitVec 128} {i : Nat}
    (hn : n.toNat < M) (hi : checkValV2 (.enumVal Spec.disposition i) ty_0 = true) :
    checkValV2 (Spec.planValue n i) ty_1 = true := by
  change (checkValV2 (word n) uint &&
    (checkValV2 (.enumVal Spec.disposition i) ty_0 && true)) = true
  rw [unsigned_ok hn, hi]
  rfl

theorem assemble {ts : List MirTy} {ls ls' : List LocalSlot} {m : MemoryState}
    {args : List Operand} {vt : List VTableDesc} {n : BitVec 128} {i : Nat}
    (hn : n.toNat < M) (hi : checkValV2 (.enumVal Spec.disposition i) ty_0 = true)
    (hv : evalArgOperandsV2 ts ls m args =
      .ok ([(uint, word n), (ty_0, .enumVal Spec.disposition i)], ls', m)) :
    evalRvalueV2 ts ls m ty_1 (.aggregateStruct ty_1 args) vt =
      .ok (Spec.planValue n i, ls', m) := by
  unfold evalRvalueV2
  dsimp only [ty_1]
  rw [ite_bool_false (b := !MirTy.beq ty_1 ty_1) rfl, hv]
  dsimp only
  have check : checkValV2List (argValues [(uint, word n),
      (ty_0, .enumVal Spec.disposition i)]) [.int .isize false, ty_0] = true := assembled hn hi
  rw [check]
  rfl

theorem choose {p : Prop} [Decidable p] {yes no : Prop}
    (positive : p → yes) (negative : ¬p → no) :
    (if decide p then yes else no) := by
  cases h : decide p with
  | true => exact positive (of_decide_eq_true h)
  | false => exact negative (of_decide_eq_false h)

abbrev vacant := LocalSlot.immediate none

noncomputable def choiceState (id block : Nat) (link : Link) (cm : CallerMemory)
    (self access xs : Val) (n r : BitVec 128) : State :=
  stackStateV2 (callFrameV2 id block 0 [
    vacant, valSlot self, valSlot access, valSlot xs, valSlot (word n), valSlot (word r),
    .dead, .dead, .dead, vacant, vacant, vacant, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead] link.dst link.target :: link.callers) cm (entryMemoryWithCaller cm)

def Choice (id : Nat) (width : Option Val) : Prop :=
  ∀ (cm : CallerMemory), validCallerMemory cm = true →
  ∀ (aid : AllocId) (off : UInt64) (a : Allocation) (access xs : Val) (n r z : BitVec 128),
    Window (entryMemoryWithCaller cm) aid off 8 a →
    decodeValV2 profileV2TargetEndian uint (view a off 8) = .ok (some (word z)) →
    n.toNat < M → r.toNat < M → z.toNat < M →
    ∀ link post, Accepts (entryProgForBody program id) link post (Spec.result cm width n r z) →
    let run := fun block => RunsV2 (entryProgForBody program id) post
      (choiceState id block link cm (.ptr (ptr aid off)) access xs n r)
    (n.toNat = 0 → run 2) ∧ (n.toNat ≠ 0 → run 3)

def atChoice (s : State) : Bool :=
  match s.frames with
  | [] => false
  | f :: _ => Nat.beq f.blockIdx 2 || Nat.beq f.blockIdx 3

-- Reborrow both arguments, enter retained_after_removals, load the pair
-- from the shared reference, and take the zero-count test.
local macro "read_retained " k:term : tactic =>
  `(tactic| (
    intro cm hc aid off a p o xs n r z m access hw hd hl hn hr hz hx hp hi disj
    intro link post h
    step_stmt
    step_stmt
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl (ref_ok hp)) rfl) ?_
    step_stmt
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl (ref_ok hi))
      (writePlaceDestV2_immediate_ok hx rfl rfl)) ?_
    refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (call_check hx) (call_refs hp hi) disj rfl rfl rfl rfl) ?_
    have pair := check_pair hn hr
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (copy_value rfl (load_pair xs hl)) (writePlaceDestV2_immediate_ok pair rfl rfl)) ?_
    refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok pair rfl rfl)) ?_
    apply segment_sound (stop := atChoice) (fuel := 16)
    refine ⟨unsigned_ok hn, unsigned_ok hr, unsigned_ok hn, zero_test hn, rfl, ?_⟩

    have next := $k cm hc aid off a access xs n r z hw hd hn hr hz link post h
    exact choose next.1 next.2))

theorem variable_run (k : Choice 0 none) : PlanRun 0 body_0 none := by
  read_retained k

theorem fixed_run (k : Choice 1 Spec.knownWidth) :
    PlanRun 1 body_1 Spec.knownWidth := by
  read_retained k

-- All three arms join at block 11. The return value is the retained
-- count paired with the chosen enum variant.
def Finish (id : Nat) : Prop :=
  ∀ {cm : CallerMemory} {m : MemoryState}, Restored cm m →
  ∀ {self access xs : Val} {n r : BitVec 128} {i : Nat}, n.toNat < M →
    checkValV2 (.enumVal Spec.disposition i) ty_0 = true →
    ∀ {link post}, Accepts (entryProgForBody program id) link post
      (.returned ⟨Spec.planValue n i, cm⟩) →
    RunsV2 (entryProgForBody program id) post
      (stackStateV2 (callFrameV2 id 11 0 [
        vacant, valSlot self, valSlot access, valSlot xs, valSlot (word n), valSlot (word r),
        .dead, .dead, .dead, valSlot (.enumVal Spec.disposition i), vacant, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]
        link.dst link.target :: link.callers) cm m)

local macro "finish_plan" : tactic =>
  `(tactic| (
    intro cm m hm self access xs n r i hn hi link post h
    step_stmt
    step_stmt
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (unsigned_ok hn) rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hi rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (assemble hn hi rfl) (writePlaceDestV2_immediate_ok (assembled hn hi) rfl rfl)) ?_
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    apply close_frame h <;> first | rfl | apply cleanup_now hm <;> rfl))

theorem variable_finish : Finish 0 := by finish_plan
theorem fixed_finish : Finish 1 := by finish_plan

theorem after_checks {ts : List MirTy} {vs : List Val} {rest : Prop}
    (_args : checkArgsMatchV2 vs ts = true) (h : copyChecks rest ts vs) : rest := by
  induction ts generalizing vs with
  | nil =>
    rw [checkArgsMatchV2_nil_iff.mp _args] at h
    exact h
  | cons _ _ ih =>
    let ⟨v, vs, e, _, hh⟩ := checkArgsMatchV2_cons_iff.mp _args
    rw [e] at h
    exact ih hh h.2

local macro "call_width" : tactic =>
  `(tactic| (
    refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    step_stmt
    first
    | (refine runsV2_step
        (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
       step_stmt
       step_stmt)
    | skip
    refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_))

-- Empty leaves bypass all size arithmetic. For the others both calls
-- to fixed_width precede the projection of the allocator's page size.
local macro "run_choice " idx:term ", " tag:term ", " w:term ", " done:term : tactic =>
  `(tactic| (
    intro cm hc aid off a access xs n r z hw hd hn hr hz link post h
    have restored := restored_entry hc
    have ready : Finish $idx := $done
    constructor
    · intro empty
      unfold Spec.result at h
      rw [ite_eq_left empty] at h
      apply segment_sound (stop := atReturn (entryProgForBody program $idx)) (fuel := 3)
      exact ⟨rfl, ready restored hn rfl h⟩
    · intro nonempty
      unfold Spec.result at h
      rw [ite_eq_right nonempty] at h
      step_stmt
      step_stmt
      step_stmt
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (unsigned_ok hn) rfl rfl)) ?_
      step_stmt
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (unsigned_ok hr) rfl rfl)) ?_
      step_stmt
      call_width
      step_stmt
      call_width
      step_stmt
      step_stmt
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
        (copy_value rfl (hw.field (tag := $tag) (by first | exact .inl rfl | exact .inr rfl) _ hd))
        (writePlaceDestV2_immediate_ok (unsigned_ok hz) rfl rfl)) ?_
      have page := (PlainArgs.nil (entryMemoryWithCaller cm)).uint hz
      refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl page.types page.refs page.disjoint rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (unsigned_ok hz) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (unsigned_ok hz) rfl rfl)) ?_
      have width : checkValV2 (.optionVal $w) opt = true := rfl
      have args := (((page.optInt width).optInt width).uint hr).uint hn
      apply segment_sound (stop := reached 5) (fuel := 2)
      apply after_checks args.types
      apply checked_direct (w := .isize) (fuel := 10) args
        (merge_frame $idx restored hn hr hz width width) h <;>
        first | rfl | intro mem hm _ hret
      apply choose (p := Spec.size n.toNat r.toNat $w $w < z.toNat / 3)
      · intro below
        rw [ite_eq_left below] at hret
        exact ⟨rfl, ready hm hn rfl hret⟩
      · intro above
        rw [ite_eq_right above] at hret
        exact ⟨rfl, ready hm hn rfl hret⟩))

theorem variable_choice : Choice 0 none := by
  run_choice 0, 1518699022, none, variable_finish

theorem fixed_choice : Choice 1 Spec.knownWidth := by
  run_choice 1, 3476170625, Spec.knownWidth, fixed_finish

theorem plan_variable : Establishes program 0 body_0 (Spec.plan none) :=
  plan_ok rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
    (.inl rfl) rfl (variable_run variable_choice)

theorem plan_fixed : Establishes program 1 body_1 (Spec.plan Spec.knownWidth) :=
  plan_ok rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
    (.inr rfl) rfl (fixed_run fixed_choice)

namespace Deletion

open Anneal.Redb Anneal.Redb.Mutation

open Anneal.Redb.Retained

variable {cut : Nat} {xs kept : List Entry} {ids : List Nat} {fmt : Layout} {raw : Bytes}

theorem offsets_eq (n : Nat) {k : Option Val} {w : Option Nat}
    (hw : k.isSome = w.isSome) : Spec.offsets n k = offsets w n := by
  unfold Spec.offsets
  rw [hw]
  cases w with
  | none => exact Nat.mul_comm n 4
  | some _ => rfl

-- A dirty-page optimization can defer a rebuild to guard drop. The
-- earlier planning stage reports Rebuild in both cases.
def tag : DeletePlan → Nat
  | .delete => 0
  | .merge => 1
  | .rebuild | .removeOnDrop => 2

theorem computed {width : Option Val} (cm : CallerMemory) (allow dirty : Bool)
    (e : Erases 0 xs ids kept cut) (fit : LeafFits fmt raw xs)
    (len : raw.length < M) (key : width.isSome = fmt.keyWidth.isSome)
    (value : width.isSome = fmt.valueWidth.isSome) {n r z : BitVec 128}
    (hn : n.toNat = xs.length - ids.length) (hr : r.toNat = payloadBytes xs - cut)
    (hz : z.toNat = fmt.pageSize) :
    Spec.result cm width n r z =
      .returned ⟨Spec.planValue n (tag (deletePlan fmt allow dirty kept)), cm⟩ := by
  let ⟨_, _, count, bytes⟩ := e.summary
  unfold Spec.result
  rw [hn, hr, hz, count, bytes]
  unfold Spec.size
  rw [offsets_eq _ key]
  have same : offsets fmt.keyWidth kept.length = offsets fmt.valueWidth kept.length :=
    (offsets_eq _ key).symm.trans (offsets_eq _ value)
  have eq : 4 + offsets fmt.keyWidth kept.length + offsets fmt.keyWidth kept.length +
      payloadBytes kept = leafBytes fmt kept.length (payloadBytes kept) :=
    congrArg (fun k => 4 + offsets fmt.keyWidth kept.length + k + payloadBytes kept) same
  unfold deletePlan
  cases Nat.eq_zero_or_pos kept.length with
  | inl h => rw [ite_eq_left h, ite_eq_left h]; rfl
  | inr h =>
    rw [ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.ne_of_gt h)]
    dsimp only [Spec.outcome]
    have safe : leafBytes fmt kept.length (payloadBytes kept) < 18446744073709551616 :=
      Nat.lt_of_le_of_lt (e.fits fit) len
    rw [eq, ite_eq_left safe]
    change _ = TerminalOut.returned ⟨Spec.planValue n (tag
      (if leafBytes fmt kept.length (payloadBytes kept) < fmt.pageSize / 3 then .merge
       else if allow && dirty then .removeOnDrop else .rebuild)), cm⟩
    split <;> first | rfl | split <;> rfl

def planId (fixed : Bool) : DefId := if fixed then 1 else 0
def planBody (fixed : Bool) : Body := if fixed then body_1 else body_0
def columns (fixed : Bool) : Option Val := if fixed then Spec.knownWidth else none

-- This bridge requires the two reduced projections to carry the
-- measurements of the given removal set. There is no premise on which
-- disposition to return, or on successful execution of the plan.
theorem returns (fixed allow dirty : Bool)
    (e : Erases 0 xs ids kept cut) (fit : LeafFits fmt raw xs) (len : raw.length < M)
    (key : fmt.keyWidth = if fixed then some 8 else none)
    (value : fmt.valueWidth = if fixed then some 8 else none)
    {q : Query} {helper accessor indexes : Val} {n r z : BitVec 128}
    (args : q.args = [helper, accessor, indexes])
    (access : Spec.read q.callerMem Spec.pair accessor = some (.tuple [word n, word r]))
    (page : Spec.read q.callerMem uint helper = some (word z))
    (hn : n.toNat = xs.length - ids.length)
    (hr : r.toNat = payloadBytes xs - cut) (hz : z.toNat = fmt.pageSize)
    (valid : ValidEntryArgsV2 (planBody fixed) q) :
    let p := entryProgForBody program (planId fixed)
    let result := TerminalOut.returned ⟨Spec.planValue n (tag (deletePlan fmt allow dirty kept)),
      q.callerMem⟩
    BehaviorV2 p q result ∧ ¬ DivergesV2 p q ∧ SatisfiesPostV2 p q (fun out => out = result) := by
  have checked : Establishes program (planId fixed) (planBody fixed) (Spec.plan (columns fixed)) :=
    by cases fixed with
    | false => exact plan_variable
    | true => exact plan_fixed
  let ⟨out, model, run⟩ := (checked.2.2 q valid).2
  have exact_result := computed (width := columns fixed) q.callerMem allow dirty e fit len
    (by rw [key]; cases fixed <;> rfl) (by rw [value]; cases fixed <;> rfl) hn hr hz
  unfold Spec.plan at model
  unfold uint at page
  rw [args] at model
  dsimp only at model
  rw [access, page] at model
  change some (Spec.result q.callerMem (columns fixed) n r z) = some out at model
  rw [exact_result] at model
  rw [← Option.some.inj model] at run
  exact run

-- Supply the reduced projection with the checked measurements of a
-- decoded leaf and an ordered removal slice. The row edit, retained
-- count and bytes and all three dispositions follow from those inputs.
theorem returns_decoded (fixed allow dirty : Bool)
    (indices : ValidIndices xs.length 0 ids)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) (len : raw.length < M)
    (key : fmt.keyWidth = if fixed then some 8 else none)
    (value : fmt.valueWidth = if fixed then some 8 else none)
    {q : Query} {helper accessor indexes : Val} {n r z : BitVec 128}
    (args : q.args = [helper, accessor, indexes])
    (access : Spec.read q.callerMem Spec.pair accessor = some (.tuple [word n, word r]))
    (page : Spec.read q.callerMem uint helper = some (word z))
    (measured : retainedAfterRemovals fmt raw ids = some (n.toNat, r.toNat))
    (hz : z.toNat = fmt.pageSize)
    (valid : ValidEntryArgsV2 (planBody fixed) q) :
    ∃ kept cut, Erases 0 xs ids kept cut ∧
    let p := entryProgForBody program (planId fixed)
    let result := TerminalOut.returned ⟨Spec.planValue n (tag (deletePlan fmt allow dirty kept)),
      q.callerMem⟩
    BehaviorV2 p q result ∧ ¬ DivergesV2 p q ∧ SatisfiesPostV2 p q (fun out => out = result) := by
  let ⟨kept, cut, edit, calculated⟩ := retained_all indices decoded fit len
  have same := Option.some.inj (measured.symm.trans calculated)
  let ⟨_, _, count, payload⟩ := edit.summary
  exact ⟨kept, cut, edit, returns fixed allow dirty edit fit len key value args access page
    ((congrArg Prod.fst same).trans count.symm) ((congrArg Prod.snd same).trans payload.symm)
    hz valid⟩

end Deletion

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact plan_variable.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact plan_fixed.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact retained_ok.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact variable_ok.safe
          | succ i =>
            cases i with
            | zero => injection h with he; subst he; exact page_ok.safe
            | succ i =>
              cases i with
              | zero => injection h with he; subst he; exact merge_ok.safe
              | succ i =>
                cases i with
                | zero => injection h with he; subst he; exact fixed_ok.safe
                | succ i =>
                  cases i with
                  | zero => injection h with he; subst he; exact required_ok.safe
                  | succ _ => cases h
  · exact ⟨rfl, as_spec plan_variable rfl, as_spec plan_fixed rfl,
      as_spec retained_ok rfl, as_spec variable_ok rfl, as_spec page_ok rfl,
      as_spec merge_ok rfl, as_spec fixed_ok rfl, as_spec required_ok rfl⟩

end Proof
