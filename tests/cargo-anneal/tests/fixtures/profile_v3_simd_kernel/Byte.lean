-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Whole

/-! `Octet::byte` on its own. The claim covers it, because the kernel calls
it. -/

namespace Kernel

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.Framework Anneal.Generic Anneal.InitLemmas Anneal.MirWp
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Fields Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

/-- What the function does to the borrow trees. Range 0 is the scalar. -/
abbrev byteScript : List Op := [.enter 1, .reborrow 0 0 1 .shared (some 1) true,
  .access 0 1 .read, .exit 1]

theorem byte_script_runs : ∀ h b : Bool, run [h] [h && b] byteScript [] rootTree
    rootEntries = true := by
  decide +kernel

/-- The function, on the machine that has the features `has`. -/
noncomputable abbrev byteProg (has : X86Feature → Bool) : Program :=
  entryProgForBody (onX86Machine Captured.program has) 1

/-- `Octet::byte` at statement `i`. -/
noncomputable def byteState (cm : CallerMemory) (aid : AllocId) (off : UInt64)
    (tb : MiriTbState) (i : Nat) (ret : LocalSlot) : StateTb :=
  let self : Val := .ptr ⟨some aid, off, .isize⟩
  let tag : TbTagVal :=
    .ptrTag (some (allocated cm (entryMemoryWithCaller cm)).nextTag)
  { entry cm 1 tb with
    run := { argTys := [.ref .shared octet], args := [self], argTags := [tag] }
    frames := [{
      frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := i
        locals := [ret, .immediate (some self)] }
      localTags := [.none, tag] }] }

/-- The outcomes that the specification permits. -/
def GoodByte (q : Query) (out : TerminalOut) : Prop :=
  ∃ r after, out = .returned ⟨r, after⟩ ∧
    ValidMirReturnValTb Captured.body_1 r after ∧ Spec.returnsByte q r after

/-- The function, for every valid call. -/
theorem byte_verified {has : X86Feature → Bool} {q : Query}
    (hq : ClaimEntryTb Captured.body_1 q) :
    ∃ s, initStateTbWith (byteProg has) {} q = .ok s ∧ ∃ fuel,
      execOutcomeStateTb (byteProg has) {} (GoodByte q) (fun _ => False) fuel
        s := by
  let ⟨args, cm⟩ := q
  let ⟨⟨hcm, hargs, hrefs, _, _⟩, hplain⟩ := hq
  let ⟨v, hv, hty⟩ := checkArgsMatchV2_singleton_inv hargs
  have hv : args = [v] := hv
  subst hv
  let ⟨p, hp, hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hty
  subst hp
  have href : refValidInMem (entryMemoryWithCaller cm) .shared octet (.ptr p) =
      .ok () := by
    have h : (match refValidInMem (entryMemoryWithCaller cm) .shared octet
      (.ptr p) with | .ok () => true | .error _ => false) = true :=
        bool_and_left (bool_and_left (bool_and_left hrefs))
    cases hr : refValidInMem (entryMemoryWithCaller cm) .shared octet
        (.ptr p) with
    | ok => rfl
    | error => rw [hr] at h; cases h
  have hwords : argPtrWordsTb [.ref .shared octet] [.ptr p] = [] := by
    let ⟨a, _, _⟩ := p
    cases a <;> rfl
  have hplain : callerBytesPlainTb [.ref .shared octet] [.ptr p] cm = true :=
    hplain
  let ⟨aid, off, a, b, hp, hbytes, hscalar⟩ :=
    scalar_bytes hw (fun aid a _ hf => no_provenance p.offsetBytes.toNat 1
      hplain hwords hf fun _ h => nomatch h) href
  subst hp
  let m := entryMemoryWithCaller cm
  let st := allocated cm m
  let N := st.nextTag
  let e : Env := ⟨has, cm, none, 0, 0, .none, aid, off, .none⟩
  have hs : Scalar e m a b.toNat := hscalar e rfl rfl
  have hlive : Live m .shared ⟨aid, off.toNat, 1⟩ :=
    ⟨a, hs.held.find, hs.held.live, fun h => nomatch h⟩
  have hstart : Runs [⟨aid, off.toNat, 1⟩] (rootOf st) (fun i => N + i)
      st.tbState [] byteScript :=
    start hcm (fun t ht => by
      cases ht with
      | head => exact ⟨a, hs.held.find, Nat.le_of_ble_eq_true hs.held.bounds⟩
      | tail _ ht => cases ht) fun t _ x => byte_script_runs _ _
  let ⟨tb1, h1, hr1⟩ := hstart.enter rfl
  let ⟨tb2, h2, hr2⟩ := reborrow (st := entry cm 0 tb1) (req := .shared)
    (pt := octet) (v := e.scalar) (vtables := []) (sff := []) hr1 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hlive rfl
  have hinit : initStateTbWith (byteProg has) {} ⟨[e.scalar], cm⟩ =
      .ok (byteState cm aid off tb2 0 (.immediate none)) := by
    refine (Entry.init (p := byteProg has) (progMeta := {})
      (q := ⟨[e.scalar], cm⟩) (body := Captured.body_1) (st := entry cm 1 tb2)
      (tags := [.ptrTag (some N)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq.1 h1 ?_).trans
        rfl
    show tbRetagParamsLoop {} (entry cm 0 tb1) (some 1) 1 [.ref .shared octet]
      [e.scalar] [TbTagVal.ptrTag (tbLookupRootTag aid st.allocRootTags)] [] = _
    rw [show tbLookupRootTag aid st.allocRootTags = _ from
      root_tag hs.held.find]
    exact retag h2 rfl
  let ⟨tb3, h3, hr3⟩ := hr2.access rfl
  let ⟨tb4, h4, _⟩ := exit (m := m) hr3 rfl rfl fun t ht => by
    cases ht with
    | head => exact hlive
    | tail _ ht => cases ht
  refine ⟨_, hinit, 2, ?_⟩
  refine step
    (s' := byteState cm aid off tb3 1 (.immediate (some (u8 b.toNat))))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use (load_field rfl rfl rfl rfl
      rfl hs.held hs.field (u64_toNat_lt _) hs.plain (access_mem rfl h3) rfl)
      rfl) rfl (u8_valid hs.lt) rfl rfl rfl) rfl) ?_
  have hafter : extractReturnMemoryV2 cm m [.immediate (some (u8 b.toNat)),
      .immediate (some (.ptr ⟨some aid, off, .isize⟩))] = cm :=
    extractReturnMemoryV2_entry_eq _ hcm
  have hsafe := Ends.caller_safe_of_checked (vtables := (byteProg has).vtables)
    (st := { byteState cm aid off tb3 1 (.immediate (some (u8 b.toNat))) with
      tbState := tb4 })
    (ret := some (byte, u8 b.toNat, .none))
    (after := extractReturnMemoryV2 cm m [.immediate (some (u8 b.toNat)),
      .immediate (some (.ptr ⟨some aid, off, .isize⟩))]) rfl
  refine done (Eq.trans (return_ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (exit_frame h4 rfl) rfl rfl rfl rfl rfl rfl hsafe) rfl) ?_
  refine ⟨u8 b.toNat, cm, congrArg (fun m => TerminalOut.returned ⟨_, m⟩)
    hafter, ⟨u8_valid hs.lt, hcm, rfl, rfl, rfl, rfl⟩, aid, off, b, rfl, ?_,
      rfl, rfl⟩
  exact (readBytes_ok_of_alloc (place := ⟨aid, off.toNat⟩) hs.held.find
    hs.held.live hs.held.bounds (isAligned_zero _ _)).trans
      (congrArg Except.ok hbytes)

end Kernel
