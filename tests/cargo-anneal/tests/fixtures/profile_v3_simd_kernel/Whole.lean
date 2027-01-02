-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.UInt.Lemmas
import Lookup
import Loop
import Spec
import Anneal.MirWp.V2Memory.Refs
import Anneal.MirWp.V2ReturnMem

/-! The kernel from a valid call to its return. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Unaligned
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Ends
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Ranges
open Anneal.MiriTreeBorrows.Script Anneal.MiriTreeBorrows.Segments
open Anneal.MiriTreeBorrows.Steps

-- See `States`.
attribute [local instance] watchedRuns

/-! ## The arguments of a valid entry -/

theorem small_allocation {aid : AllocId} {a : Allocation} :
    ∀ {allocs : List Allocation} {seen : List AllocId},
      allocIdsValid seen allocs = true → findAllocation aid allocs = some a →
      a.bytes.length < isizeMaxBytes
  | [], _, _, h => nomatch h
  | b :: rest, seen, hv, h => by
    unfold allocIdsValid at hv
    unfold findAllocation at h
    cases hb : Nat.beq b.allocId aid with
    | true =>
      rw [hb] at h
      cases h
      exact (nat_blt_iff _ _).mp
        (bool_and_right (bool_and_left (bool_and_left hv)))
    | false =>
      rw [hb] at h
      exact small_allocation (bool_and_right hv) h

/-- The bytes of the slice. -/
theorem slice_bytes {cm : CallerMemory} {aid : AllocId} {off len : UInt64}
    (hcm : validCallerMemory cm = true)
    (hplain : Spec.Plain cm ⟨some aid, off, .isize⟩ len.toNat)
    (h : refValidInMem (entryMemoryWithCaller cm) .mut (.slice byte)
      (.slicePtr ⟨some aid, off, .isize⟩ len) = .ok ()) :
    ∃ (s : Buf) (bs : List UInt8), s.given = entryMemoryWithCaller cm ∧
      s.a.allocId = aid ∧ s.off = off.toNat ∧ s.len = len.toNat ∧ s.Valid ∧
      bs.length = s.len ∧ s.holding bs = s.a := by
  let ⟨_, hshort, _, hsome⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem h)
  let ⟨a, hf, hl, hb, hm, hi⟩ := hsome aid rfl
  let ⟨bs, hbs⟩ := plain_of_init _ hi
    (no_provenance_bytes (hplain aid a rfl hf))
  have hid : a.allocId = aid := findAllocation_allocId_eq hf
  have hsmall := small_allocation hcm hf
  have hlen : bs.length = len.toNat := by
    rw [← plain_len, ← hbs, List.length_take, List.length_drop]
    dsimp only at hb ⊢
    omega
  let s : Buf := ⟨entryMemoryWithCaller cm, a, off.toNat, len.toNat⟩
  refine ⟨s, bs, rfl, hid, rfl, rfl, {
    canon := canonicalMem_entryMemoryWithCaller hcm
    find := by rw [hid]; exact hf
    live := hl
    writable := hm rfl
    bounds := hb
    small := Nat.lt_of_le_of_lt hb (Nat.lt_trans hsmall (by decide))
    short := hshort }, hlen, ?_⟩
  have hbytes : s.a.bytes.take s.off ++ plain bs ++
      s.a.bytes.drop (s.off + s.len) = s.a.bytes := by
    rw [show plain bs = (s.a.bytes.drop s.off).take s.len from hbs.symm,
      List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  unfold Buf.holding
  rw [hbytes]

theorem one_byte (x : UInt8) :
    decodeUInt profileV2TargetEndian [x] = x.toNat := by
  rfl

/-- The scalar. -/
theorem scalar_bytes {cm : CallerMemory} {p : PtrVal} (hw : p.width = .isize)
    (hplain : Spec.Plain cm p 1)
    (h : refValidInMem (entryMemoryWithCaller cm) .shared octet (.ptr p) =
      .ok ()) :
    ∃ (aid : AllocId) (off : UInt64) (a : Allocation) (b : UInt8),
      p = ⟨some aid, off, .isize⟩ ∧
      (a.bytes.drop off.toNat).take 1 = [.init b none] ∧
      ∀ e : Env, e.aid₂ = aid → e.off₂ = off →
        Scalar e (entryMemoryWithCaller cm) a b.toNat := by
  let ⟨aid, a, vs, hp, hheld, _⟩ := Fields.held_of_ref (lay := ⟨1, 0⟩) rfl
    (by decide) rfl rfl rfl h
  let ⟨aid', off, w⟩ := p
  dsimp only at hw hp hheld
  subst hw hp
  have hbounds : off.toNat + 1 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hheld.bounds
  have hprov := hplain aid a rfl hheld.find
  have hdec : decodeValV2 profileV2TargetEndian octet
    ((a.bytes.drop off.toNat).take 1) = .ok (some (.tuple vs)) := hheld.decodes
  have hone : ∃ x : AllocByte, (a.bytes.drop off.toNat).take 1 = [x] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    exact ⟨_, rfl⟩
  let ⟨x, hx⟩ := hone
  rw [hx] at hdec hprov
  match x, hx, hprov, hdec with
  | .uninit, _, _, hdec => cases hdec
  | .init _ (some _), _, hprov, _ => cases hprov
  | .init x none, hx, _, _ =>
    let ⟨v, hv, hfield⟩ := hheld.field (i := 0) (sub := 0) (fty := byte)
      (flay := ⟨1, 0⟩) rfl rfl rfl (Nat.le_refl _) rfl rfl
    have hbyte : decodeValV2 profileV2TargetEndian byte
      ((a.bytes.drop (off.toNat + 0)).take 1) = .ok (some v) := hfield.decodes
    rw [show (a.bytes.drop (off.toNat + 0)).take 1 = _ from hx] at hbyte
    have hint := (decode_int (w := .i8) (bytes := [.init x none]) (bs := [x])
      false rfl rfl).1
    have hv' : v = u8 x.toNat := by
      cases hbyte.symm.trans hint
      rfl
    subst hv'
    have hvs : vs = [u8 x.toNat] := by
      have hlen := hheld.fields_length
      match vs, hv, hlen with
      | [_], hv, _ => cases hv; rfl
    subst hvs
    refine ⟨aid, off, a, x, rfl, hx, fun e h1 h2 => ?_⟩
    subst h1 h2
    exact ⟨u8_toNat_lt x, hheld, hfield, h, by
      rw [show (a.bytes.drop (e.off₂.toNat + 0)).take 1 = _ from hx]
      rfl⟩

/-- What the caller guarantees. -/
structure CallerArgs (q : Query) (p : PtrVal) (len : UInt64) (aid₂ : AllocId)
    (off₂ : UInt64) (a₂ : Allocation) (b : Nat) : Prop where
  args : q.args = [.slicePtr p len, .ptr ⟨some aid₂, off₂, .isize⟩]
  width : p.width = .isize
  valid : validCallerMemory q.callerMem = true
  slice : refValidInMem (entryMemoryWithCaller q.callerMem) .mut (.slice byte)
    (.slicePtr p len) = .ok ()
  scalar : ∀ e : Env, e.aid₂ = aid₂ → e.off₂ = off₂ →
    Scalar e (entryMemoryWithCaller q.callerMem) a₂ b
  disjoint : ∀ aid, p.allocId = some aid →
    spanDisjoint (true, aid, p.offsetBytes.toNat, len.toNat)
      (false, aid₂, off₂.toNat, 1) = true
  plain : Spec.Plain q.callerMem p len.toNat

theorem caller_args {q : Query} (h : ValidEntryArgsTb Captured.body_0 q)
    (hsafe : Spec.plainArgs q) :
    ∃ p len aid₂ off₂ a₂ b, CallerArgs q p len aid₂ off₂ a₂ b := by
  let ⟨args, cm⟩ := q
  let ⟨hcm, hargs, hrefs, hdisjoint, _⟩ := h
  let ⟨v₁, v₂, hv, h₁, h₂⟩ := checkArgsMatchV2_pair_inv hargs
  have hv : args = [v₁, v₂] := hv
  subst hv
  let ⟨p₁, len, hp₁, hw₁⟩ := checkValV2_slicePtr_iff.mp h₁
  let ⟨p₂, hp₂, hw₂⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h₂
  subst hp₁ hp₂
  let ⟨_, _, _, hsame, hplain₁, hplain₂⟩ := hsafe
  cases hsame
  have hrefs : (match refValidInMem (entryMemoryWithCaller cm) .mut
        (.slice byte) (.slicePtr p₁ len) with
        | .ok () => true | .error _ => false) = true ∧
      (match refValidInMem (entryMemoryWithCaller cm) .shared octet
        (.ptr p₂) with | .ok () => true | .error _ => false) = true := by
    unfold entryRefsValidTb at hrefs
    have h := bool_and_left hrefs
    unfold tbRefsValidList at h
    have h2 := bool_and_right h
    unfold tbRefsValidList at h2
    exact ⟨bool_and_left (bool_and_left h), bool_and_left (bool_and_left h2)⟩
  have ok : ∀ {r : Except FaultKind Unit},
      (match r with | .ok () => true | .error _ => false) = true →
      r = .ok () := fun {r} h => by
    cases r with
    | ok => rfl
    | error => cases h
  let ⟨aid₂, off₂, a₂, b, hp₂, _, hscalar⟩ :=
    scalar_bytes hw₂ hplain₂ (ok hrefs.2)
  subst hp₂
  refine ⟨p₁, len, aid₂, off₂, a₂, b.toNat, rfl, hw₁, hcm, ok hrefs.1, hscalar,
    fun aid haid => ?_, hplain₁⟩
  let ⟨_, off₁, w₁⟩ := p₁
  cases haid
  cases hw₁
  have h := bool_and_left (bool_and_left (hdisjoint rfl))
  rw [← Nat.mul_one len.toNat]
  exact h

/-! ## Before the loop -/

theorem uniform {f : Val → Bool} : ∀ {vs : List Val}, vs.all f = true →
    checkValUniformV2 f vs = true
  | [], _ => rfl
  | v :: vs, h => by
    have h : (f v && vs.all f) = true := h
    unfold checkValUniformV2
    rw [bool_and_left h, uniform (bool_and_right h)]
    rfl

theorem array_valid {vs : List Val} (hlen : vs.length = 256)
    (hall : vs.all (fun v => checkValV2 v word) = true) :
    checkValV2 (.array vs) (.array word 256) = true := by
  change (Nat.beq vs.length 256 &&
    checkValUniformV2 (fun v => checkValV2 v word) vs) = true
  rw [hlen, uniform hall]
  rfl

/-- What the proof uses of the table. -/
theorem table_exists : ∃ vs : List Val, decoded = .ok (some (.array vs)) ∧
    vs.length = 256 ∧ checkValV2 (.array vs) (.array word 256) = true ∧
    ∀ i, i < 256 → ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
      checkValV2 v word = true :=
  ⟨table, table_decodes, table_facts.1,
    array_valid table_facts.1 table_facts.2, fun _ hi => table_at hi⟩

theorem mem_given {s : Buf} {bs : List UInt8} (h : s.Valid)
    (hb : s.holding bs = s.a) : s.mem bs = s.given := by
  unfold Buf.mem
  rw [hb, replace_same h.find]

/-- The range in the new allocation. -/
theorem slot_range {m : MemoryState} (h : CanonicalMem m) {lo hi : Nat}
    (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    IsRange (withSlot m 3 (rangeBytes lo hi)) m.nextAllocId
      (slotOf m 3 (rangeBytes lo hi)) lo hi where
  find := by
    have hnone : findAllocation (slotOf m 3 (rangeBytes lo hi)).allocId
      m.allocations = none :=
        findAllocation_none_of_canonicalMem_ge h (Nat.le_refl _)
    exact findAllocation_append_singleton_self hnone
  live := rfl
  writable := rfl
  align := rfl
  bytes := rfl
  start := hlo
  end_ := hhi

theorem lookup_new {r : AllocId} {n : Nat} {roots : List (AllocId × Nat)}
    {root : AllocId → Nat} :
    tbLookupRootTag r ((r, n) :: roots) = some (withRoot root r n r) := by
  rw [withRoot_self]
  unfold tbLookupRootTag
  rw [Anneal.InitLemmas.nat_beq_refl]
  rfl

section

variable {s : Buf} {c : Rest} {post : TerminalOut → Prop} {bs : List UInt8}

/-- The kernel up to the loop, whose invariant holds then. -/
theorem setup (h : s.Valid) (hd : Disjoint s c.aid₂ c.off₂.toNat)
    (hb : s.holding bs = s.a) {al : Allocation}
    {b : Nat} (hs : Scalar (s.env c) s.given al b) {root : AllocId → Nat}
    {N : Nat} {tb : MiriTbState} {roots : List (AllocId × Nat)}
    (hslice : refValidInMem s.given .mut bytesTy (s.env c).octets = .ok ())
    (hroot : root s.given.nextAllocId = 0) (h1 : c.tag₁ = .ptrTag (some N))
    (h2 : c.tag₂ = .ptrTag (some (N + 1)))
    (hr : Runs (entrySpans s c.aid₂ c.off₂.toNat) root (fun i => N + i) tb
      frames (entryOps.drop 3 ++ [.check (since (past 3))]))
    (hk : ∀ root w a x T, checkValV2 a vec = true →
      AtHead s c root (N + 5) 0 x T → Run c.has post
        (headState s c w a (N + 5) (s.len / 64) 0 x T bs)) :
    Run c.has post ((s.env c).at_ s.given ⟨tb, 2, N + 2, roots⟩ 0 0 []
      [val 0 .unit]) := by
  let e := s.env c
  let T : Nat → Nat := fun i => N + i
  let ⟨vs, hdec, hlen, htable, hat⟩ := table_exists
  refine scalar_byte (e := e) (x := ⟨tb, 2, N + 2, roots⟩) (i := 1) (p := 2)
    hdec htable hs hr rfl rfl (nests (show 1 ≠ 2 by decide) 1 4) h2 rfl rfl
    fun tb1 hr1 => ?_
  refine matrix hlen hs.lt (hat b hs.lt) fun w a ha => ?_
  let m := s.given
  have hlive : ∀ req, Live m req ⟨s.a.allocId, s.off, s.len⟩ := fun req =>
    ⟨s.a, h.find, h.live, fun _ hn => h.writable hn⟩
  have hall : ∀ t, t ∈ entrySpans s c.aid₂ c.off₂.toNat → Live m .shared t :=
    fun t ht => by
      cases ht with
      | head => exact hlive .shared
      | tail _ ht => cases ht with
        | head => exact ⟨al, hs.held.find, hs.held.live, fun h => nomatch h⟩
        | tail _ ht => cases ht
  have hshared : refValidInMem m .shared bytesTy (s.env c).octets = .ok () :=
    refValid_shared_of_mut hslice
  -- `octets.as_mut_ptr()`
  let x1 : Trees := ⟨tb1, 3, N + 4, roots⟩
  let ⟨tb2, h3, hr2⟩ := borrow_slice (x := x1) (m := m) (req := .mut)
    (new := 5) (b := 3) (i := 3) (unset := [12, 13]) (vals := base w a) h hr1
    rfl rfl (hlive .mut) h1 rfl
  let x2 : Trees := ⟨tb2, 3, N + 5, roots⟩
  let ⟨tb3, h4, hr3⟩ := pointer_to_slice (x := x2) (m := m) (d := 12) (b := 3)
    (i := 4) (unset := [12])
    (vals := base w a ++ [val 13 e.octets (.ptrTag (some (N + 4)))]) h
    (parent := 5) hr2 rfl rfl (nests (show 1 ≠ 3 by decide) 0 6) (hlive .mut)
    hall hslice rfl
  let x3 : Trees := ⟨tb3, 4, N + 6, roots⟩
  refine as_mut_ptr_block (y := x2) (z := x3) hslice h3 h4 ?_
  -- `octets.len()`
  let t : TbTagVal := .ptrTag (some (N + 5))
  let ⟨tb4, h5, hr4⟩ := borrow_slice (x := x3) (m := m) (req := .shared)
    (new := 7) (b := 4) (i := 7) (unset := [15, 16, 17, 18, 19])
    (vals := e.loop w a t) h hr3 rfl rfl (hlive .shared) h1 rfl
  let x4 : Trees := ⟨tb4, 4, N + 7, roots⟩
  let ⟨tb5, h6, hr5⟩ := len_slice (x := x4) (m := m) (d := 18) (b := 4)
    (i := 8) (unset := [15, 16, 17, 18])
    (vals := e.loop w a t ++ [val 19 e.octets (.ptrTag (some (N + 6)))]) h
    (parent := 7) hr4 rfl rfl (nests (show 1 ≠ 4 by decide) 0 8)
    (hlive .shared) hshared rfl
  let x5 : Trees := ⟨tb5, 5, N + 8, roots⟩
  have hsmall := h.small
  refine range_block (y := x4) (z := x5) (t := .ptrTag (some (N + 6)))
    (show s.len < 2 ^ 64 by omega) hshared h5 h6 ?_
  -- The first borrow of the range
  let n := s.len / 64
  let r := s.given.nextAllocId
  have hn : n < 2 ^ 64 := by omega
  let l := e.loop w a t ++ [val 21 (range 0 n), val 23 .unit]
  let ⟨tb6, h7, hr6⟩ := Locals.borrow (tmeta := {}) (d := 26) (src := 21)
    (tys := Captured.body_0.locals) (vtables := []) (req := .mut)
    (ty := rangeTy) (lay := ⟨16, 3⟩) (v := range 0 n) (old := .none) (k := 8)
    (bytes := rangeBytes 0 n) (st := e.at_ m x5 8 4 [15, 24, 25, 26] l)
    (ls := e.locals (·.1) [15, 24, 25, 26] l)
    (ts := e.locals (·.2) [15, 24, 25, 26] l)
    (ls' := e.locals (·.1) [15, 24, 25, 26] (e.next w a t r))
    (ts' := e.locals (·.2) [15, 24, 25, 26] (e.next w a t r)) hr5 rfl rfl
    h.canon hroot (Nat.succ_ne_zero _) rfl rfl rfl rfl (by decide) (by decide)
    (range_encodes (by decide) hn) rfl rfl rfl rfl rfl
    ((slot_range h.canon (by decide) hn).valid .mut) rfl rfl rfl rfl range_runs
  let y : Trees := ⟨tb6, 5, N + 10, (r, N + 8) :: roots⟩
  have hmem : withSlot m 3 (rangeBytes 0 n) =
      withAlloc (s.mem bs) (s.loopVar 0 n) := by
    rw [mem_given h hb]
    rfl
  rw [show withSlot (e.at_ m x5 8 4 [15, 24, 25, 26] l).mem 3 (rangeBytes 0 n) =
    _ from hmem] at h7
  refine first_borrow (y := y) (t' := .ptrTag (some (N + 9)))
    (m' := withAlloc (s.mem bs) (s.loopVar 0 n)) h7 rfl rfl ?_
  let T' := Prune.skip 8 1 T
  have hsince := (hr6.checked.runs (σ := id) (fun _ _ => rfl) first_within
    fun s' _ x => first_follows hd s'.aid x).checked
  refine hk (withRoot root r (N + 8)) w a y T' ha {
    since := by rw [Nat.zero_mul]; exact hsince
    fid := rfl
    next := fun i => by
      rw [show T' (9 + i) = T (9 + i + 1) from skipped (by omega)]
      show N + (9 + i + 1) = N + 10 + i
      omega
    arg := h1
    arg₂ := h2
    ptr := rfl
    roots := lookup_new }

end

/-! ## What the caller gets back -/

theorem find_member : ∀ {allocs : List Allocation} {a : Allocation},
    a ∈ allocs → ∃ b, findAllocation a.allocId allocs = some b
  | b :: rest, a, h => by
    unfold findAllocation
    cases hb : Nat.beq b.allocId a.allocId with
    | true => exact ⟨b, rfl⟩
    | false =>
      cases h with
      | head => rw [Anneal.InitLemmas.nat_beq_refl] at hb; cases hb
      | tail _ h => exact find_member h

theorem find_after_replace {x : Allocation} {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a →
      ∃ b, findAllocation aid (replaceAllocation x allocs) = some b
  | [], _, h => nomatch h
  | y :: rest, a, h => by
    rw [replace_cons]
    unfold findAllocation at h
    cases he : Nat.beq y.allocId x.allocId with
    | true =>
      rw [ite_eq_left rfl]
      unfold findAllocation
      rw [← nat_eq_of_beq he]
      cases hy : Nat.beq y.allocId aid with
      | true => exact ⟨x, rfl⟩
      | false => rw [hy] at h; exact ⟨a, h⟩
    | false =>
      rw [ite_eq_right fun h => nomatch h]
      unfold findAllocation
      cases hy : Nat.beq y.allocId aid with
      | true => exact ⟨y, rfl⟩
      | false => rw [hy] at h; exact find_after_replace h

/-- The caller does not get the allocation that the kernel adds. -/
theorem extract_with (m : MemoryState) (x : Allocation) :
    ∀ {allocs : List Allocation}, (∀ a, a ∈ allocs →
      ∃ b, findAllocation a.allocId m.allocations = some b) →
      extractCallerAllocations (withAlloc m x) allocs =
        extractCallerAllocations m allocs
  | [], _ => rfl
  | a :: rest, h => by
    let ⟨b, hb⟩ := h a (.head _)
    have hx : findAllocation a.allocId (withAlloc m x).allocations = some b :=
      Anneal.Generic.findAllocation_append_left hb
    unfold extractCallerAllocations
    rw [hx, hb, extract_with m x fun a ha => h a (.tail _ ha)]

section

variable {s : Buf} {cm : CallerMemory} {bs : List UInt8}

theorem mem_overwrite (hbs : bs.length = s.len) :
    s.mem bs = spliced s.given s.a s.off (plain bs) := by
  unfold Buf.mem Buf.holding spliced
  rw [plain_len, hbs]

/-- What was live before stays so. -/
theorem live_elsewhere (h : s.Valid) {t : Span} (ht : Live s.given .shared t)
    (hbs : bs.length = s.len) (x : Allocation) :
    Live (withAlloc (s.mem bs) x) .shared t := by
  let ⟨b, hb, hl, _⟩ := ht.overwrite (off := s.off) (bytes := plain bs) h.find
    h.live
  rw [← mem_overwrite hbs] at hb
  exact ⟨b, Anneal.Generic.findAllocation_append_left hb, hl,
    fun h => nomatch h⟩

/-- The caller gets its memory back, with other bytes in the slice. -/
theorem returned (h : s.Valid) (hcm : validCallerMemory cm = true)
    (hgiven : s.given = entryMemoryWithCaller cm) (hbs : bs.length = s.len)
    (n : Nat) (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (withAlloc (s.mem bs) (s.dead n)) locals =
        extractCallerMemory cm (s.mem bs) ∧
      writeBytes (entryMemoryWithCaller cm) ⟨s.a.allocId, s.off⟩ 0 (plain bs) =
        .ok (s.mem bs) ∧
      validCallerMemory (extractCallerMemory cm (s.mem bs)) = true := by
  have hb := h.bounds
  have hallocs : s.given.allocations = cm.allocations := by rw [hgiven]; rfl
  have hfind : findAllocation s.a.allocId cm.allocations = some s.a := by
    rw [← hallocs]
    exact h.find
  refine ⟨?_, ?_, ?_⟩
  · refine (extractReturnMemoryV2_of_sub_or_dead _ fun a ha => ?_).trans ?_
    · cases List.mem_append.mp ha with
      | inl ha =>
        refine .inl (mem_replaceAllocation_ids (a' := s.holding bs)
          (l := cm.allocations) (fun _ ha => mem_allocIdsOf ha) a ?_)
        rw [← hallocs]
        exact ha
      | inr ha =>
        cases ha with
        | head => exact .inr rfl
        | tail _ ha => cases ha
    · refine congrArg CallerMemory.mk (extract_with _ _ fun a ha => ?_)
      let ⟨b, hb⟩ := find_member ha
      rw [← hallocs] at hb
      exact find_after_replace hb
  · rw [← hgiven]
    cases hn : bs with
    | nil =>
      -- An empty slice: nothing changes.
      have h0 : s.len = 0 := by rw [← hbs, hn]; rfl
      have hbytes : s.a.bytes.take s.off ++ plain [] ++
          s.a.bytes.drop (s.off + s.len) = s.a.bytes := by
        rw [h0, show plain [] = [] from rfl, List.append_nil]
        exact List.take_append_drop _ _
      have hsame : s.mem [] = s.given := mem_given h (by
        unfold Buf.holding
        rw [hbytes])
      unfold writeBytes
      rw [h.find, hsame]
      show (if !isAligned s.a s.off 0 then .error .undefined
        else .ok s.given : Except FaultKind MemoryState) = _
      rw [isAligned_zero]
      rfl
    | cons b rest =>
      rw [← hn, mem_overwrite hbs]
      have hpos : 0 < s.len := by rw [← hbs, hn]; exact Nat.succ_pos _
      exact write_span (size := s.len) (bool_eq_false_of_ne_true fun hb =>
          Nat.ne_of_gt hpos (nat_eq_of_beq hb))
        ((plain_len bs).trans hbs) h.find h.live (h.writable hpos)
        (Nat.ble_eq_true_of_le hb)
  · rw [mem_overwrite hbs, hgiven]
    exact valid_after_write hcm hfind (by rw [plain_len, hbs]; exact hb)

end

private theorem octet_decodes (b : UInt8) (prov : Option AllocId) :
    decodeValV2 profileV2TargetEndian octet [.init b prov] =
      .ok (some (.tuple [.scalar ⟨.i8, false,
        BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b])⟩])) := by
  have hbyte := (LeBytesBridge.decodeVal_int_of_initBytes?
    profileV2TargetEndian .i8 false (bs := [.init b prov]) (raw := [b]) rfl
    rfl).1
  unfold octet decodeValV2
  rw [show layoutOfTyV2 _ = some ⟨1, 0⟩ from rfl]
  dsimp only
  unfold decodeStructFieldsV2
  rw [show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [show decodeValV2 profileV2TargetEndian (.int .i8 false)
    (([AllocByte.init b prov].drop 0).take 1) = _ from hbyte]
  rfl

/-- An `Octet` can have any initialized byte. -/
theorem octet_any : AnyBytes octet 1 0 where
  layout := rfl
  nonempty := rfl
  sized := rfl
  notFormatter := rfl
  noCell := rfl
  owned := rfl
  notKey := rfl
  notView := rfl
  noLoans _ _ := rfl
  init {bytes _} h :=
    match bytes, h with
    | [], h => nomatch h
    | [.uninit], h => nomatch h
    | [.init _ _], _ => rfl
    | _ :: _ :: _, h => nomatch h
  decodes {bytes} hlen hinit :=
    match bytes, hlen, hinit with
    | [.init b prov], _, _ => ⟨_, octet_decodes b prov, fun _ _ _ => rfl⟩
    | [.uninit], _, h => nomatch h

/-- The outcomes that the specification permits. -/
def Good (q : Query) (out : TerminalOut) : Prop :=
  ∃ r after, out = .returned ⟨r, after⟩ ∧
    ValidMirReturnValTb Captured.body_0 r after ∧
      Spec.changesSlice q r after

theorem may_break_refs : bodyMayBreakRefsTb Captured.body_0 = true := by
  decide +kernel

/-- The kernel starts, and its outcomes are good. -/
def Verified (has : X86Feature → Bool) (q : Query) : Prop :=
  ∃ s, initStateTbWith (prog has) {} q = .ok s ∧ Run has (Good q) s

/-- The state in which the arguments get their tags. -/
noncomputable abbrev entry (cm : CallerMemory) (tags : Nat)
    (tb : MiriTbState) : StateTb :=
  let st := allocated cm (entryMemoryWithCaller cm)
  { frames := [], nextFrameId := 2, nextTag := st.nextTag + tags
    tbState := tb, memTags := [], allocRootTags := st.allocRootTags
    callerMem := cm, mem := entryMemoryWithCaller cm }

/-- The kernel for a slice in an allocation. -/
theorem verified_some {has : X86Feature → Bool} {cm : CallerMemory}
    {args : List Val} {aid aid₂ : AllocId} {off₁ len off₂ : UInt64}
    {a₂ : Allocation} {b : Nat}
    (hq : ValidEntryArgsTb Captured.body_0 ⟨args, cm⟩)
    (h : CallerArgs ⟨args, cm⟩ ⟨some aid, off₁, .isize⟩ len aid₂ off₂ a₂ b) :
    Verified has ⟨args, cm⟩ := by
  let ⟨hargs, _, hcm, hslice, hscalar, hdisjoint, hplain⟩ := h
  dsimp only at hargs hcm hslice hscalar hdisjoint hplain
  subst hargs
  let ⟨s, bs, hgiven, hid, hoff, hlen, hv, hbs, hb⟩ :=
    slice_bytes hcm hplain hslice
  have hoff' : off₁ = UInt64.ofNat s.off := by
    rw [hoff]
    exact (UInt64.ofNat_toNat).symm
  have hlen' : len = UInt64.ofNat s.len := by
    rw [hlen]
    exact (UInt64.ofNat_toNat).symm
  subst hid hoff' hlen'
  let m := entryMemoryWithCaller cm
  let st := allocated cm m
  let N := st.nextTag
  let c : Rest := ⟨has, cm, .ptrTag (some N), aid₂, off₂,
    .ptrTag (some (N + 1))⟩
  let e := s.env c
  have hs : Scalar e m a₂ b := hscalar e rfl rfl
  have hnone : findAllocation s.given.nextAllocId s.given.allocations = none :=
    findAllocation_none_of_canonicalMem_ge hv.canon (Nat.le_refl _)
  have hd : Disjoint s aid₂ off₂.toNat := {
    slice := fun he => by
      have hf := hv.find
      rw [he, hnone] at hf
      cases hf
    scalar := fun he => by
      have hf : findAllocation aid₂ (entryMemoryWithCaller cm).allocations =
        some a₂ := hs.held.find
      rw [← hgiven, he, hnone] at hf
      cases hf
    both := fun he hin => by
      have h := disjoint_bytes (s := ⟨s.a.allocId, s.off, s.len⟩)
        (t := ⟨aid₂, off₂.toNat, 1⟩) (by
          have h := hdisjoint _ rfl
          rw [off_toNat hv, len_toNat hv] at h
          exact h) rfl s.a.allocId off₂.toNat
      rw [he, Anneal.InitLemmas.nat_beq_refl, Segments.inside_iff.mpr hin,
        Segments.inside_iff.mpr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩] at h
      cases h }
  have hfind : findAllocation s.a.allocId m.allocations = some s.a := by
    have h := hv.find
    rw [hgiven] at h
    exact h
  have hstart : Runs (entrySpans s aid₂ off₂.toNat) (rootOf st)
      (fun i => N + i) st.tbState [] (entryOps ++ [.check (since (past 3))]) :=
    start hcm (fun t ht => by
      cases ht with
      | head => exact ⟨s.a, hfind, hv.bounds⟩
      | tail _ ht => cases ht with
        | head => exact ⟨a₂, hs.held.find, Nat.le_of_ble_eq_true hs.held.bounds⟩
        | tail _ ht => cases ht)
      fun t _ x => entry_runs _ _ _ _ (hd.bytes t.aid x)
  let ⟨tb1, h1, hr1⟩ := hstart.enter rfl
  have hlive : Live m .mut ⟨s.a.allocId, s.off, s.len⟩ :=
    ⟨s.a, hfind, hv.live, fun _ hn => hv.writable hn⟩
  let ⟨tb2, h2, hr2⟩ := reborrow (st := entry cm 0 tb1) (req := .mut)
    (pt := bytesTy) (v := e.octets) (vtables := []) (sff := []) hr1 rfl rfl
    (slice_points hv) hlive rfl
  let ⟨tb3, h3, hr3⟩ := reborrow (st := entry cm 1 tb2) (req := .shared)
    (pt := octet) (v := e.scalar) (vtables := []) (sff := []) hr2 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a₂, hs.held.find, hs.held.live, fun h => nomatch h⟩ rfl
  let x : Trees := ⟨tb3, 2, N + 2, st.allocRootTags⟩
  have hinit : initStateTbWith (prog has) {} ⟨[e.octets, e.scalar], cm⟩ =
      .ok (e.at_ m x 0 0 [] [val 0 .unit]) := by
    refine (Entry.init (p := prog has) (progMeta := {})
      (q := ⟨[e.octets, e.scalar], cm⟩) (body := Captured.body_0)
      (st := entry cm 2 tb3) (tags := [e.tag₁, e.tag₂])
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hq h1 ?_).trans (by
        unfold tbEnterBody
        rw [may_break_refs]
        rfl)
    have htags : [e.octets, e.scalar].map
        (tbStampValFromRoots st.allocRootTags) =
          [.ptrTag (some (rootOf st s.a.allocId)),
            .ptrTag (some (rootOf st aid₂))] := by
      show [TbTagVal.ptrTag (tbLookupRootTag s.a.allocId st.allocRootTags),
        TbTagVal.ptrTag (tbLookupRootTag aid₂ st.allocRootTags)] = _
      rw [show tbLookupRootTag s.a.allocId st.allocRootTags = _ from
          root_tag hfind,
        show tbLookupRootTag aid₂ st.allocRootTags = _ from
          root_tag hs.held.find]
    show tbRetagParamsLoop {} (entry cm 0 tb1) (some 1) 1
      [.ref .mut bytesTy, .ref .shared octet] [e.octets, e.scalar]
      ([e.octets, e.scalar].map (tbStampValFromRoots st.allocRootTags)) [] = _
    rw [htags]
    exact retag h2 (retag h3 rfl)
  refine ⟨_, hinit, ?_⟩
  have hs' : Scalar e s.given a₂ b := by rw [hgiven]; exact hs
  have hslice' : refValidInMem s.given .mut bytesTy e.octets = .ok () := by
    rw [hgiven]
    exact hslice
  have hroot : rootOf st s.given.nextAllocId = 0 := by
    have h := hnone
    rw [show s.given.allocations = m.allocations by rw [hgiven]] at h
    exact no_root h
  have hlive₂ : Live s.given .shared ⟨aid₂, off₂.toNat, 1⟩ :=
    ⟨a₂, hs'.held.find, hs'.held.live, fun h => nomatch h⟩
  show Run has _ (e.at_ (entryMemoryWithCaller cm) x 0 0 [] [val 0 .unit])
  rw [← hgiven]
  refine setup hv hd hb hs' hslice' hroot rfl rfl hr3
    fun root w a x T ha hh => ?_
  refine loop hv hd (Nat.div_mul_le_self _ _) ha (fun x T bs hbs hh =>
    finish hv hd (fun bs x hbs => live_elsewhere hv hlive₂ hbs x) ha hbs hh
      fun bs hbs => ?_) (s.len / 64) 0 x T bs (Nat.zero_add _) hbs hh
  let ⟨ho, hw, hvalid⟩ := returned hv hcm hgiven hbs (s.len / 64)
    (e.locals (·.1) [] [val 0 .unit])
  have hkeeps : Keeps (entryMemoryWithCaller cm)
      (entryMemoryWithCaller (extractCallerMemory cm (s.mem bs))) := by
    refine Keeps.caller ?_
    rw [← hgiven, mem_overwrite hbs]
    exact .overwrite hv.find (by rw [plain_len, hbs]; exact hv.bounds)
      (plain_init bs)
  show e.Ends _ (extractReturnMemoryV2 cm _ _)
  rw [ho]
  refine ⟨slice_valid hkeeps hslice, octet_any.valid hkeeps hs.valid, .unit,
    extractCallerMemory cm (s.mem bs), rfl, ⟨rfl, hvalid, rfl, rfl, rfl, rfl⟩,
    e.start, e.len, e.scalar, rfl, rfl, bs, s.mem bs, ?_, ?_, rfl⟩
  · rw [len_toNat hv]
    exact hbs
  · rw [off_toNat hv]
    exact hw

/-! ## An empty slice without an allocation

The kernel does not borrow the slice then, and the loop has no iteration.
Range 0 of the scripts is the scalar, and range 1 the range of the loop. -/

/-- What the kernel does after the first borrow of the range. -/
abbrev emptyTail : List Op := [
  .reborrow 1 4 5 .mutable none false, .enter 5,
  .reborrow 1 5 6 .mutable (some 5) true, .access 1 6 .read, .exit 5,
  .access 1 0 .write, .enter 6, .exit 6, .exit 1, .onlyOwn 0 1]

/-- What it does from the entry to the return. -/
abbrev emptyOps : List Op :=
  .enter 1 :: .reborrow 0 0 1 .shared (some 1) true ::
    byteOps 2 0 1 (.enter 3 :: .exit 3 :: .enter 4 :: .exit 4 :: .forget 3 1 ::
      .access 1 0 .write :: .reborrow 1 0 4 .mutable none false :: emptyTail)

theorem empty_runs : ∀ h b : Bool, run [h] [h && b] emptyOps [] rootTree
    rootEntries = true := by
  decide +kernel

theorem empty_range_runs : ∀ b : Bool, run [false, true] [false, b]
    (.access 1 0 .write :: .reborrow 1 0 4 .mutable none false :: emptyTail)
      [⟨1, [(0, 1)]⟩] rootTree rootEntries = true := by
  decide +kernel

/-- The environment for such a slice. -/
noncomputable abbrev Rest.empty (c : Rest) (off₁ : UInt64) : Env :=
  { has := c.has, cm := c.cm, aid₁ := none, off₁ := off₁, len := 0
    tag₁ := c.tag₁, aid₂ := c.aid₂, off₂ := c.off₂, tag₂ := c.tag₂ }

section

variable {c : Rest} {off₁ : UInt64} {m : MemoryState} {spans : List Span}
  {root : AllocId → Nat} {T : Nat → Nat} {F : List MiriFrameProtectors}
  {ops : List Op} {x : Trees}

/-- A call whose frame protects nothing. -/
theorem empty_frame (hr : Runs spans root T x.tb F
      (.enter x.fid :: .exit x.fid :: ops))
    (hF : miriFindFrame? x.fid F = none ∧
      miriFindFrame? x.fid (⟨x.fid, []⟩ :: F) = some ⟨x.fid, []⟩ ∧
      Op.frames (⟨x.fid, []⟩ :: F) (.exit x.fid) = F) :
    ∃ tb tb', miriBeginFrame x.tb x.fid = .ok tb ∧
      miriExitCallFrame m tb x.fid = .ok tb' ∧ Runs spans root T tb' F ops := by
  let ⟨tb, h1, hr1⟩ := hr.enter hF.1
  let ⟨tb', h2, hr2⟩ := exit_protected (m := m) hr1 hF.2.1 rfl
    fun _ h => nomatch h
  rw [hF.2.2] at hr2
  exact ⟨tb, tb', h1, h2, hr2⟩

theorem empty_pointer {d b i : Nat} {unset : List Nat} {vals : Locals}
    (hvalid : refValidInMem m .mut bytesTy (c.empty off₁).octets = .ok ())
    (hr : Runs spans root T x.tb F (.enter x.fid :: .exit x.fid :: ops))
    (hF : miriFindFrame? x.fid F = none ∧
      miriFindFrame? x.fid (⟨x.fid, []⟩ :: F) = some ⟨x.fid, []⟩ ∧
      Op.frames (⟨x.fid, []⟩ :: F) (.exit x.fid) = F) :
    ∃ tb, Calls (c.empty off₁) m .mut (.sliceAsMutPtr byte) d
        (.rawPtr .mut byte) b i unset vals x ⟨tb, x.fid + 1, x.nt, x.roots⟩
        (.ptrTag none) (.ptr (c.empty off₁).start) (.ptrTag none) ∧
      Runs spans root T tb F ops := by
  let ⟨tb, tb', h1, h2, hr'⟩ := empty_frame (m := m) hr hF
  refine ⟨tb', ?_, hr'⟩
  have hcall : execCoreCallOp m (.sliceAsMutPtr byte)
      [(.ref .mut bytesTy, (c.empty off₁).octets)] (.rawPtr .mut byte) =
        .ok (.ptr (c.empty off₁).start) := by
    dsimp only [execCoreCallOp]
    rw [hvalid]
    rfl
  unfold Calls
  dsimp only [execCoreCallTb]
  rw [begin_call (tmeta := { ({} : TbTypeMeta) with implicitWrites := false })
    (st := (c.empty off₁).at_ m x b i unset vals) h1 rfl]
  dsimp only
  rw [show execCoreCallOp ((c.empty off₁).at_ m x b i unset vals).mem _ _ _ = _
    from hcall]
  exact end_call h2

theorem empty_len {d b i : Nat} {unset : List Nat} {vals : Locals}
    (hvalid : refValidInMem m .shared bytesTy (c.empty off₁).octets = .ok ())
    (hr : Runs spans root T x.tb F (.enter x.fid :: .exit x.fid :: ops))
    (hF : miriFindFrame? x.fid F = none ∧
      miriFindFrame? x.fid (⟨x.fid, []⟩ :: F) = some ⟨x.fid, []⟩ ∧
      Op.frames (⟨x.fid, []⟩ :: F) (.exit x.fid) = F) :
    ∃ tb, Calls (c.empty off₁) m .shared .sliceLen d (.int .isize false) b i
        unset vals x ⟨tb, x.fid + 1, x.nt, x.roots⟩ (.ptrTag none) (usize 0)
        .none ∧
      Runs spans root T tb F ops := by
  let ⟨tb, tb', h1, h2, hr'⟩ := empty_frame (m := m) hr hF
  refine ⟨tb', ?_, hr'⟩
  have hcall : execCoreCallOp m .sliceLen
      [(.ref .shared bytesTy, (c.empty off₁).octets)] (.int .isize false) =
        .ok (usize 0) := by
    dsimp only [execCoreCallOp]
    rw [hvalid]
    rfl
  unfold Calls
  dsimp only [execCoreCallTb]
  rw [begin_call (tmeta := {}) (st := (c.empty off₁).at_ m x b i unset vals) h1
    rfl]
  dsimp only
  rw [show execCoreCallOp ((c.empty off₁).at_ m x b i unset vals).mem _ _ _ = _
    from hcall]
  exact end_call h2

end

/-- The kernel for such a slice, from the entry to the return. -/
theorem run_empty {c : Rest} {off₁ : UInt64} {m : MemoryState}
    {post : TerminalOut → Prop} (hcanon : CanonicalMem m)
    (hslice : refValidInMem m .mut bytesTy (c.empty off₁).octets = .ok ())
    {al : Allocation} {b : Nat} (hs : Scalar (c.empty off₁) m al b)
    {root : AllocId → Nat} {N : Nat} {tb : MiriTbState}
    {roots : List (AllocId × Nat)} (hroot : root m.nextAllocId = 0)
    (h2 : c.tag₂ = .ptrTag (some N))
    (hr : Runs [⟨c.aid₂, c.off₂.toNat, 1⟩] root (fun i => N + i) tb
      [⟨1, [(0, 1)]⟩] (emptyOps.drop 2))
    (hk : (c.empty off₁).Ends post (extractReturnMemoryV2 c.cm
      (withAlloc m { slotOf m 3 (rangeBytes 0 0) with live := false })
        ((c.empty off₁).locals (·.1) [] [val 0 .unit]))) :
    Run c.has post ((c.empty off₁).at_ m ⟨tb, 2, N + 1, roots⟩ 0 0 []
      [val 0 .unit]) := by
  let e := c.empty off₁
  let T : Nat → Nat := fun i => N + i
  let ⟨vs, hdec, hlen, htable, hat⟩ := table_exists
  have hshared : refValidInMem m .shared bytesTy e.octets = .ok () :=
    refValid_shared_of_mut hslice
  refine scalar_byte (e := e) (x := ⟨tb, 2, N + 1, roots⟩) (i := 0) (p := 1)
    hdec htable hs hr rfl rfl ⟨rfl, rfl, rfl, rfl⟩ h2 rfl rfl
    fun tb1 hr1 => ?_
  refine matrix hlen hs.lt (hat b hs.lt) fun w a ha => ?_
  let x1 : Trees := ⟨tb1, 3, N + 3, roots⟩
  let ⟨tb2, h3, hr2⟩ := empty_pointer (off₁ := off₁) (c := c) (x := x1)
    (d := 12) (b := 3) (i := 4) (unset := [12])
    (vals := base w a ++ [val 13 e.octets (.ptrTag none)]) hslice hr1
    ⟨rfl, rfl, rfl⟩
  let x2 : Trees := ⟨tb2, 4, N + 3, roots⟩
  refine as_mut_ptr_block (y := x1) (z := x2) hslice rfl h3 ?_
  let ⟨tb3, h4, hr3⟩ := empty_len (off₁ := off₁) (c := c) (x := x2) (d := 18)
    (b := 4) (i := 8) (unset := [15, 16, 17, 18])
    (vals := e.loop w a (.ptrTag none) ++ [val 19 e.octets (.ptrTag none)])
    hshared hr2 ⟨rfl, rfl, rfl⟩
  let x3 : Trees := ⟨tb3, 5, N + 3, roots⟩
  refine range_block (y := x2) (z := x3) (len := 0) (by decide) hshared rfl h4
    ?_
  -- The first borrow of the range
  let r := m.nextAllocId
  let t : TbTagVal := .ptrTag none
  let l := e.loop w a t ++ [val 21 (range 0 0), val 23 .unit]
  let ⟨tb4, h5, hr4⟩ := Locals.borrow (tmeta := {}) (d := 26) (src := 21)
    (tys := Captured.body_0.locals) (vtables := []) (req := .mut)
    (ty := rangeTy) (lay := ⟨16, 3⟩) (v := range 0 0) (old := .none) (k := 3)
    (bytes := rangeBytes 0 0) (st := e.at_ m x3 8 4 [15, 24, 25, 26] l)
    (ls := e.locals (·.1) [15, 24, 25, 26] l)
    (ts := e.locals (·.2) [15, 24, 25, 26] l)
    (ls' := e.locals (·.1) [15, 24, 25, 26] (e.next w a t r))
    (ts' := e.locals (·.2) [15, 24, 25, 26] (e.next w a t r)) hr3 rfl rfl
    hcanon hroot (Nat.succ_ne_zero _) rfl rfl rfl rfl (by decide) (by decide)
    (range_encodes (by decide) (by decide)) rfl rfl rfl rfl rfl
    ((slot_range hcanon (by decide) (by decide)).valid .mut) rfl rfl rfl rfl
    empty_range_runs
  let x4 : Trees := ⟨tb4, 5, N + 5, (r, N + 3) :: roots⟩
  let m1 := withSlot m 3 (rangeBytes 0 0)
  let al1 := slotOf m 3 (rangeBytes 0 0)
  have hrange : IsRange m1 r al1 0 0 :=
    slot_range hcanon (by decide) (by decide)
  refine first_borrow (y := x4) (t' := .ptrTag (some (N + 4))) (m' := m1) h5 rfl
    rfl ?_
  -- `Iterator::next`
  let L := e.head w a t (.ptrTag (some (N + 4))) r
  let ⟨tb5, h6, hr5⟩ := reborrow (st := e.at_ m1 x4 8 5 [15, 24, 25] L)
    (i := 1) (parent := 4) (new := 5) (req := .mut) (prot := none)
    (implicit := false) (pt := rangeTy) (v := rangeRef r) (vtables := [])
    (sff := []) hr4 rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (hrange.live_ .mut)
    rfl
  let x5 : Trees := ⟨tb5, 5, N + 6, (r, N + 3) :: roots⟩
  let ⟨tb6, h7, hr6⟩ := next_none (st := e.at_ m1 x5 8 6 [15, 24]
      (L ++ [val 25 (rangeRef r) (.ptrTag (some (N + 5)))]))
    (i := 1) (parent := 5) (new := 6) (tmeta := {}) (d := 24) (vtables := [])
    hrange (Nat.lt_irrefl 0) hr5 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl
  let x6 : Trees := ⟨tb6, 6, N + 7, (r, N + 3) :: roots⟩
  refine next_block (y := x5) (z := x6) (m' := m1)
    (t'' := .ptrTag (some (N + 5))) (item := .optionVal none) rfl
    (hrange.valid .mut) h6 h7 (none_block ?_)
  -- The end of the loop
  have hne : c.aid₂ ≠ r := fun hid => by
    have hfind : findAllocation c.aid₂ m.allocations = some al := hs.held.find
    rw [hid, findAllocation_none_of_canonicalMem_ge hcanon (Nat.le_refl _)]
      at hfind
    cases hfind
  let m2 := withAlloc m { al1 with live := false }
  have hnone : findAllocation al1.allocId m.allocations = none :=
    findAllocation_none_of_canonicalMem_ge hcanon (Nat.le_refl _)
  have hended : Locals.ended m1 al1 = m2 :=
    congrArg (fun allocs : List Allocation => ({ m1 with
        allocations := allocs } : MemoryState))
      (replace_last (x := { al1 with live := false }) (a := al1) rfl hnone)
  let l6 := e.tail w a t ++ [val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)]
  let ⟨tb7, h8, hr7⟩ := Locals.drop (st := e.at_ m1 x6 12 4 [15] l6) (i := 1)
    (aid := r) (a := al1) (m := m2) hr6 rfl rfl lookup_new hrange.find rfl rfl
    rfl hended (Nat.ne_of_gt hcanon.nextAllocPos) fun f hf q hq => by
      cases hf with
      | tail _ hf => cases hf
      | head =>
        cases hq with
        | head => exact hne
        | tail _ hq => cases hq
  let x7 : Trees := ⟨tb7, 6, N + 7, (r, N + 3) :: roots⟩
  refine drop_block (m' := m2) (y := x7) h8 ?_
  have hshared2 : refValidInMem m2 .shared bytesTy e.octets = .ok () := hshared
  let ⟨tb8, h9, hr8⟩ := empty_len (off₁ := off₁) (c := c) (m := m2) (x := x7)
    (d := 47) (b := 12) (i := 11) (unset := [46, 47])
    (vals := e.tail w a t ++ [val 48 e.octets t]) hshared2 hr7 ⟨rfl, rfl, rfl⟩
  let x8 : Trees := ⟨tb8, 7, N + 7, (r, N + 3) :: roots⟩
  refine rest_block (y := x7) (z := x8) (len := 0) (by decide) hshared2 rfl h9
    (no_rest (n := 0) ?_)
  let ⟨tb9, h10, hr9⟩ := exit_protected (m := m2) (f := ⟨1, [(0, 1)]⟩) hr8 rfl
    rfl fun q hq => by
      cases hq with
      | head => exact ⟨al, Anneal.Generic.findAllocation_append_left
          hs.held.find, hs.held.live, fun h => nomatch h⟩
      | tail _ hq => cases hq
  exact return_block h10 (pointers_kept_empty rfl h2 fun _ hs =>
    (hr9.onlyOwn rfl hs).1) hk

theorem returned_empty {cm : CallerMemory} (hcm : validCallerMemory cm = true)
    (x : Allocation) (hx : x.live = false) (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (withAlloc (entryMemoryWithCaller cm) x) locals =
      cm := by
  refine (extractReturnMemoryV2_of_sub_or_dead _ fun a ha => ?_).trans ?_
  · cases List.mem_append.mp ha with
    | inl ha => exact .inl (mem_allocIdsOf ha)
    | inr ha =>
      cases ha with
      | head => exact .inr hx
      | tail _ ha => cases ha
  · have h : extractCallerMemory cm (withAlloc (entryMemoryWithCaller cm) x) =
        extractCallerMemory cm (entryMemoryWithCaller cm) :=
      congrArg CallerMemory.mk (extract_with _ _ fun a ha => find_member ha)
    exact h.trans ((extractReturnMemoryV2_entry cm []).symm.trans
      (extractReturnMemoryV2_entry_eq [] hcm))

/-- The kernel for an empty slice without one. -/
theorem verified_none {has : X86Feature → Bool} {cm : CallerMemory}
    {args : List Val} {aid₂ : AllocId} {off₁ len off₂ : UInt64}
    {a₂ : Allocation} {b : Nat}
    (hq : ValidEntryArgsTb Captured.body_0 ⟨args, cm⟩)
    (h : CallerArgs ⟨args, cm⟩ ⟨none, off₁, .isize⟩ len aid₂ off₂ a₂ b) :
    Verified has ⟨args, cm⟩ := by
  let ⟨hargs, _, hcm, hslice, hscalar, _, _⟩ := h
  dsimp only at hargs hcm hslice hscalar
  subst hargs
  have hlen : len = 0 := by
    let ⟨_, _, hnone, _⟩ :=
      sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hslice)
    have h0 : UInt64.ofNat len.toNat = 0 := by rw [(hnone rfl).2]; rfl
    exact UInt64.ofNat_toNat.symm.trans h0
  subst hlen
  let m := entryMemoryWithCaller cm
  let st := allocated cm m
  let N := st.nextTag
  let c : Rest := ⟨has, cm, .ptrTag none, aid₂, off₂, .ptrTag (some N)⟩
  let e := c.empty off₁
  have hs : Scalar e m a₂ b := hscalar e rfl rfl
  have hcanon : CanonicalMem m := canonicalMem_entryMemoryWithCaller hcm
  have hstart : Runs [⟨aid₂, off₂.toNat, 1⟩] (rootOf st) (fun i => N + i)
      st.tbState [] emptyOps :=
    start hcm (fun t ht => by
      cases ht with
      | head => exact ⟨a₂, hs.held.find, Nat.le_of_ble_eq_true hs.held.bounds⟩
      | tail _ ht => cases ht) fun t _ x => empty_runs _ _
  let ⟨tb1, h1, hr1⟩ := hstart.enter rfl
  let ⟨tb2, h2, hr2⟩ := reborrow (st := entry cm 0 tb1) (req := .shared)
    (pt := octet) (v := e.scalar) (vtables := []) (sff := []) hr1 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a₂, hs.held.find, hs.held.live, fun h => nomatch h⟩ rfl
  let x : Trees := ⟨tb2, 2, N + 1, st.allocRootTags⟩
  have hinit : initStateTbWith (prog has) {} ⟨[e.octets, e.scalar], cm⟩ =
      .ok (e.at_ m x 0 0 [] [val 0 .unit]) := by
    refine (Entry.init (p := prog has) (progMeta := {})
      (q := ⟨[e.octets, e.scalar], cm⟩) (body := Captured.body_0)
      (st := entry cm 1 tb2) (tags := [e.tag₁, e.tag₂])
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hq h1 ?_).trans (by
        unfold tbEnterBody
        rw [may_break_refs]
        rfl)
    have htags : [e.octets, e.scalar].map
        (tbStampValFromRoots st.allocRootTags) =
          [.ptrTag none, .ptrTag (some (rootOf st aid₂))] := by
      show [TbTagVal.ptrTag none,
        TbTagVal.ptrTag (tbLookupRootTag aid₂ st.allocRootTags)] = _
      rw [show tbLookupRootTag aid₂ st.allocRootTags = _ from
        root_tag hs.held.find]
    show tbRetagParamsLoop {} (entry cm 0 tb1) (some 1) 1
      [.ref .mut bytesTy, .ref .shared octet] [e.octets, e.scalar]
      ([e.octets, e.scalar].map (tbStampValFromRoots st.allocRootTags)) [] = _
    rw [htags]
    exact retag (st1 := entry cm 0 tb1) rfl (retag h2 rfl)
  refine ⟨_, hinit, ?_⟩
  have hroot : rootOf st m.nextAllocId = 0 :=
    no_root (findAllocation_none_of_canonicalMem_ge hcanon (Nat.le_refl _))
  refine run_empty hcanon hslice hs hroot rfl hr2 ?_
  show e.Ends _ (extractReturnMemoryV2 cm _ _)
  rw [returned_empty hcm _ rfl]
  exact ⟨hslice, hs.valid, .unit, cm, rfl, ⟨rfl, hcm, rfl, rfl, rfl, rfl⟩,
    e.start, e.len, e.scalar, rfl, rfl, rfl⟩

/-- The kernel, for every valid call. -/
theorem verified {has : X86Feature → Bool} {q : Query}
    (hq : ValidEntryArgsTb Captured.body_0 q) (hsafe : Spec.plainArgs q) :
    Verified has q := by
  let ⟨args, cm⟩ := q
  let ⟨⟨aid, off₁, w⟩, len, aid₂, off₂, a₂, b, h⟩ := caller_args hq hsafe
  have hw : w = .isize := h.width
  subst hw
  cases aid with
  | none => exact verified_none hq h
  | some aid => exact verified_some hq h

end Kernel
