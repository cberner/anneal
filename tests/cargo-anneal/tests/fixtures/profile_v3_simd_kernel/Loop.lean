-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Memory
import Setup
import Store
import Tail

/-! The loop invariant: every iteration keeps it, and the kernel returns from
the end of the loop. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Fields
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Segments Anneal.MiriTreeBorrows.Steps
open Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

/-! ## The ranges of the scripts -/

/-- The frame of the kernel, which protects the references from the caller. -/
abbrev frames : List MiriFrameProtectors := [⟨1, [(0, 1), (1, 2)]⟩]

/-- A call that protects one tag leaves that frame as it is. -/
theorem nests {fid : Nat} (h : 1 ≠ fid) (i new : Nat) :
    Nests frames fid i new := by
  unfold Nests
  simp [miriRegisterProtectorOpt, miriFindFrame?, miriCheckFrameOpt,
    miriEndCall, h]

section

variable (s : Buf) (aid₂ off₂ : Nat)

abbrev entrySpans : List Span :=
  [⟨s.a.allocId, s.off, s.len⟩, ⟨aid₂, off₂, 1⟩]

/-- The slice, the scalar, and the range of the loop. -/
abbrev loopSpans : List Span :=
  entrySpans s aid₂ off₂ ++ [⟨s.given.nextAllocId, 0, 16⟩]

/-- At the head of the loop, also the `done` bytes before. -/
abbrev headSpans (done : Nat) : List Span :=
  loopSpans s aid₂ off₂ ++ [⟨s.a.allocId, s.off, done⟩]

abbrev iterSpans (done : Nat) : List Span :=
  headSpans s aid₂ off₂ done ++
    [⟨s.a.allocId, s.off + done, 64⟩, ⟨s.a.allocId, s.off, done + 64⟩,
      ⟨s.given.nextAllocId, 0, 8⟩]

abbrev lastSpans (done rest : Nat) : List Span :=
  headSpans s aid₂ off₂ done ++ [⟨s.a.allocId, s.off + done, rest⟩]

end

/-- The scalar is not in the slice, and neither is in the new allocation. -/
structure Disjoint (s : Buf) (aid₂ off₂ : Nat) : Prop where
  slice : s.a.allocId ≠ s.given.nextAllocId
  scalar : aid₂ ≠ s.given.nextAllocId
  both : aid₂ = s.a.allocId → ¬ (s.off ≤ off₂ ∧ off₂ < s.off + s.len)

theorem beq_and {a b c : Nat} (h : a ≠ b) :
    (Nat.beq a c && Nat.beq b c) = false := by
  cases ha : Nat.beq a c with
  | false => rfl
  | true =>
    cases hb : Nat.beq b c with
    | false => rfl
    | true => exact absurd ((nat_eq_of_beq ha).trans (nat_eq_of_beq hb).symm) h

section

variable {s : Buf} {aid₂ off₂ : Nat} (h : Disjoint s aid₂ off₂)

include h

theorem Disjoint.bytes (aid x : Nat) :
    ((Nat.beq s.a.allocId aid && inside s.off s.len x) &&
      (Nat.beq aid₂ aid && inside off₂ 1 x)) = false := by
  refine bool_eq_false_of_ne_true fun hb => ?_
  have h1 := bool_and_left hb
  have h2 := bool_and_right hb
  have he : aid₂ = s.a.allocId := (nat_eq_of_beq (bool_and_left h2)).trans
    (nat_eq_of_beq (bool_and_left h1)).symm
  have hx := inside_iff.mp (bool_and_right h1)
  have hy := inside_iff.mp (bool_and_right h2)
  exact h.both he (by omega)

theorem Disjoint.apart (aid x : Nat) : Apart (Nat.beq s.a.allocId aid)
    (Nat.beq aid₂ aid) (Nat.beq s.given.nextAllocId aid)
    (inside s.off s.len x) (inside off₂ 1 x) = true := by
  unfold Apart
  rw [h.bytes, beq_and h.slice, beq_and h.scalar]
  rfl

end

/-- A byte in a part of a range is in the range. -/
theorem and_inside {b : Bool} {off n off' n' x : Nat} (h1 : off ≤ off')
    (h2 : off' + n' ≤ off + n) :
    (b && inside off n x && inside off' n' x) = (b && inside off' n' x) := by
  cases hi : inside off' n' x with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
    have h := inside_iff.mp hi
    rw [inside_iff.mpr (show off ≤ x ∧ x < off + n by omega), Bool.and_true]

theorem inside_append {off a b x : Nat} :
    (inside off a x || inside (off + a) b x) = inside off (a + b) x := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, inside_iff, inside_iff, inside_iff]
  omega

theorem inside_split {off a b x : Nat} :
    (inside off a x && inside (off + a) b x) = false := by
  refine bool_eq_false_of_ne_true fun h => ?_
  have h1 := inside_iff.mp (bool_and_left h)
  have h2 := inside_iff.mp (bool_and_right h)
  omega

section

variable {s : Buf} {aid₂ off₂ : Nat} (h : Disjoint s aid₂ off₂)

include h

theorem first_follows (aid x : Nat) :
    follows (inAlloc aid (loopSpans s aid₂ off₂))
      (withByte aid x (loopSpans s aid₂ off₂)) (past 3)
      (inAlloc aid (headSpans s aid₂ off₂ 0))
      (withByte aid x (headSpans s aid₂ off₂ 0)) [.check (since (past 3))] =
        true := by
  have h0 : (Nat.beq s.a.allocId aid && inside s.off 0 x) = false := by
    rw [inside_false (by omega), Bool.and_false]
  have hr := first_runs _ _ _ _ _ (inside 0 16 x) (h.apart aid x)
  rw [← h0] at hr
  exact hr

theorem iter_follows {done : Nat} (hdone : done + 64 ≤ s.len) (aid x : Nat) :
    follows (inAlloc aid (headSpans s aid₂ off₂ done))
      (withByte aid x (headSpans s aid₂ off₂ done)) (past 3)
      (inAlloc aid (iterSpans s aid₂ off₂ done))
      (withByte aid x (iterSpans s aid₂ off₂ done)) (iterOps 5) = true := by
  have hr := iter_runs _ _ _ _ _ (inside 0 16 x) (inside s.off done x)
    (inside (s.off + done) 64 x) (inside 0 8 x) (h.apart aid x) inside_split
  rw [inside_append, and_inside (by omega) (by omega),
    and_inside (by omega) (by omega), and_inside (by omega) (by omega),
    and_inside (by omega) (by omega)] at hr
  exact hr

theorem next_follows {done : Nat} (hdone : done + 64 ≤ s.len) (aid x : Nat) :
    follows (inAlloc aid (iterSpans s aid₂ off₂ done))
      (withByte aid x (iterSpans s aid₂ off₂ done)) (past 5)
      (inAlloc aid (headSpans s aid₂ off₂ (done + 64)))
      (withByte aid x (headSpans s aid₂ off₂ (done + 64)))
      [.check (since (past 3))] = true := by
  have hr := next_runs _ _ _ _ _ (inside 0 16 x) (inside s.off done x)
    (inside (s.off + done) 64 x) (inside 0 8 x) (h.apart aid x) inside_split
  rw [inside_append, and_inside (by omega) (by omega),
    and_inside (by omega) (by omega), and_inside (by omega) (by omega),
    and_inside (by omega) (by omega)] at hr
  exact hr

theorem last_follows {done rest : Nat} (hrest : done + rest ≤ s.len)
    (aid x : Nat) :
    follows (inAlloc aid (headSpans s aid₂ off₂ done))
      (withByte aid x (headSpans s aid₂ off₂ done)) (past 3)
      (inAlloc aid (lastSpans s aid₂ off₂ done rest))
      (withByte aid x (lastSpans s aid₂ off₂ done rest))
      (exitOps 5 (lastOps 7)) = true := by
  have hr := last_runs _ _ _ _ _ (inside 0 16 x) (inside s.off done x)
    (inside (s.off + done) rest x) (h.apart aid x) inside_split
  rw [and_inside (by omega) (by omega), and_inside (by omega) (by omega)] at hr
  exact hr

theorem no_rest_follows {done : Nat} (hdone : done ≤ s.len) (aid x : Nat) :
    follows (inAlloc aid (headSpans s aid₂ off₂ done))
      (withByte aid x (headSpans s aid₂ off₂ done)) (past 3)
      (inAlloc aid (headSpans s aid₂ off₂ done))
      (withByte aid x (headSpans s aid₂ off₂ done)) (exitOps 5 endOps) =
        true := by
  have hr := no_rest_runs _ _ _ _ _ (inside 0 16 x) (inside s.off done x)
    (h.apart aid x)
  rw [and_inside (by omega) (by omega)] at hr
  exact hr

end

/-- Each range of `spans'` is in a range of `spans`. -/
def Within (spans' spans : List Span) : Prop :=
  ∀ s', s' ∈ spans' → ∃ s, s ∈ spans ∧ s.aid = s'.aid ∧
    s'.off + s'.size ≤ s.off + s.size

theorem Within.append {xs ys zs : List Span} (h1 : Within xs zs)
    (h2 : Within ys zs) : Within (xs ++ ys) zs := fun s hs =>
  (List.mem_append.mp hs).elim (h1 s) (h2 s)

theorem Within.sub {xs ys zs : List Span} (h : ∀ s, s ∈ xs → s ∈ ys) :
    Within xs (ys ++ zs) := fun s hs =>
  ⟨s, List.mem_append.mpr (.inl (h s hs)), rfl, Nat.le_refl _⟩

theorem Within.nil {zs : List Span} : Within [] zs := fun _ h => nomatch h

theorem Within.cons {x : Span} {xs zs : List Span} (h : Within xs zs)
    (hx : ∃ s, s ∈ zs ∧ s.aid = x.aid ∧ x.off + x.size ≤ s.off + s.size) :
    Within (x :: xs) zs := fun s hs => by
  cases hs with
  | head => exact hx
  | tail _ hs => exact h s hs

section

variable {s : Buf} {aid₂ off₂ : Nat}

theorem first_within : Within (headSpans s aid₂ off₂ 0)
    (loopSpans s aid₂ off₂) :=
  .append (fun s hs => ⟨s, hs, rfl, Nat.le_refl _⟩)
    (.cons .nil ⟨_, .head _, rfl, Nat.add_le_add_left (Nat.zero_le _) _⟩)

theorem iter_within {done : Nat} (hdone : done + 64 ≤ s.len) :
    Within (iterSpans s aid₂ off₂ done) (headSpans s aid₂ off₂ done) :=
  .append (fun s hs => ⟨s, hs, rfl, Nat.le_refl _⟩)
    (.cons (.cons (.cons .nil ⟨_, .tail _ (.tail _ (.head _)), rfl,
        show 0 + 8 ≤ 0 + 16 by decide⟩)
      ⟨_, .head _, rfl, by dsimp only; omega⟩)
        ⟨_, .head _, rfl, by dsimp only; omega⟩)

theorem next_within {done : Nat} (hdone : done + 64 ≤ s.len) :
    Within (headSpans s aid₂ off₂ (done + 64)) (iterSpans s aid₂ off₂ done) :=
  .append (.sub fun _ hs => List.mem_append.mpr (.inl hs))
    (.cons .nil ⟨_, .head _, rfl, by dsimp only; omega⟩)

theorem last_within {done rest : Nat} (hrest : done + rest ≤ s.len) :
    Within (lastSpans s aid₂ off₂ done rest) (headSpans s aid₂ off₂ done) :=
  .append (fun s hs => ⟨s, hs, rfl, Nat.le_refl _⟩)
    (.cons .nil ⟨_, .head _, rfl, by dsimp only; omega⟩)

end

/-! ## The loop -/

/-- What `Env` has except the slice. -/
structure Rest where
  has : X86Feature → Bool
  cm : CallerMemory
  tag₁ : TbTagVal
  aid₂ : AllocId
  off₂ : UInt64
  tag₂ : TbTagVal

noncomputable abbrev Buf.env (s : Buf) (c : Rest) : Env :=
  { has := c.has, cm := c.cm, aid₁ := some s.a.allocId
    off₁ := UInt64.ofNat s.off, len := UInt64.ofNat s.len, tag₁ := c.tag₁
    aid₂ := c.aid₂, off₂ := c.off₂, tag₂ := c.tag₂ }

/-- The borrow trees and the counters at the head of the loop, after `k`
iterations. The pointer to the slice has the tag `p`. -/
structure AtHead (s : Buf) (c : Rest) (root : AllocId → Nat) (p k : Nat)
    (x : Trees) (T : Nat → Nat) : Prop where
  since : Since (headSpans s c.aid₂ c.off₂.toNat (k * 64)) root T x.tb frames
    (past 3)
  fid : x.fid = k + 5
  next : ∀ i, T (9 + i) = x.nt + i
  arg : c.tag₁ = .ptrTag (some (T 0))
  arg₂ : c.tag₂ = .ptrTag (some (T 1))
  ptr : T 5 = p
  roots : tbLookupRootTag s.given.nextAllocId x.roots =
    some (root s.given.nextAllocId)

/-- Frame 5 of the script has the number `k + 5`. -/
def shift (k i : Nat) : Nat := cond (Nat.blt i 5) i (k + i)

theorem shift_eq {k i : Nat} :
    (i < 5 ∧ shift k i = i) ∨ (5 ≤ i ∧ shift k i = k + i) := by
  unfold shift
  cases hb : Nat.blt i 5 with
  | true => exact .inl ⟨(nat_blt_iff _ _).mp hb, rfl⟩
  | false =>
    refine .inr ⟨Nat.le_of_not_lt fun h => ?_, rfl⟩
    rw [(nat_blt_iff _ _).mpr h] at hb
    cases hb

theorem shift_injective (k : Nat) : Rename.Injective (shift k) := by
  intro a b
  have ha := shift_eq (k := k) (i := a)
  have hb := shift_eq (k := k) (i := b)
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  omega

theorem skipped {m d i : Nat} {T : Nat → Nat} (h : m ≤ i) :
    Prune.skip m d T i = T (i + d) := by
  unfold Prune.skip
  rw [ite_eq_right fun hb => Nat.not_lt_of_le h ((nat_blt_iff _ _).mp hb)]

section

variable {s : Buf} {c : Rest} {root : AllocId → Nat} {p : Nat}
  {post : TerminalOut → Prop} {w a : Val} {bs : List UInt8}

/-- The locals at the head of the loop. -/
noncomputable abbrev headState (s : Buf) (c : Rest) (w a : Val) (p n k : Nat)
    (x : Trees) (T : Nat → Nat) (bs : List UInt8) : StateTb :=
  (s.env c).at_ (withAlloc (s.mem bs) (s.loopVar k n)) x 8 5 [15, 24, 25]
    ((s.env c).head w a (.ptrTag (some p)) (.ptrTag (some (T 8)))
      s.given.nextAllocId)

/-- One iteration. -/
theorem iteration (h : s.Valid) (hd : Disjoint s c.aid₂ c.off₂.toNat)
    {n k : Nat} (hk : k < n) (hn : n * 64 ≤ s.len) {x : Trees} {T : Nat → Nat}
    (hbs : bs.length = s.len) (ha : checkValV2 a vec = true)
    (hh : AtHead s c root p k x T)
    (hnext : ∀ x T bs, bs.length = s.len → AtHead s c root p (k + 1) x T →
      Run c.has post (headState s c w a p n (k + 1) x T bs)) :
    Run c.has post (headState s c w a p n k x T bs) := by
  let ⟨tb, fid, nt, roots⟩ := x
  let ⟨hsince, hfid, hnames, harg, harg₂, hptr, hroots⟩ := hh
  dsimp only at hsince hfid hnames hroots
  subst hfid
  have hsmall := h.small
  have hin : k * 64 + 64 ≤ s.len := by omega
  let r := s.given.nextAllocId
  let e := s.env c
  let t : TbTagVal := .ptrTag (some p)
  have hr0 : Runs (iterSpans s c.aid₂ c.off₂.toNat (k * 64)) root T tb frames
      (iterOps (k + 5)) :=
    hsince.runs (σ := shift k) (shift_injective k) (iter_within hin)
      fun s' _ x => iter_follows hd hin s'.aid x
  have hrange : IsRange (withAlloc (s.mem bs) (s.loopVar k n)) r
      (s.loopVar k n) k n := is_range h (by omega) (by omega)
  let L := e.head w a t (.ptrTag (some (T 8))) r
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ (withAlloc (s.mem bs)
      (s.loopVar k n)) ⟨tb, k + 5, nt, roots⟩ 8 5 [15, 24, 25] L)
    (i := 2) (parent := 9) (new := 10) (req := .mut) (prot := none)
    (implicit := false) (pt := rangeTy) (v := rangeRef r) (vtables := [])
    (sff := []) hr0 rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (hrange.live_ .mut)
    (hnames 0)
  let y : Trees := ⟨tb1, k + 5, nt + 1, roots⟩
  let ⟨tb2, h2, hr2⟩ := next_some (st := e.at_ (withAlloc (s.mem bs)
      (s.loopVar k n)) y 8 6 [15, 24]
        (L ++ [val 25 (rangeRef r) (.ptrTag (some nt))]))
    (i := 2) (j := 6) (parent := 10) (new := 11) (tmeta := {}) (d := 24)
    (vtables := []) hrange hk (range_after h) rfl hr1 rfl rfl rfl rfl
    (nests (show 1 ≠ k + 5 by omega) 2 11) (hnames 1)
  let y2 : Trees := ⟨tb2, k + 5 + 1, nt + 2, roots⟩
  rw [show tagsFrom (root r) T 10 = nt from hnames 0] at h2
  let m := withAlloc (s.mem bs) (s.loopVar (k + 1) n)
  refine next_block (y := y) (z := y2) (m' := m) (t'' := .ptrTag (some nt))
    (item := .optionVal (some (usize k)))
    (usize_valid (show k < 2 ^ 64 by omega)) (hrange.valid .mut) h1 h2 ?_
  have hk64 : k * 64 < 2 ^ 64 := by omega
  have hadd : ∀ bs, bs.length = s.len → ptrAddInMem (withAlloc (s.mem bs)
      (s.loopVar (k + 1) n)) 1 (s.ptr 0) (k * 64) = .ok (s.ptr (k * 64)) :=
    fun bs hbs => ptr_slice h _ hbs (by omega)
  refine some_block (load_index hk64 (load_pointer hk64 rfl (hadd bs hbs) ?_))
  let ⟨v, hv, hload⟩ := load_chunk h (s.loopVar (k + 1) n) hbs hin
  have hoff : (UInt64.ofNat (s.off + k * 64)).toNat = s.off + k * 64 :=
    toNat_uint64_ofNat_lt (show s.off + k * 64 < 2 ^ 64 by omega)
  have hread : tbRawAccesses? (.ptrReadUnaligned .shared vec)
      [(.rawPtr .shared vec, .ptr (s.ptr (k * 64)))] [t] = some (.read,
        some (tagsFrom (root s.a.allocId) T 6), 64,
          [⟨s.a.allocId, s.off + k * 64⟩]) := by
    rw [show tagsFrom (root s.a.allocId) T 6 = p from hptr, ← hoff]
    rfl
  let l3 := e.body w a t (.ptrTag (some (T 8))) r k
  let ⟨tb3, h3, hr3⟩ := raw_access (st := e.at_ m y2 13 4 [15, 30]
      (l3 ++ [int 29 k, val 31 (.ptr (s.ptr (k * 64))) t]))
    (i := 4) (tag := 6) (tmeta := {}) (d := 30) (recv := { isFreeze := true })
    (vtables := []) hr2 rfl rfl hread hload rfl
  let y3 : Trees := ⟨tb3, k + 5 + 1, nt + 2, roots⟩
  refine mul_block (y := y3) hv ha h3 fun v' hv' => ?_
  refine store_index hk64 (store_pointer hv' hk64 rfl (hadd bs hbs) ?_)
  let ⟨bs', hbs', hstore⟩ := store_chunk h (s.loopVar (k + 1) n) hbs hin hv'
  have hwrite : tbRawAccesses? (.ptrWriteUnaligned vec)
      [(.rawPtr .mut vec, .ptr (s.ptr (k * 64))), (vec, v')] [t, .none] =
        some (.write, some (tagsFrom (root s.a.allocId) T 6), 64,
          [⟨s.a.allocId, s.off + k * 64⟩]) := by
    rw [show tagsFrom (root s.a.allocId) T 6 = p from hptr, ← hoff]
    rfl
  let ⟨tb4, h4, hr4⟩ := raw_access (st := e.at_ m y3 16 6 [15]
      (e.stored w a t (.ptrTag (some (T 8))) r k v v' ++
        [val 40 (.ptr (s.ptr (k * 64))) t, val 45 v']))
    (i := 4) (tag := 6) (tmeta := {}) (d := 39) (recv := { isFreeze := true })
    (vtables := []) hr3 rfl rfl hwrite hstore rfl
  let y4 : Trees := ⟨tb4, k + 5 + 1, nt + 2, roots⟩
  let m' := withAlloc (s.mem bs') (s.loopVar (k + 1) n)
  refine store_block (y := y4) (m' := m') h4 ?_
  let T' := Prune.skip 8 3 T
  have hr5 := hr4.forget (tags' := T') (fun _ => rfl) rfl
  have hrange' : IsRange m' r (s.loopVar (k + 1) n) (k + 1) n :=
    is_range h (by omega) (by omega)
  let l5 := e.next w a t r
  let ⟨tb5, h5, hr6⟩ := Locals.borrow_again (tmeta := {}) (d := 26)
    (tys := Captured.body_0.locals) (src := 21) (vtables := [])
    (ls := e.locals (·.1) [15, 24, 25, 26] l5)
    (ts := e.locals (·.2) [15, 24, 25, 26] l5)
    (st := e.at_ m' y4 8 4 [15, 24, 25, 26] l5) (i := 2) (new := 9)
    (req := .mut) (ty := rangeTy) (lay := ⟨16, 3⟩) hr5 rfl rfl hroots
    (hnames 2) rfl rfl rfl (hrange'.live_ .mut) rfl (hrange'.valid .mut) rfl rfl
  let y5 : Trees := ⟨tb5, k + 5 + 1, nt + 3, roots⟩
  have hlast := (hr6.checked.runs (σ := id) (fun _ _ => rfl)
    (next_within hin) fun s' _ x => next_follows hd hin s'.aid x).checked
  have hk1 : (k + 1) * 64 = k * 64 + 64 := by omega
  have hhead : AtHead s c root p (k + 1) y5 T' := {
    since := by rw [hk1]; exact hlast
    fid := show k + 5 + 1 = k + 1 + 5 by omega
    next := fun i => by
      rw [show T' (9 + i) = T (9 + i + 3) from skipped (by omega),
        show 9 + i + 3 = 9 + (i + 3) by omega, hnames]
      show nt + (i + 3) = nt + 3 + i
      omega
    arg := harg
    arg₂ := harg₂
    ptr := hptr
    roots := hroots }
  refine borrow_again_block (y := y5) (t' := .ptrTag (some (T' 8))) ?_
    (hnext y5 T' bs' hbs' hhead)
  rw [show T' 8 = nt + 2 from hnames 2]
  exact h5

/-- All iterations. -/
theorem loop (h : s.Valid) (hd : Disjoint s c.aid₂ c.off₂.toNat) {n : Nat}
    (hn : n * 64 ≤ s.len) (ha : checkValV2 a vec = true)
    (hlast : ∀ x T bs, bs.length = s.len → AtHead s c root p n x T →
      Run c.has post (headState s c w a p n n x T bs)) :
    ∀ (j k : Nat) (x : Trees) (T : Nat → Nat) (bs : List UInt8), k + j = n →
      bs.length = s.len → AtHead s c root p k x T →
      Run c.has post (headState s c w a p n k x T bs)
  | 0, k, x, T, bs, hk, hbs, hh => by
    subst hk
    exact hlast x T bs hbs hh
  | j + 1, k, x, T, bs, hk, hbs, hh =>
    iteration h hd (by omega) hn hbs ha hh fun x T bs hbs hh =>
      loop h hd hn ha hlast j (k + 1) x T bs (by omega) hbs hh

end

/-! ## Borrows of the slice, and calls that take them -/

section

variable {s : Buf} {c : Rest} {m : MemoryState} {spans : List Span}
  {root : AllocId → Nat} {T : Nat → Nat} {F : List MiriFrameProtectors}
  {ops : List Op} {x : Trees}

theorem off_toNat (h : s.Valid) : (UInt64.ofNat s.off).toNat = s.off :=
  toNat_uint64_ofNat_lt (show s.off < 2 ^ 64 by have := h.small; omega)

theorem len_toNat (h : s.Valid) : (UInt64.ofNat s.len).toNat = s.len :=
  toNat_uint64_ofNat_lt (show s.len < 2 ^ 64 by have := h.small; omega)

/-- The reference points to the bytes of the slice. -/
theorem slice_points (h : s.Valid) : Points bytesTy (s.env c).octets
    ⟨s.a.allocId, s.off, s.len⟩ := by
  refine ⟨(s.env c).start, rfl, off_toNat h, .inr ⟨_, rfl, ?_⟩⟩
  rw [len_toNat h]
  exact congrArg some (Nat.mul_one _)

/-- `&*octets` -/
theorem borrow_slice (h : s.Valid) {req : Mutability} {new b i : Nat}
    {unset : List Nat} {vals : Locals}
    (hr : Runs spans root T x.tb F (.reborrow 0 1 new (kindOf req) none false ::
      ops)) (h0 : Nat.blt 0 spans.length = true)
    (hspan : spanAt spans 0 = ⟨s.a.allocId, s.off, s.len⟩)
    (hlive : Live m req ⟨s.a.allocId, s.off, s.len⟩)
    (htag : c.tag₁ = .ptrTag (some (T 0)))
    (hnew : tagsFrom (root s.a.allocId) T new = x.nt) :
    ∃ tb, Borrows (s.env c) m req b i unset vals x
        ⟨tb, x.fid, x.nt + 1, x.roots⟩ (.ptrTag (some x.nt)) ∧
      Runs spans root T tb F ops := by
  let ⟨tb, h1, hr⟩ := reborrow (st := (s.env c).at_ m x b i unset vals)
    (pt := bytesTy) (v := (s.env c).octets) (vtables := []) (sff := []) hr h0
    rfl (by rw [hspan]; exact slice_points h) (by rw [hspan]; exact hlive)
    (by rw [hspan]; exact hnew)
  refine ⟨tb, ?_, hr⟩
  unfold Borrows
  rw [show (s.env c).tag₁ = _ from htag]
  exact h1

theorem truncated {n : Nat} (h : n < 2 ^ 64) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  refine bitVec_eq_of_toNat_eq ?_
  rw [toNat_truncateBits, usize_bits h]
  exact Nat.mod_eq_of_lt h

/-- `octets.len()` -/
theorem len_slice (h : s.Valid) {d : LocalId} {parent b i : Nat}
    {unset : List Nat} {vals : Locals}
    (hr : Runs spans root T x.tb F
      (callOps .shared true x.fid 0 parent (parent + 1) [] ops))
    (h0 : Nat.blt 0 spans.length = true)
    (hspan : spanAt spans 0 = ⟨s.a.allocId, s.off, s.len⟩)
    (hF : Nests F x.fid 0 (parent + 1))
    (hlive : Live m .shared ⟨s.a.allocId, s.off, s.len⟩)
    (hvalid : refValidInMem m .shared bytesTy (s.env c).octets = .ok ())
    (hnew : T parent = x.nt) :
    ∃ tb, Calls (s.env c) m .shared .sliceLen d (.int .isize false) b i unset
        vals x ⟨tb, x.fid + 1, x.nt + 1, x.roots⟩
        (.ptrTag (some (tagsFrom (root s.a.allocId) T parent))) (usize s.len)
        .none ∧
      Runs spans root T tb F ops := by
  have hcall : execCoreCallOp m .sliceLen
      [(.ref .shared bytesTy, (s.env c).octets)] (.int .isize false) =
        .ok (usize s.len) := by
    change (match refValidInMem m .shared bytesTy (s.env c).octets with
      | .error k => (.error k : Except FaultKind Val)
      | .ok () => .ok (.scalar ⟨.isize, false, truncateBits .isize
          (BitVec.ofNat 128 (UInt64.ofNat s.len).toNat)⟩)) = _
    rw [hvalid, len_toNat h]
    exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, false, b⟩))
      (truncated (show s.len < 2 ^ 64 by have := h.small; omega))
  let ⟨tb, h1, hr⟩ := slice_len (st := (s.env c).at_ m x b i unset vals)
    (d := d) (tmeta := {}) (vtables := []) hr h0 hF
    (by rw [hspan]; exact slice_points h) (by rw [hspan]; exact hlive)
    (by rw [hspan]; exact hnew) hcall
  refine ⟨tb, ?_, hr⟩
  rw [hspan] at h1
  exact h1

/-- `octets.as_mut_ptr()` -/
theorem pointer_to_slice (h : s.Valid) {d : LocalId} {parent b i : Nat}
    {unset : List Nat} {vals : Locals}
    (hr : Runs spans root T x.tb F
      (asPtrOps .mut true x.fid 0 parent (parent + 1) ops))
    (h0 : Nat.blt 0 spans.length = true)
    (hspan : spanAt spans 0 = ⟨s.a.allocId, s.off, s.len⟩)
    (hF : Nests F x.fid 0 (parent + 1))
    (hlive : Live m .mut ⟨s.a.allocId, s.off, s.len⟩)
    (hall : ∀ t, t ∈ spans → Live m .shared t)
    (hvalid : refValidInMem m .mut bytesTy (s.env c).octets = .ok ())
    (hnew : T parent = x.nt) :
    ∃ tb, Calls (s.env c) m .mut (.sliceAsMutPtr byte) d (.rawPtr .mut byte) b i
        unset vals x ⟨tb, x.fid + 1, x.nt + 1, x.roots⟩
        (.ptrTag (some (tagsFrom (root s.a.allocId) T parent)))
        (.ptr (s.env c).start) (.ptrTag (some x.nt)) ∧
      Runs spans root T tb F ops := by
  let ⟨tb, h1, hr⟩ := as_ptr (st := (s.env c).at_ m x b i unset vals)
    (elem := byte) (d := d) (tmeta := {}) (vtables := []) hr h0 hF
    (by rw [hspan]; exact slice_points h) (by rw [hspan]; exact hlive) hall
    (by rw [hspan]; exact hnew) hvalid rfl rfl rfl
  refine ⟨tb, ?_, hr⟩
  rw [hspan] at h1
  exact h1

end

/-! ## After the loop -/

/-- The allocation of the range after the loop. -/
noncomputable abbrev Buf.dead (s : Buf) (n : Nat) : Allocation :=
  { s.loopVar n n with live := false }

section

variable {s : Buf} {c : Rest} {root : AllocId → Nat} {p : Nat}
  {post : TerminalOut → Prop} {w a : Val} {bs : List UInt8}

theorem exit_loop {spans : List Span} {rest : List Op} (h : s.Valid) {n : Nat}
    (hn : n < 2 ^ 64) {x : Trees} {T : Nat → Nat} (hbs : bs.length = s.len)
    (hh : AtHead s c root p n x T)
    (hr : Runs spans root T x.tb frames (exitOps (n + 5) rest))
    (h0 : Nat.blt 0 spans.length = true) (h2 : Nat.blt 2 spans.length = true)
    (hs0 : spanAt spans 0 = ⟨s.a.allocId, s.off, s.len⟩)
    (hs2 : spanAt spans 2 = ⟨s.given.nextAllocId, 0, 16⟩)
    (hne0 : s.a.allocId ≠ s.given.nextAllocId)
    (hne1 : (spanAt spans 1).aid ≠ s.given.nextAllocId)
    (hk : ∀ tb, Runs spans root T tb frames rest → Run c.has post
      ((s.env c).at_ (withAlloc (s.mem bs) (s.dead n))
        ⟨tb, n + 7, x.nt + 4, x.roots⟩ 19 6 [51]
        ((s.env c).tail w a (.ptrTag (some p)) ++ [int 46 (s.len % 64),
          val 50 (.bool (decide (0 < s.len % 64)))]))) :
    Run c.has post (headState s c w a p n n x T bs) := by
  let ⟨tb, fid, nt, roots⟩ := x
  let ⟨hsince, hfid, hnames, harg, harg₂, hptr, hroots⟩ := hh
  dsimp only at hsince hfid hnames hroots hr hk
  subst hfid
  have hsmall := h.small
  let r := s.given.nextAllocId
  let e := s.env c
  let t : TbTagVal := .ptrTag (some p)
  let m := withAlloc (s.mem bs) (s.loopVar n n)
  have hrange : IsRange m r (s.loopVar n n) n n := is_range h hn hn
  let L := e.head w a t (.ptrTag (some (T 8))) r
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ m ⟨tb, n + 5, nt, roots⟩ 8 5
      [15, 24, 25] L)
    (i := 2) (parent := 9) (new := 10) (req := .mut) (prot := none)
    (implicit := false) (pt := rangeTy) (v := rangeRef r) (vtables := [])
    (sff := []) hr h2 rfl (by rw [hs2]; exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    (by rw [hs2]; exact hrange.live_ .mut) (by rw [hs2]; exact hnames 0)
  rw [hs2] at h1
  let y : Trees := ⟨tb1, n + 5, nt + 1, roots⟩
  let ⟨tb2, h2', hr2⟩ := next_none (st := e.at_ m y 8 6 [15, 24]
        (L ++ [val 25 (rangeRef r) (.ptrTag (some nt))]))
    (i := 2) (parent := 10) (new := 11) (tmeta := {}) (d := 24) (vtables := [])
    hrange (Nat.lt_irrefl n) hr1 h2 hs2 (nests (show 1 ≠ n + 5 by omega) 2 11)
    (hnames 1)
  rw [show tagsFrom (root r) T 10 = nt from hnames 0] at h2'
  let y2 : Trees := ⟨tb2, n + 5 + 1, nt + 2, roots⟩
  refine next_block (y := y) (z := y2) (m' := m) (t'' := .ptrTag (some nt))
    (item := .optionVal none) rfl (hrange.valid .mut) h1 h2' (none_block ?_)
  let l2 := e.tail w a t ++ [val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)]
  let m' := withAlloc (s.mem bs) (s.dead n)
  let ⟨tb3, h3, hr3⟩ := Locals.drop (st := e.at_ m y2 12 4 [15] l2) (i := 2)
    (aid := r) (a := s.loopVar n n) (m := m') hr2 h2 hs2 hroots hrange.find rfl
    rfl rfl (range_ended h) (Nat.ne_of_gt h.canon.nextAllocPos)
    fun f hf q hq => by
      cases hf with
      | tail _ hf => cases hf
      | head =>
        cases hq with
        | head => rw [hs0]; exact hne0
        | tail _ hq => cases hq with
          | head => exact hne1
          | tail _ hq => cases hq
  let y3 : Trees := ⟨tb3, n + 5 + 1, nt + 2, roots⟩
  refine drop_block (m' := m') (y := y3) h3 ?_
  have hlive : Live m' .shared ⟨s.a.allocId, s.off, s.len⟩ :=
    live_slice h _ .shared
  have hvalid : refValidInMem m' .shared bytesTy (s.env c).octets = .ok () :=
    valid_slice h _ hbs .shared
  let ⟨tb4, h4, hr4⟩ := borrow_slice (x := y3) (req := .shared) (new := 12)
    (b := 12) (i := 10) (unset := [46, 47, 48]) (vals := e.tail w a t) h hr3 h0
    hs0 hlive harg (hnames 2)
  let y4 : Trees := ⟨tb4, n + 6, nt + 3, roots⟩
  let ⟨tb5, h5, hr5⟩ := len_slice (x := y4) (d := 47) (b := 12) (i := 11)
    (unset := [46, 47])
    (vals := e.tail w a t ++ [val 48 e.octets (.ptrTag (some (nt + 2)))]) h
    (parent := 12) hr4 h0 hs0 (nests (show 1 ≠ n + 6 by omega) 0 13) hlive
    hvalid (hnames 3)
  rw [show tagsFrom (root s.a.allocId) T 12 = nt + 2 from hnames 2] at h5
  let y5 : Trees := ⟨tb5, n + 7, nt + 4, roots⟩
  exact rest_block (y := y4) (z := y5) (t' := .ptrTag (some (nt + 2)))
    (show s.len < 2 ^ 64 by omega) hvalid h4 h5 (hk tb5 hr5)

/-- The end of the frame that protects the arguments. Until then, each was used
only for its place. -/
theorem exit_frames {spans : List Span} {m : MemoryState} {tb : MiriTbState}
    {T : Nat → Nat} (hr : Runs spans root T tb frames endOps)
    (h0 : Nat.blt 0 spans.length = true) (h1 : Nat.blt 1 spans.length = true)
    (hl0 : Live m .shared (spanAt spans 0))
    (hl1 : Live m .shared (spanAt spans 1)) :
    ∃ tb', miriExitCallFrame m tb 1 = .ok tb' ∧
      Only tb' (spanAt spans 0).aid (spanAt spans 0).off (spanAt spans 0).size
        (T 0) ∧
      Only tb' (spanAt spans 1).aid (spanAt spans 1).off (spanAt spans 1).size
        (T 1) := by
  let ⟨tb', h, hr⟩ := exit_protected (m := m) (f := ⟨1, [(0, 1), (1, 2)]⟩) hr
    rfl
    (by
      dsimp only [List.all]
      rw [h0, h1]
      rfl) fun q hq => by
    cases hq with
    | head => exact hl0
    | tail _ hq => cases hq with
      | head => exact hl1
      | tail _ hq => cases hq
  let st : StateTb :=
    { frames := [], nextFrameId := 0, nextTag := 0, tbState := tb'
      memTags := [], allocRootTags := [], callerMem := ⟨[]⟩, mem := m }
  exact ⟨tb', h, fun _ hs => (hr.onlyOwn h0 hs).1,
    fun _ hs => ((hr.onlyOwn h0 (s := st) rfl).2.onlyOwn h1 hs).1⟩

/-- The end of the loop, up to the return. -/
theorem finish (h : s.Valid) (hd : Disjoint s c.aid₂ c.off₂.toNat)
    (hscalar : ∀ bs x, bs.length = s.len → Live (withAlloc (s.mem bs) x)
      .shared ⟨c.aid₂, c.off₂.toNat, 1⟩) (ha : checkValV2 a vec = true)
    {x : Trees} {T : Nat → Nat} (hbs : bs.length = s.len)
    (hh : AtHead s c root p (s.len / 64) x T)
    (hpost : ∀ bs, bs.length = s.len → (s.env c).Ends post
      (extractReturnMemoryV2 c.cm (withAlloc (s.mem bs) (s.dead (s.len / 64)))
        ((s.env c).locals (·.1) [] [val 0 .unit]))) :
    Run c.has post (headState s c w a p (s.len / 64) (s.len / 64) x T bs) := by
  have hsmall := h.small
  have hsince := hh.since
  have hdone : s.len / 64 * 64 = s.len - s.len % 64 := by omega
  rw [hdone] at hsince
  have hused : ∀ {m x tb}, Only tb s.a.allocId s.off s.len (T 0) →
      Only tb c.aid₂ c.off₂.toNat 1 (T 1) →
        tbPointersKept (prog c.has).vtables ((s.env c).returning m x tb) =
          true := fun h1 h2 =>
    pointers_kept (e := s.env c) rfl hh.arg hh.arg₂ (by
      show Only _ _ (UInt64.ofNat s.off).toNat
        ((UInt64.ofNat s.len).toNat * 1) _
      rw [off_toNat h, len_toNat h, Nat.mul_one]
      exact h1) h2
  cases Nat.eq_zero_or_pos (s.len % 64) with
  | inl hr =>
    have hr0 := hsince.runs (σ := shift (s.len / 64))
      (shift_injective (s.len / 64)) (fun s hs => ⟨s, hs, rfl, Nat.le_refl _⟩)
      fun s' _ x => no_rest_follows hd (by omega) s'.aid x
    refine exit_loop h (by omega) hbs hh hr0 rfl rfl rfl rfl hd.slice hd.scalar
      fun tb hrun => ?_
    let ⟨tb', hexit, h1, h2⟩ := exit_frames hrun rfl rfl
      (live_slice h (bs := bs) (s.dead (s.len / 64)) .shared) (hscalar bs _ hbs)
    rw [show decide (0 < s.len % 64) = false from decide_eq_false (by omega)]
    exact no_rest (return_block (e := s.env c)
      (m := withAlloc (s.mem bs) (s.dead (s.len / 64))) (x := ⟨tb, _, _, _⟩)
      hexit (hused h1 h2) (hpost bs hbs))
  | inr hr =>
    have hr64 : s.len % 64 < 64 := by omega
    have hin : s.len - s.len % 64 + s.len % 64 ≤ s.len := by omega
    have hp : s.len - s.len % 64 < 2 ^ 64 := by omega
    have hr0 := hsince.runs (σ := shift (s.len / 64))
      (shift_injective (s.len / 64)) (last_within hin)
      fun s' _ x => last_follows hd hin s'.aid x
    refine exit_loop h (by omega) hbs hh hr0 rfl rfl rfl rfl hd.slice hd.scalar
      fun tb hrun => ?_
    rw [show decide (0 < s.len % 64) = true from decide_eq_true hr]
    let n := s.len / 64
    let r := s.len % 64
    let q := s.len - s.len % 64
    let e := s.env c
    let t : TbTagVal := .ptrTag (some p)
    let m := withAlloc (s.mem bs) (s.dead n)
    let nt := x.nt
    have hlive : Live m .shared ⟨s.a.allocId, s.off, s.len⟩ :=
      live_slice h _ .shared
    have hvalid : refValidInMem m .shared bytesTy (s.env c).octets = .ok () :=
      valid_slice h _ hbs .shared
    let l := e.tail w a t ++ [int 46 r]
    let y : Trees := ⟨tb, n + 7, nt + 4, x.roots⟩
    let ⟨tb1, h1, hr1⟩ := borrow_slice (x := y) (req := .shared) (new := 14)
      (b := 20) (i := 4) (unset := [50, 52, 53, 54]) (vals := l) h hrun rfl rfl
      hlive hh.arg (hh.next 4)
    let y1 : Trees := ⟨tb1, n + 7, nt + 5, x.roots⟩
    let ⟨tb2, h2, hr2⟩ := len_slice (x := y1) (d := 53) (b := 20) (i := 5)
      (unset := [50, 52, 53])
      (vals := l ++ [val 54 e.octets (.ptrTag (some (nt + 4)))]) h
      (parent := 14) hr1 rfl rfl (nests (show 1 ≠ n + 7 by omega) 0 15) hlive
      hvalid (hh.next 5)
    rw [show tagsFrom (root s.a.allocId) T 14 = nt + 4 from hh.next 4] at h2
    let y2 : Trees := ⟨tb2, n + 8, nt + 6, x.roots⟩
    refine offset_block (y := y1) (z := y2) (t' := .ptrTag (some (nt + 4)))
      (show s.len < 2 ^ 64 by omega) (Nat.mod_le _ _) hvalid h1 h2 ?_
    refine mask_block hr64 ?_
    have hadd : ptrAddInMem m 1 (s.ptr 0) q = .ok (s.ptr q) :=
      ptr_slice h _ hbs (Nat.sub_le _ _)
    refine last_load_pointer hr64 hp rfl hadd ?_
    let ⟨v, tb3, hv, h3, hr3⟩ := masked_load_call (st := e.at_ m y2 22 4
        [50, 59] (e.rest w a t r q ++ [val 60 (u64 (lowMask r)),
          val 61 (.ptr (s.ptr q)) t])) (x := s.dead n) (i := 4) (tag := 6)
      (p := q) (d := 59) (recv := { isFreeze := true }) h hbs hr64 hin rfl rfl
      hr2 rfl rfl
    rw [show tagsFrom (root s.a.allocId) T 6 = p from hh.ptr] at h3
    let y3 : Trees := ⟨tb3, n + 8, nt + 6, x.roots⟩
    refine last_mul_block (y := y3) hv ha h3 fun v' hv' => ?_
    refine last_store_pointer hv' hr64 hp rfl hadd ?_
    let ⟨bs', tb4, hbs', h4, hr4⟩ := masked_store_call (st := e.at_ m y3 25 8
        [50] (e.last w a t r q v v' ++ [val 69 (.ptr (s.ptr q)) t,
          val 73 (u64 (lowMask r)), val 74 v'])) (x := s.dead n) (i := 4)
      (tag := 6) (p := q) (d := 68) (recv := { isFreeze := true }) h hbs hr64
      hin hv' rfl rfl hr3 rfl rfl
    rw [show tagsFrom (root s.a.allocId) T 6 = p from hh.ptr] at h4
    let y4 : Trees := ⟨tb4, n + 8, nt + 6, x.roots⟩
    let m' := withAlloc (s.mem bs') (s.dead n)
    let ⟨tb', hexit, use1, use2⟩ := exit_frames hr4 rfl rfl
      (live_slice h (bs := bs') (s.dead n) .shared) (hscalar bs' _ hbs')
    exact last_store_block (m' := m') (y := y4) h4
      (return_block hexit (hused use1 use2) (hpost bs' hbs'))

end

end Kernel
