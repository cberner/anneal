-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import Slices

/-!
`pair_mut` has no undefined behavior under Tree Borrows for any valid entry. It
returns the two slices if they fit and are different, and aborts if not.

The proof follows the body block by block. `script` and `sliceOps` list what the
body does to the borrow trees, and the kernel evaluates them for every byte.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.Framework Anneal.Generic Anneal.InitLemmas Anneal.MirWp
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Ends
open Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Fields Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors Slices

-- See `Slices`.
attribute [local instance] watchedRuns

noncomputable abbrev prog : Program := Captured.program

noncomputable abbrev slab : MirTy := Captured.ty_0

/-- The locals of `pair_mut`, as in `Slices.Env.later`. Those listed here have
no value, or the unit value, throughout the body. -/
noncomputable abbrev _root_.Slices.Env.locals (e : Env) (unset : List Nat)
    (vals : Locals) : List Slot :=
  (List.range 68).map
    (e.later ([13, 15, 29, 31, 39, 41, 54, 64, 66, 67] ++ unset)
      (vals ++ [14, 16, 17, 18, 19, 20, 21].map unit))

/-- `pair_mut` at statement `i` of block `b`, as in `Slices.Env.state`. -/
noncomputable abbrev _root_.Slices.Env.at_ (e : Env) (tb : MiriTbState)
    (fid nt b i : Nat) (unset : List Nat) (vals : Locals) : StateTb :=
  e.state (e.started slab false) (e.locals unset vals) tb fid nt b i

/-! ## The script -/

/-- `self`, `self.size` and `self.data`, the pointer and the length of the
vector, its length alone, and two more ranges. -/
noncomputable abbrev _root_.Slices.Env.spans (e : Env) (p q : Span) :
    List Span :=
  [⟨e.aid, e.off.toNat, 32⟩, ⟨e.aid, e.off.toNat + 24, 8⟩,
    ⟨e.aid, e.off.toNat, 24⟩, ⟨e.aid, e.off.toNat + 8, 16⟩,
    ⟨e.aid, e.off.toNat + 16, 8⟩, p, q]

/-- These ranges, and `i` and `j`. -/
noncomputable abbrev _root_.Slices.Env.all (e : Env) (p q : Span) : List Span :=
  (e.spans p q ++ [e.spanI]) ++ [e.spanJ]

/-- What the body does to the borrow trees after `assert_ne!(i, j)`, until it
has the pointer to the buffer, and then `rest`. Tag 1 is that of `self`. Where
the body can abort, the script checks what `self` was used for. -/
abbrev opsMutPtr (rest : List Op) : List Op :=
  .reborrow 2 1 6 (kindOf .mut) none false :: methodOps .mut true 4 2 3 6 7 rest

abbrev opsSecondLen (rest : List Op) : List Op :=
  .access 8 0 .read :: .onlyOwn 0 1 ::
    .reborrow 2 1 4 (kindOf .shared) none false ::
      methodOps .shared true 3 2 4 4 5 (.onlyOwn 0 1 :: opsMutPtr rest)

abbrev opsFirstLen (rest : List Op) : List Op :=
  .access 7 0 .read :: .onlyOwn 0 1 ::
    .reborrow 2 1 2 (kindOf .shared) none false ::
      methodOps .shared true 2 2 4 2 3 (.onlyOwn 0 1 :: opsSecondLen rest)

abbrev script (rest : List Op) : List Op :=
  .forget 1 6 :: .access 1 1 .read :: opsFirstLen rest

/-- The script of the panic, whose message has `i` and `j`. -/
abbrev panicOps : List Op :=
  [.access 7 6 .read, .access 8 7 .read, .onlyOwn 0 1]

/-! ## The body -/

/-- What the memory `m` has at `self`, whose fields have the values `vs`. -/
structure Valid (e : Env) (m : MemoryState) (a : Allocation) (vs : List Val) :
    Prop extends HasVec e m a where
  slab : Stored m e.aid a e.off.toNat ⟨32, 3⟩ slab (.tuple vs)
  fields : vs = [.vec e.buf e.cap e.len, usize e.n]
  size : Stored m e.aid a (e.off.toNat + 24) ⟨8, 3⟩ (.int .isize false)
    (usize e.n)
  plain : tbValBytesProvOk ((a.bytes.drop (e.off.toNat + 24)).take 8)
    (usize e.n) (.int .isize false) = true
  offset : e.off.toNat + 24 < 2 ^ 64

theorem Valid.later {e : Env} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given a vs) : Valid e e.mem a vs :=
  { hv.toHasVec.later, hv with
    slab := hv.slab.keep (later_frame hv.memory) rfl
    size := hv.size.keep (later_frame hv.memory) rfl }

section Body

variable {e : Env} {a : Allocation} {vs : List Val} {p q : Span}
  {rest : List Op} {tb : MiriTbState} {n : Nat} {post : TerminalOut → Prop}

/-- Nothing that the function has done is undefined behavior for a safe caller.
The next operation of the script checks this. -/
theorem Valid.kept {m : MemoryState} (hv : Valid e m a vs) {tags : Nat → Nat}
    {F : List MiriFrameProtectors}
    (h : Runs (e.all p q) e.root tags tb F (.onlyOwn 0 1 :: rest))
    (htag : tags 0 = e.next := by rfl) :
    Kept e (e.started Proof.slab false) tb ∧
      Runs (e.all p q) e.root tags tb F rest :=
  hv.toHasVec.kept (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl h rfl rfl htag

/-- `let n = self.size` -/
theorem load_size (hv : Valid e e.mem a vs)
    (h : Runs (e.all p q) e.root e.names tb frames
      (.access 1 1 .read :: opsFirstLen rest))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames (opsFirstLen rest) →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 2 (e.names 1) 2 10 [0] [int 22 e.n])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 1 + 9)
      (e.at_ tb 2 (e.names 1) 2 0 [0, 10, 11, 12] [unit 4,
        (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
        (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]) := by
  let s := e.at_ tb 2 (e.names 1) 2 9 [0, 22] []
  let ⟨tb1, h1, hr⟩ := h.access rfl
  have hload : evalOperandToSlotTb Captured.body_0.locals
      ((e.locals [0, 22] []).map (·.1)) ((e.locals [0, 22] []).map (·.2)) s
      (.copy ⟨1, [.deref, .field 1 (.int .isize false)]⟩) =
      .ok (.int .isize false, some (usize e.n), .none, _, _,
        { s with tbState := tb1 }) :=
    load_field (tag := some e.next) rfl rfl rfl rfl rfl hv.slab.toHeld
      hv.size.toHeld hv.offset hv.plain (by
        show (match miriPerformRangedAccess tb e.aid e.next (e.off.toNat + 24)
            8 .read .visitChildrenOfAccessed with
          | .ok tb' =>
            (.ok { s with tbState := tb' } : Except FaultKind StateTb)
          | .err _ _ => .error .undefined) = _
        rw [show miriPerformRangedAccess tb e.aid e.next (e.off.toNat + 24) 8
          .read .visitChildrenOfAccessed = .ok tb1 from h1]) rfl
  refine steps_and (k := 9) (s1 := s)
    (s2 := e.at_ tb1 2 (e.names 1) 2 10 [0] [int 22 e.n]) rfl ?_ (hk tb1 hr)
  exact Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use hload rfl) rfl
    (usize_valid hv.n) rfl rfl rfl) rfl

theorem Valid.live (hv : Valid e e.mem a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s) :
    ∀ s, s ∈ e.all p q → Live e.mem .shared s := fun s hs => by
  have hself : ∀ off size, Live e.mem .shared ⟨e.aid, off, size⟩ := fun _ _ =>
    ⟨a, hv.slab.find, hv.slab.live, fun h => nomatch h⟩
  match s, hs with
  | _, .head _ => exact hself _ _
  | _, .tail _ (.head _) => exact hself _ _
  | _, .tail _ (.tail _ (.head _)) => exact hself _ _
  | _, .tail _ (.tail _ (.tail _ (.head _))) => exact hself _ _
  | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) => exact hself _ _
  | s, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs)))) =>
    match s, hs with
    | _, .head _ => exact hmore _ (.head _)
    | _, .tail _ (.head _) => exact hmore _ (.tail _ (.head _))
    | _, .tail _ (.tail _ (.head _)) =>
      exact ⟨_, hv.number_i.stored.find, rfl, fun h => nomatch h⟩
    | _, .tail _ (.tail _ (.tail _ (.head _))) =>
      exact ⟨_, hv.number_j.stored.find, rfl, fun h => nomatch h⟩

/-- `i * n + n <= self.data.len()` -/
theorem bound_i (hv : Valid e e.mem a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s)
    (h : Runs (e.all p q) e.root e.names tb frames (opsFirstLen rest))
    (habort : ¬ e.i * e.n + e.n ≤ e.len.toNat → post (.aborted e.cm))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames
        (.onlyOwn 0 1 :: opsSecondLen rest) →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 3 (e.names 3) 5 2 [0, 25, 32] [int 22 e.n, unit 23,
          bool 24 (decide (e.i * e.n + e.n ≤ e.len.toNat))])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 26)
      (e.at_ tb 2 (e.names 1) 2 10 [0] [int 22 e.n]) := by
  have hlen : e.len.toNat < 2 ^ 64 := e.len.toBitVec.isLt
  let l := [int 22 e.n, unit 23]
  let ⟨tb0, hread, h⟩ := reads h rfl rfl
  let ⟨hkept, h⟩ := hv.kept h
  refine set_number (k := 5) (s1 := e.at_ tb 2 (e.names 1) 2 15
    [0, 24, 25, 26, 27] l) (s2 := e.at_ tb0 2 (e.names 1) 2 16
    [0, 24, 25, 26] (l ++ [int 27 e.i])) hv.number_i hread rfl ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 2 (e.names 1) 2 18 [0, 24, 25, 26]
    (l ++ [int 27 e.i, int 28 e.n])) hv.n rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl
      rfl rfl rfl rfl ?_
  refine set_checked (s2 := fun y over => e.at_ tb0 2 (e.names 1) 2 19
      [0, 24, 25, 26] (l ++ [int 27 e.i, int 28 e.n, checked 29 y over]))
    hv.toHasVec
    (usize_mul hv.i hv.n) (fun hy h => Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl h) rfl (checked_valid hy) rfl rfl
        rfl) rfl) (fun _ => ⟨_, rfl⟩) (fun _ => hkept _ rfl rfl fun _ _ h => h)
    (fun hge => habort (by omega)) fun hlt => ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 2 (e.names 1) 3 1 [0, 24, 25]
    (l ++ [int 26 (e.i * e.n), int 27 e.i, int 28 e.n])) hlt rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 3) (s2 := e.at_ tb0 2 (e.names 1) 3 5 [0, 24, 25]
    (l ++ [int 26 (e.i * e.n), int 30 e.n])) hv.n rfl ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl ?_
  refine set_checked (s2 := fun y over => e.at_ tb0 2 (e.names 1) 3 6
      [0, 24, 25] (l ++ [int 26 (e.i * e.n), int 30 e.n, checked 31 y over]))
    hv.toHasVec
    (usize_add hlt hv.n) (fun hy h => Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl h) rfl (checked_valid hy) rfl rfl
        rfl) rfl) (fun _ => ⟨_, rfl⟩) (fun _ => hkept _ rfl rfl fun _ _ h => h)
    (fun hge => habort (by omega)) fun hlt' => ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 2 (e.names 1) 4 1 [0, 24]
    (l ++ [int 25 (e.i * e.n + e.n), int 26 (e.i * e.n), int 30 e.n])) hlt' rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  let l := [int 22 e.n, unit 23, int 25 (e.i * e.n + e.n)]
  let s := e.at_ tb0 2 (e.names 1) 4 5 [0, 24, 32, 33] l
  let ⟨tb1, h1, hr1⟩ := reborrow (st := s) (req := .shared) (pt := .vec byte)
    (v := e.self) (vtables := []) (sff := []) h rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a, hv.slab.find, hv.slab.live, fun h => nomatch h⟩ rfl
  let s := e.at_ tb1 2 (e.names 2) 4 6 [0, 24, 32]
    (l ++ [(33, e.self, e.tag 1)])
  refine steps_and (k := 4) (s2 := s) rfl (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl
    rfl (ref_field rfl rfl rfl rfl rfl rfl rfl hv.slab UInt64.ofNat_toNat
      (hv.vec.valid .shared) h1) rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := len (tmeta := {}) (d := 32) (vtables := []) (st := s)
    (i := 2) (j := 4) (parent := 2) (new := 3) rfl hr1 rfl ⟨rfl, rfl, rfl, rfl⟩
    rfl rfl rfl hv.vec (hv.live hmore) rfl
  refine step (s' := e.at_ tb2 3 (e.names 3) 5 0 [0, 24, 33]
    (l ++ [int 32 e.len.toNat])) (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl h2 (usize_valid hlen) rfl rfl) rfl) ?_
  exact steps_and (k := 1) (s1 := e.at_ tb2 3 (e.names 3) 5 1 [0, 24]
      (l ++ [int 32 e.len.toNat])) (s2 := e.at_ tb2 3 (e.names 3) 5 2
        [0, 25, 32] [int 22 e.n, unit 23,
          bool 24 (decide (e.i * e.n + e.n ≤ e.len.toNat))]) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl
      rfl (usize_le hlt' hlen)) rfl rfl rfl rfl rfl) rfl) (hk tb2 hr2)

/-- `j * n + n <= self.data.len()` -/
theorem bound_j (hv : Valid e e.mem a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s)
    (h : Runs (e.all p q) e.root e.names tb frames (opsSecondLen rest))
    (habort : ¬ e.j * e.n + e.n ≤ e.len.toNat → post (.aborted e.cm))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames
        (.onlyOwn 0 1 :: opsMutPtr rest) →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 4 (e.names 5) 9 2 [0, 24, 35, 42] [int 22 e.n, unit 23,
          bool 34 (decide (e.j * e.n + e.n ≤ e.len.toNat))])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 28)
      (e.at_ tb 3 (e.names 3) 5 2 [0, 25, 32]
        [int 22 e.n, unit 23, bool 24 true]) := by
  have hlen : e.len.toNat < 2 ^ 64 := e.len.toBitVec.isLt
  let l := [int 22 e.n, unit 23]
  let ⟨tb0, hread, h⟩ := reads h rfl rfl
  let ⟨hkept, h⟩ := hv.kept h
  refine set_number (k := 7) (s1 := e.at_ tb 3 (e.names 3) 6 6
    [0, 24, 34, 35, 36, 37] l) (s2 := e.at_ tb0 3 (e.names 3) 6 7
    [0, 24, 34, 35, 36] (l ++ [int 37 e.j])) hv.number_j hread rfl
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 3 (e.names 3) 6 9
    [0, 24, 34, 35, 36] (l ++ [int 37 e.j, int 38 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_checked (s2 := fun y over => e.at_ tb0 3 (e.names 3) 6 10
      [0, 24, 34, 35, 36] (l ++ [int 37 e.j, int 38 e.n, checked 39 y over]))
    hv.toHasVec
    (usize_mul hv.j hv.n) (fun hy h => Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl h) rfl (checked_valid hy) rfl rfl
        rfl) rfl) (fun _ => ⟨_, rfl⟩) (fun _ => hkept _ rfl rfl fun _ _ h => h)
    (fun hge => habort (by omega)) fun hlt => ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 3 (e.names 3) 7 1 [0, 24, 34, 35]
    (l ++ [int 36 (e.j * e.n), int 37 e.j, int 38 e.n])) hlt rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 3) (s2 := e.at_ tb0 3 (e.names 3) 7 5 [0, 24, 34, 35]
    (l ++ [int 36 (e.j * e.n), int 40 e.n])) hv.n rfl ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl ?_
  refine set_checked (s2 := fun y over => e.at_ tb0 3 (e.names 3) 7 6
      [0, 24, 34, 35] (l ++ [int 36 (e.j * e.n), int 40 e.n,
        checked 41 y over])) hv.toHasVec
    (usize_add hlt hv.n) (fun hy h => Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl h) rfl (checked_valid hy) rfl rfl
        rfl) rfl) (fun _ => ⟨_, rfl⟩) (fun _ => hkept _ rfl rfl fun _ _ h => h)
    (fun hge => habort (by omega)) fun hlt' => ?_
  refine set_int (k := 1) (s2 := e.at_ tb0 3 (e.names 3) 8 1 [0, 24, 34]
    (l ++ [int 35 (e.j * e.n + e.n), int 36 (e.j * e.n), int 40 e.n])) hlt' rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  let l := [int 22 e.n, unit 23, int 35 (e.j * e.n + e.n)]
  let s := e.at_ tb0 3 (e.names 3) 8 5 [0, 24, 34, 42, 43] l
  let ⟨tb1, h1, hr1⟩ := reborrow (st := s) (req := .shared) (pt := .vec byte)
    (v := e.self) (vtables := []) (sff := []) h rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a, hv.slab.find, hv.slab.live, fun h => nomatch h⟩ rfl
  let s := e.at_ tb1 3 (e.names 4) 8 6 [0, 24, 34, 42]
    (l ++ [(43, e.self, e.tag 3)])
  refine steps_and (k := 4) (s2 := s) rfl (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl
    rfl (ref_field rfl rfl rfl rfl rfl rfl rfl hv.slab UInt64.ofNat_toNat
      (hv.vec.valid .shared) h1) rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := len (tmeta := {}) (d := 42) (vtables := []) (st := s)
    (i := 2) (j := 4) (parent := 4) (new := 5) rfl hr1 rfl ⟨rfl, rfl, rfl, rfl⟩
    rfl rfl rfl hv.vec (hv.live hmore) rfl
  refine step (s' := e.at_ tb2 4 (e.names 5) 9 0 [0, 24, 34, 43]
    (l ++ [int 42 e.len.toNat])) (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl h2 (usize_valid hlen) rfl rfl) rfl) ?_
  exact steps_and (k := 1) (s1 := e.at_ tb2 4 (e.names 5) 9 1 [0, 24, 34]
      (l ++ [int 42 e.len.toNat])) (s2 := e.at_ tb2 4 (e.names 5) 9 2
        [0, 24, 35, 42] [int 22 e.n, unit 23,
          bool 34 (decide (e.j * e.n + e.n ≤ e.len.toNat))]) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl
      rfl (usize_le hlt' hlen)) rfl rfl rfl rfl rfl) rfl) (hk tb2 hr2)

/-- `i == j`. The message of the panic has both, so it reads them again. -/
theorem equal (hv : Valid e e.mem a vs)
    (h : Runs (e.all p q) e.root
      (Prune.skip 2 1 (Prune.skip 1 1 fun i => e.next + i)) tb frames panicOps)
    (habort : post (.aborted e.cm)) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 1 + 1 + 1 + 2)
      (e.at_ tb 2 (e.names 1) 1 0 [0, 10, 11, 12] [unit 4,
        (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
        (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]) := by
  let l := [unit 4, (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
    (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]
  let s1 := e.at_ tb 2 (e.names 1) 1 2 [0, 10] l
  refine steps (s' := s1) 2 rfl ?_
  let ⟨tb1, h1, r1⟩ := Locals.load_ref (src := 8) (ty := usizeTy)
    (tys := Captured.body_0.locals) (ls := (e.locals [0, 10] l).map (·.1))
    (ts := (e.locals [0, 10] l).map (·.2)) (st := s1) (lay := ⟨8, 3⟩)
    (aid := e.idI) (off := 0) (tag' := .none) h rfl rfl rfl rfl rfl rfl rfl
    hv.number_i.stored rfl rfl
  let s2 := e.at_ tb1 2 (e.names 1) 1 3 [0, 10] (l ++ [int 66 e.i])
  refine step (s' := s2) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h1 rfl)
    rfl (usize_valid hv.i) rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, r2⟩ := Locals.load_ref (src := 9) (ty := usizeTy)
    (tys := Captured.body_0.locals)
    (ls := (e.locals [0, 10] (l ++ [int 66 e.i])).map (·.1))
    (ts := (e.locals [0, 10] (l ++ [int 66 e.i])).map (·.2)) (st := s2)
    (lay := ⟨8, 3⟩) (aid := e.idJ) (off := 0) (tag' := .none) r1 rfl rfl rfl rfl
    rfl rfl rfl hv.number_j.stored rfl rfl
  refine step (s' := e.at_ tb2 2 (e.names 1) 1 4 [0, 10]
    (l ++ [int 66 e.i, int 67 e.j])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (use h2 rfl) rfl (usize_valid hv.j) rfl rfl rfl) rfl) ?_
  let ⟨hroot, hid⟩ := next_id e
  exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ r2 rfl hroot hid rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (hv.kept r2).1) habort

/-- The first range is too long. -/
theorem too_long_i (hv : Valid e e.mem a vs)
    (h : Runs (e.all p q) e.root e.names tb frames (.onlyOwn 0 1 :: rest))
    (habort : post (.aborted e.cm)) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 1 + 5)
      (e.at_ tb 3 (e.names 3) 5 2 [0, 25, 32]
        [int 22 e.n, unit 23, bool 24 false]) := by
  let ⟨hroot, hid⟩ := next_id e
  refine steps (s' := e.at_ tb 3 (e.names 3) 13 1 [0, 24, 44]
    [int 22 e.n, unit 23]) 5 rfl ?_
  exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ h rfl hroot hid rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (hv.kept h).1) habort

/-- The second range is too long. -/
theorem too_long_j (hv : Valid e e.mem a vs)
    (h : Runs (e.all p q) e.root e.names tb frames (.onlyOwn 0 1 :: rest))
    (habort : post (.aborted e.cm)) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 1 + 5)
      (e.at_ tb 4 (e.names 5) 9 2 [0, 24, 35, 42]
        [int 22 e.n, unit 23, bool 34 false]) := by
  let ⟨hroot, hid⟩ := next_id e
  refine steps (s' := e.at_ tb 4 (e.names 5) 13 1 [0, 24, 34, 44]
    [int 22 e.n, unit 23]) 5 rfl ?_
  exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ h rfl hroot hid rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (hv.kept h).1) habort

/-- `let p = self.data.as_mut_ptr()` -/
theorem mut_ptr (hv : Valid e e.mem a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s)
    (h : Runs (e.all p q) e.root e.names tb frames (opsMutPtr rest))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames rest →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 5 (e.names 7) 14 0 [0, 46]
          [int 22 e.n, (45, .ptr e.buf, e.bufTag)])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 11)
      (e.at_ tb 4 (e.names 5) 9 2 [0, 24, 35, 42]
        [int 22 e.n, unit 23, bool 34 true]) := by
  let ⟨tb1, h1, hr1⟩ := reborrow
    (st := e.at_ tb 4 (e.names 5) 10 8 [0, 45, 46] [int 22 e.n])
    (req := .mut) (pt := .vec byte) (v := e.self) (vtables := [])
    (sff := []) h rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a, hv.slab.find, hv.slab.live, fun _ _ => hv.slab.writable⟩ rfl
  refine steps_and (k := 9)
    (s2 := e.at_ tb1 4 (e.names 6) 10 9 [0, 45]
      [int 22 e.n, (46, e.self, e.tag 5)]) rfl (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_field rfl rfl rfl rfl rfl rfl rfl
      hv.slab (UInt64.ofNat_toNat) (hv.vec.valid .mut) h1)
      rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := as_mut_ptr (tmeta := {}) (d := 45) (vtables := [])
    (st := e.at_ tb1 4 (e.names 6) 10 9 [0, 45]
      [int 22 e.n, (46, e.self, e.tag 5)])
    (i := 2) (j := 3) (parent := 6) (new := 7) hr1 rfl ⟨rfl, rfl, rfl, rfl⟩
    rfl rfl rfl hv.vec (hv.live hmore) rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl h2 rfl rfl rfl) rfl) (hk tb2 hr2)

/-- The first slice, which has the tag `t`. -/
theorem first (hv : Valid e e.mem a vs) (hpart : Part e e.mem .mut (e.i * e.n))
    (hlt : e.i * e.n < 2 ^ 64) {tb : MiriTbState}
    {x y z : MiriTbState × Nat} {t t' : TbTagVal}
    (h0 : Reads e e.idI tb x.1)
    (h1 : Reborrows e .mut (e.slice (e.i * e.n)) e.bufTag t x y)
    (h2 : Reborrows e .mut (e.slice (e.i * e.n)) t t' y z)
    (hk : execOutcomeStateTb prog {} post (fun _ => False) n
      (e.at_ z.1 5 z.2 17 1 [0, 49, 55] [int 22 e.n, (45, .ptr e.buf, e.bufTag),
        (47, e.slice (e.i * e.n), t'), (48, e.slice (e.i * e.n), t)])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 23)
      (e.at_ tb 5 x.2 14 0 [0, 46]
        [int 22 e.n, (45, .ptr e.buf, e.bufTag)]) := by
  have hmul := usize_mul hv.i hv.n
  rw [decide_eq_false (Nat.not_le_of_lt hlt),
    show Nat.mod _ _ = _ from Nat.mod_eq_of_lt hlt] at hmul
  let l := [int 22 e.n, (45, .ptr e.buf, e.bufTag)]
  refine set_number (k := 8) (s1 := e.at_ tb 5 x.2 14 8 [0, 47, 48, 49, 51, 52]
    (l ++ [(50, .ptr e.buf, e.bufTag)])) (s2 := e.at_ x.1 5 x.2 14 9
    [0, 47, 48, 49, 51] (l ++ [(50, .ptr e.buf, e.bufTag), int 52 e.i]))
      hv.number_i h0 rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
      rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ x.1 5 x.2 14 11 [0, 47, 48, 49, 51]
    (l ++ [(50, .ptr e.buf, e.bufTag), int 52 e.i, int 53 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ x.1 5 x.2 14 12 [0, 47, 48, 49, 51]
    (l ++ [(50, .ptr e.buf, e.bufTag), int 52 e.i, int 53 e.n,
      checked 54 (e.i * e.n) false])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
        (binary (fun h => nomatch h) rfl rfl hmul) rfl
        (checked_valid hlt) rfl rfl rfl) rfl) ?_
  refine set_int (k := 1) (s2 := e.at_ x.1 5 x.2 15 1 [0, 47, 48, 49]
    (l ++ [(50, .ptr e.buf, e.bufTag), int 51 (e.i * e.n), int 52 e.i,
      int 53 e.n])) hlt rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine steps_and (k := 2) (s1 := e.at_ x.1 5 x.2 15 3 [0, 47, 48, 49]
      (l ++ [(50, .ptr e.buf, e.bufTag), int 51 (e.i * e.n)]))
    (s2 := e.at_ x.1 5 x.2 16 0 [0, 47, 48, 50, 51]
      (l ++ [(49, .ptr (e.ptr (e.i * e.n)), e.bufTag)])) rfl (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ptr_add hlt hpart.ptr) rfl rfl rfl) rfl) ?_
  refine set_int (k := 3) (s2 := e.at_ x.1 5 x.2 16 4 [0, 47, 48]
    (l ++ [(49, .ptr (e.ptr (e.i * e.n)), e.bufTag), int 55 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ y.1 5 y.2 17 0 [0, 47, 49, 55]
    (l ++ [(48, e.slice (e.i * e.n), t)])) (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (from_raw_parts (req := .mut) hv.n rfl rfl rfl hpart.valid
        (h1 _ rfl rfl rfl)) rfl rfl rfl) rfl) ?_
  exact step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl
    rfl hpart.valid (h2 _ rfl rfl rfl)) rfl rfl rfl rfl rfl) rfl) hk

/-- The pointer to the second slice. -/
theorem second_ptr (hv : Valid e e.mem a vs)
    (hpart : Part e e.mem .shared (e.j * e.n)) (hlt : e.j * e.n < 2 ^ 64)
    {tb : MiriTbState} {x : MiriTbState × Nat} {t1 t2 : TbTagVal}
    (h0 : Reads e e.idJ tb x.1)
    (hk : execOutcomeStateTb prog {} post (fun _ => False) n
      (e.at_ x.1 5 x.2 19 0 [0, 56, 57, 58, 60, 61] [int 22 e.n,
        (45, .ptr e.buf, e.bufTag), (47, e.slice (e.i * e.n), t2),
        (48, e.slice (e.i * e.n), t1),
        (59, .ptr (e.ptr (e.j * e.n)), e.bufTag)])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 19)
      (e.at_ tb 5 x.2 17 1 [0, 49, 55] [int 22 e.n, (45, .ptr e.buf, e.bufTag),
        (47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1)]) := by
  have hmul := usize_mul hv.j hv.n
  rw [decide_eq_false (Nat.not_le_of_lt hlt),
    show Nat.mod _ _ = _ from Nat.mod_eq_of_lt hlt] at hmul
  let l := [int 22 e.n, (45, .ptr e.buf, e.bufTag),
    (47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1)]
  refine set_number (k := 10) (s1 := e.at_ tb 5 x.2 17 11
    [0, 56, 57, 58, 59, 61, 62] (l ++ [(60, .ptr e.buf, e.bufTag)]))
    (s2 := e.at_ x.1 5 x.2 17 12 [0, 56, 57, 58, 59, 61]
      (l ++ [(60, .ptr e.buf, e.bufTag), int 62 e.j])) hv.number_j h0 rfl
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ x.1 5 x.2 17 14 [0, 56, 57, 58, 59, 61]
    (l ++ [(60, .ptr e.buf, e.bufTag), int 62 e.j, int 63 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ x.1 5 x.2 17 15 [0, 56, 57, 58, 59, 61]
    (l ++ [(60, .ptr e.buf, e.bufTag), int 62 e.j, int 63 e.n,
      checked 64 (e.j * e.n) false])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
        (binary (fun h => nomatch h) rfl rfl hmul) rfl
        (checked_valid hlt) rfl rfl rfl) rfl) ?_
  refine set_int (k := 1) (s2 := e.at_ x.1 5 x.2 18 1 [0, 56, 57, 58, 59]
    (l ++ [(60, .ptr e.buf, e.bufTag), int 61 (e.j * e.n), int 62 e.j,
      int 63 e.n])) hlt rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  exact steps_and (k := 2) (s1 := e.at_ x.1 5 x.2 18 3 [0, 56, 57, 58, 59]
      (l ++ [(60, .ptr e.buf, e.bufTag), int 61 (e.j * e.n)]))
    (s2 := e.at_ x.1 5 x.2 19 0 [0, 56, 57, 58, 60, 61]
      (l ++ [(59, .ptr (e.ptr (e.j * e.n)), e.bufTag)])) rfl (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ptr_add hlt hpart.ptr) rfl rfl rfl) rfl) hk

/-- The second slice. -/
theorem second (hv : Valid e e.mem a vs)
    (hpart : Part e e.mem .shared (e.j * e.n))
    {x y z : MiriTbState × Nat} {t1 t2 t t' : TbTagVal}
    (h1 : Reborrows e .shared (e.slice (e.j * e.n)) e.bufTag t x y)
    (h2 : Reborrows e .shared (e.slice (e.j * e.n)) t t' y z)
    (hk : execOutcomeStateTb prog {} post (fun _ => False) n
      (e.at_ z.1 5 z.2 20 1 [0, 58, 65] [int 22 e.n, (45, .ptr e.buf, e.bufTag),
        (47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1),
        (56, e.slice (e.j * e.n), t'), (57, e.slice (e.j * e.n), t)])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 8)
      (e.at_ x.1 5 x.2 19 0 [0, 56, 57, 58, 60, 61] [int 22 e.n,
        (45, .ptr e.buf, e.bufTag), (47, e.slice (e.i * e.n), t2),
        (48, e.slice (e.i * e.n), t1),
        (59, .ptr (e.ptr (e.j * e.n)), e.bufTag)]) := by
  let l := [int 22 e.n, (45, .ptr e.buf, e.bufTag),
    (47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1)]
  refine set_int (k := 5) (s2 := e.at_ x.1 5 x.2 19 6 [0, 56, 57]
    (l ++ [(58, .ptr (e.ptr (e.j * e.n)), e.bufTag), int 65 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ y.1 5 y.2 20 0 [0, 56, 58, 65]
    (l ++ [(57, e.slice (e.j * e.n), t)])) (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (from_raw_parts (req := .shared) hv.n rfl rfl rfl hpart.valid
        (h1 _ rfl rfl rfl)) rfl rfl rfl) rfl) ?_
  exact step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl
    rfl hpart.valid (h2 _ rfl rfl rfl)) rfl rfl rfl rfl rfl) rfl) hk

/-- The return of the pair. -/
theorem returns (hlast : HasVec e e.last a)
    (hpart1 : Part e e.mem .mut (e.i * e.n))
    (hpart2 : Part e e.mem .shared (e.j * e.n)) (hret : Returnable e slab)
    {w x y z v : MiriTbState × Nat} {tb : MiriTbState}
    {t1 t2 t3 t4 t5 t6 t7 t8 : TbTagVal}
    (h1 : Reborrows e .mut (e.slice (e.i * e.n)) t2 t5 w x)
    (h2 : Reborrows e .shared (e.slice (e.j * e.n)) t4 t6 x y)
    (hexit : Exits e y.1 tb)
    (h3 : Reborrows e .mut (e.slice (e.i * e.n)) t5 t7 (tb, y.2) z none e.last)
    (h4 : Reborrows e .shared (e.slice (e.j * e.n)) t6 t8 z v none e.last)
    (h5 : Uses e tb (e.i * e.n) t5 .write)
    (h6 : Uses e tb (e.j * e.n) t6 .read)
    (hkept : Kept e (e.started slab false) tb)
    (hk : post (.returned ⟨e.pair, e.cm⟩)) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 10)
      (e.at_ w.1 5 w.2 20 1 [0, 58, 65] [int 22 e.n, (45, .ptr e.buf, e.bufTag),
        (47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1),
        (56, e.slice (e.j * e.n), t4), (57, e.slice (e.j * e.n), t3)]) := by
  let l := [int 22 e.n, (45, .ptr e.buf, e.bufTag)]
  refine steps_and (k := 2) (s1 := e.at_ w.1 5 w.2 20 3 [0]
      (l ++ [(47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1),
        (56, e.slice (e.j * e.n), t4), (57, e.slice (e.j * e.n), t3)]))
    (s2 := e.at_ y.1 5 y.2 20 4 [47, 56]
      ((0, e.pair, .seq [t5, t6]) :: l ++ [(48, e.slice (e.i * e.n), t1),
        (57, e.slice (e.j * e.n), t3)])) rfl (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (pair_of_refs
      (st' := e.at_ w.1 5 w.2 20 3 [0]
        (l ++ [(47, e.slice (e.i * e.n), t2), (48, e.slice (e.i * e.n), t1),
          (56, e.slice (e.j * e.n), t4), (57, e.slice (e.j * e.n), t3)]))
      (v1 := e.slice (e.i * e.n)) (v2 := e.slice (e.j * e.n)) rfl rfl
      hpart1.valid hpart2.valid rfl rfl (reborrow_pair (h1 _ rfl rfl rfl)
        (h2 _ rfl rfl rfl))) rfl rfl rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ y.1 5 y.2 20 10 [] [(0, e.pair, .seq [t5, t6])]) 6
    rfl ?_
  let s := e.at_ y.1 5 y.2 20 10 [] [(0, e.pair, .seq [t5, t6])]
  have hafter : extractReturnMemoryV2 e.cm e.last
      ((e.locals [] [(0, e.pair, .seq [t5, t6])]).map (·.1)) = e.cm :=
    hlast.returned (.head _) (.tail _ (.head _))
  have hsafe : tbCallerSafe [] { s with tbState := tb, mem := e.last }
      (some (pairTy, e.pair, .seq [t5, t6])) e.cm = true :=
    caller_safe (hkept _ rfl rfl fun _ _ h => h) (args_valid rfl rfl hret.args)
      (hret.places _ _ _ _ rfl rfl rfl rfl h5 h6) rfl
      (hret.handles _ _ _ rfl rfl rfl rfl)
  have h := return_ (p := prog) (progMeta := {}) (s := s) (st1 := s)
    (body := Captured.body_0) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (hexit s _ _ _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    hret.rodata hret.stay hret.now.valid hret.now.disjoint (owns_nothing e _)
    (reborrow_pair (h3 _ rfl rfl rfl) (h4 _ rfl rfl rfl))
    ((congrArg (tbCallerSafe _ _ _) hafter).trans hsafe)
  refine done h ?_
  exact (congrArg (fun cm => post (.returned ⟨e.pair, cm⟩)) hafter).mpr hk

end Body

/-! ## Entry -/

/-- At entry, the pointer to the buffer has the root tag of the buffer. -/
theorem tag_of_buffer {e : Env} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given a vs) (hs : Starting e slab) {b : AllocId}
    {c : Allocation}
    (hb : e.block = some b)
    (hc : findAllocation b e.given.allocations = some c) :
    e.bufTag = .ptrTag (some (e.root b)) :=
  Slices.buffer_tag hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl hb hc

theorem Valid.unused {e : Env} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given a vs) (hs : Starting e Proof.slab) : Unused e :=
  Slices.unused hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl

/-- What the caller gets is sound. -/
theorem caller_gets {e : Env} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given a vs) (hs : Starting e slab)
    (hq : ValidEntryArgsTb Captured.body_0 e.query) (hf : Fits e) :
    Returnable e slab :=
  Slices.returnable hv.toHasVec hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl hq.2.2.1 hq.2.2.2.2 ⟨rfl, rfl⟩ hf

/-- What a valid entry has. -/
theorem entry {q : Query} (h : ClaimEntryTb Captured.body_0 q) :
    ∃ aid off block start cap len n i j a vs,
      q.args = [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] ∧
      ∀ roots memTags next, Valid ⟨q.callerMem, roots, memTags, aid, off, block,
        start, cap, len, n, i, j, next⟩ (entryMemoryWithCaller q.callerMem) a
          vs := by
  let ⟨args, cm⟩ := q
  let ⟨⟨hmem, hargs, hrefs, _, _⟩, hplain, hempty⟩ := h
  have hargs : checkArgsMatchV2 args [.ref .mut slab, usizeTy, usizeTy] =
    true := hargs
  let ⟨v, others, he, hv, hothers⟩ := checkArgsMatchV2_cons_iff.mp hargs
  let ⟨v1, v2, he', h1, h2⟩ := checkArgsMatchV2_pair_inv hothers
  subst he' he
  let ⟨p, hp, hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hv
  subst hp
  let ⟨i, hi, hei⟩ := usize_of_valid h1
  let ⟨j, hj, hej⟩ := usize_of_valid h2
  subst hei hej
  have hvalid : refValidInMem (entryMemoryWithCaller cm) .mut slab (.ptr p) =
      .ok () := by
    have h : (match refValidInMem (entryMemoryWithCaller cm) .mut slab (.ptr p)
      with | .ok () => true | .error _ => false) = true :=
        bool_and_left (bool_and_left (bool_and_left hrefs))
    cases hr : refValidInMem (entryMemoryWithCaller cm) .mut slab (.ptr p) with
    | ok => rfl
    | error => rw [hr] at h; cases h
  let ⟨aid, a, vs, ha, hs, ho⟩ := of_ref rfl (by decide) rfl rfl rfl hvalid
  have hp : p = ⟨some aid, p.offsetBytes, .isize⟩ := by rw [← ha, ← hw]
  generalize p.offsetBytes = off at hp hs
  subst hp
  have hbounds : off.toNat + 32 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hs.bounds
  have hlength : a.bytes.length < 2 ^ 64 :=
    allocIdsValid_bytes_lt hmem (findAllocation_mem hs.find)
  have hoffset : off.toNat + 24 < 2 ^ 64 := by omega
  have hplain : callerBytesPlainTb [.ref .mut slab, usizeTy, usizeTy]
    [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] cm = true := hplain
  have hempty : emptyVecsPlainTb [.ref .mut slab, usizeTy, usizeTy]
    [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] cm = true := hempty
  have plain := fun o size => plain_beside (p := off.toNat + 8) o size hplain
    rfl hs.find
  let ⟨block, start, cap, len, others, hvs, hvec⟩ := vec_field hs ho rfl
    (by decide)
    ⟨rfl, rfl⟩ rfl rfl rfl (plain _ 8 (.inl (Nat.le_refl _)))
    (plain _ 8 (.inr (by omega)))
  have hroom := Handles.vec_has_room hempty
    (by rw [hvs] at hs; exact hs) rfl rfl rfl
  let ⟨w, hw, hsize⟩ := hs.field (i := 1) (sub := 24) (flay := ⟨8, 3⟩) rfl rfl
    rfl (by decide) rfl rfl
  let ⟨n, hn, hen⟩ := usize_of_stored hsize
  subst hen
  have hfields : vs = [.vec ⟨block, start, .isize⟩ cap len, usize n] := by
    have hlength := hs.fields_length
    subst hvs
    match others, hlength, hw with
    | [_], _, hw => cases hw; rfl
  have hplain := plain (off.toNat + 24) 8 (.inr (by omega))
  exact ⟨aid, off, block, start, cap, len, n, i, j, a, vs, rfl, fun _ _ _ =>
    ⟨⟨hmem, .refl _ (canonicalMem_entryMemoryWithCaller hmem), hs.find, hvec,
      hroom, hi, hj, hn⟩, hs, hfields, hsize, hplain, hoffset⟩⟩

/-! ## The run -/

/-- The start of the function, the reborrow of `self`, and
`assert_ne!(i, j)`. -/
abbrev entryOps (rest : List Op) : List Op :=
  .enter 1 :: .reborrow 0 0 1 (kindOf .mut) (some 1) true :: assertOps 7 rest

/-- The locals at the start of the function. -/
noncomputable abbrev _root_.Slices.Env.args₀ (e : Env) : List Slot :=
  (List.range 68).map (slot [13, 15, 29, 31, 39, 41, 54, 64, 66, 67, 0]
    ((1, e.self, .ptrTag (some e.next)) :: int 2 e.i :: int 3 e.j ::
      [14, 16, 17, 18, 19, 20, 21].map unit))

/-- The function at its start. -/
noncomputable abbrev _root_.Slices.Env.before (e : Env) (tb : MiriTbState) :
    StateTb :=
  during e (e.started slab false) e.given e.roots tb (e.next + 1) 0 0 e.args₀

section Run

variable {e : Env} {a : Allocation} {vs : List Val} {p q : Span}
  {rest : List Op} {post : TerminalOut → Prop} {n : Nat}

theorem enters (hq : ValidEntryArgsTb Captured.body_0
      ⟨[e.self, usize e.i, usize e.j], e.cm⟩)
    (hv : Valid e e.given a vs) (hs : Starting e slab)
    (hspans : ∀ s, s ∈ [p, q] → ∃ a, findAllocation s.aid e.given.allocations =
      some a ∧ s.off + s.size ≤ a.bytes.length)
    (hrun : ∀ s, s ∈ e.spans p q → ∀ x, run (inAlloc s.aid (e.spans p q))
      (withByte s.aid x (e.spans p q)) (entryOps rest) [] rootTree
        rootEntries = true) :
    ∃ tb, initStateTbWith prog {} ⟨[e.self, usize e.i, usize e.j], e.cm⟩ =
        .ok (e.before tb) ∧
      Runs (e.spans p q) (rootOf e.first) (fun i => e.next + i) tb frames
        (assertOps 7 rest) := by
  have hbounds : e.off.toNat + 32 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hv.slab.bounds
  have hself : ∀ off size, off + size ≤ e.off.toNat + 32 →
      ∃ a, findAllocation e.aid e.given.allocations = some a ∧
        off + size ≤ a.bytes.length := fun _ _ h =>
    ⟨a, hv.slab.find, Nat.le_trans h hbounds⟩
  have hstart : Runs (e.spans p q) (rootOf e.first) (fun i => e.next + i)
      e.first.tbState [] (entryOps rest) := by
    rw [hs.next]
    refine Entry.start hv.memory (fun s hs => ?_) hrun
    match s, hs with
    | _, .head _ => exact hself _ _ (Nat.le_refl _)
    | _, .tail _ (.head _) => exact hself _ _ (Nat.le_refl _)
    | _, .tail _ (.tail _ (.head _))
    | _, .tail _ (.tail _ (.tail _ (.head _)))
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) =>
      exact hself _ _ (Nat.add_le_add_left (by decide : 24 ≤ 32) _)
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs)))) =>
      exact hspans _ hs
  let entry (tags : Nat) (tb : MiriTbState) : StateTb :=
    { frames := [], nextFrameId := 2, nextTag := e.next + tags
      tbState := tb, memTags := e.memTags, allocRootTags := e.roots
      callerMem := e.cm, mem := e.given }
  let ⟨tb1, h1, hr1⟩ := hstart.enter rfl
  let ⟨tb2, h2, hr2⟩ := reborrow (st := entry 0 tb1) (req := .mut)
    (pt := slab) (v := e.self) (vtables := []) (sff := []) hr1 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a, hv.slab.find, hv.slab.live, fun _ _ => hv.slab.writable⟩ rfl
  refine ⟨tb2, ?_, hr2⟩
  refine (Entry.init (p := prog) (progMeta := {})
    (q := ⟨[e.self, usize e.i, usize e.j], e.cm⟩) (body := Captured.body_0)
    (st := entry 1 tb2) (tags := [.ptrTag (some e.next), .none, .none])
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hq h1 ?_).trans rfl
  have htag : tbStampValFromRoots e.first.allocRootTags e.self =
      .ptrTag (some (rootOf e.first e.aid)) :=
    congrArg TbTagVal.ptrTag (root_tag hv.slab.find)
  show tbRetagParamsLoop {} { frames := [], nextFrameId := 2
                              nextTag := e.first.nextTag, tbState := tb1
                              memTags := tbSeedEntryMemTags
                                e.first.allocRootTags e.given
                                [.ref .mut slab, usizeTy, usizeTy]
                                [e.self, usize e.i, usize e.j] []
                              allocRootTags := e.first.allocRootTags
                              callerMem := e.cm, mem := e.given } (some 1) 1
    [.ref .mut slab, usizeTy, usizeTy] [e.self, usize e.i, usize e.j]
    [tbStampValFromRoots e.first.allocRootTags e.self, .none, .none] [] = _
  rw [htag, ← hs.next, ← hs.memTags, ← hs.roots]
  exact retag h2 rfl

/-- `assert_ne!(i, j)`, which goes on at block 1 or 2. -/
theorem asserted (hv : Valid e e.given a vs) (hs : Starting e slab)
    {tb : MiriTbState}
    (h : Runs (e.spans p q) (rootOf e.first) (fun i => e.next + i) tb frames
      (assertOps 7 rest))
    (hrunI : ∀ b, run (.replicate 7 false ++ [true])
      (.replicate 7 false ++ [b]) ((assertOps 7 rest).drop 1) frames rootTree
        rootEntries = true)
    (hrunJ : ∀ b, run (.replicate 8 false ++ [true])
      (.replicate 8 false ++ [b]) ((assertOps 7 rest).drop 4) frames rootTree
        rootEntries = true)
    (hk : ∀ tb, Runs (e.all p q) e.root
        (Prune.skip 2 1 (Prune.skip 1 1 fun i => e.next + i)) tb frames rest →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 2 (e.names 1) (if e.i = e.j then 1 else 2) 0 [0, 10, 11, 12]
          [unit 4,
            (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
            (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)])) :
    execOutcomeStateTb prog {} post (fun _ => False)
      (n + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 4 + 1 + 1 + 1 + 1 + 3)
      (e.before tb) := by
  have hcan := canonicalMem_entryMemoryWithCaller hv.memory
  let ⟨hrootI, _⟩ := Panic.new_id (cm := e.cm) (id := e.idI) (Nat.le_refl _)
  let ⟨hrootJ, _⟩ := Panic.new_id (cm := e.cm) (id := e.idJ) (Nat.le_succ _)
  let ⟨hclearI, hclearJ⟩ := no_pointers hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl
  exact assert_ne (p := prog) (b := Captured.body_0) (target := 2) (e := e)
    (more := e.args₀.drop 13) hcan hv.i hv.j hrootI hrootJ hclearI hclearJ rfl h
    hrunI hrunJ hk

/-- The function after `assert_ne!(i, j)`, up to `as_mut_ptr`. It aborts if the
ranges do not fit. -/
theorem to_ptr (hv : Valid e e.mem a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s) {tb : MiriTbState}
    (hne : e.i ≠ e.j)
    (h : Runs (e.all p q) e.root
      (Prune.skip 2 1 (Prune.skip 1 1 fun i => e.next + i)) tb frames
        (script rest))
    (habort : ¬ Fits e → post (.aborted e.cm))
    (hk : Fits e → ∀ tb, Runs (e.all p q) e.root e.names tb frames rest →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 5 (e.names 7) 14 0 [0, 46]
          [int 22 e.n, (45, .ptr e.buf, e.bufTag)])) :
    execOutcomeStateTb prog {} post (fun _ => False)
      (n + 11 + 28 + 26 + 1 + 9) (e.at_ tb 2 (e.names 1) 2 0 [0, 10, 11, 12]
        [unit 4, (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
          (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]) := by
  have h := h.forget (tags' := e.names) fun
    | 0 => rfl
    | _ + 1 => rfl
  refine load_size hv h fun tb h => ?_
  refine bound_i hv hmore h (fun hn => habort fun hf => hn hf.2.1)
    fun tb h => ?_
  cases Nat.lt_or_ge e.len.toNat (e.i * e.n + e.n) with
  | inl hlt =>
    have hlt := Nat.not_le_of_lt hlt
    rw [decide_eq_false hlt]
    exact too_long_i hv h (habort fun hf => hlt hf.2.1)
  | inr hle =>
    rw [decide_eq_true hle]
    refine bound_j hv hmore (hv.kept h).2
      (fun hn => habort fun hf => hn hf.2.2) fun tb h => ?_
    cases Nat.lt_or_ge e.len.toNat (e.j * e.n + e.n) with
    | inl hlt =>
      have hlt := Nat.not_le_of_lt hlt
      rw [decide_eq_false hlt]
      exact too_long_j hv h (habort fun hf => hlt hf.2.2)
    | inr hle' =>
      rw [decide_eq_true hle']
      exact mut_ptr hv hmore (hv.kept h).2 (hk ⟨hne, hle, hle'⟩)

end Run

section End

variable {e : Env} {a : Allocation} {vs : List Val} {p q : Span}
  {post : TerminalOut → Prop}

/-- The reads of `i` and `j`, the reborrows of the slices, and the end of the
function. It starts with the borrow trees `tb` and the next tag `nt`. -/
structure Chain (e : Env) (tb : MiriTbState) (nt : Nat) : Prop where
  run : ∃ (tb1 tb2 tb3 : MiriTbState)
      (y1 y2 y3 y4 y5 y6 y7 y8 : MiriTbState × Nat)
      (t1 t2 t3 t4 t5 t6 t7 t8 : TbTagVal),
    Reads e e.idI tb tb1 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) e.bufTag t1 (tb1, nt) y1 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t1 t2 y1 y2 ∧
    Reads e e.idJ y2.1 tb2 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) e.bufTag t3 (tb2, y2.2) y3 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t3 t4 y3 y4 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t2 t5 y4 y5 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t4 t6 y5 y6 ∧
    Exits e y6.1 tb3 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t5 t7 (tb3, y6.2) y7 none e.last ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t6 t8 y7 y8 none e.last ∧
    Uses e tb3 (e.i * e.n) t5 .write ∧ Uses e tb3 (e.j * e.n) t6 .read ∧
    Kept e (e.started slab false) tb3

/-- What the function does to the borrow trees from there if the slices are
empty. -/
abbrev emptyOps : List Op := [.access 7 0 .read, .access 8 0 .read, .exit 1,
  .access 7 0 .write, .access 8 0 .write, .onlyOwn 0 1]

theorem chain_empty (hv : Valid e e.mem a vs) (hunused : Unused e)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s) (hb : e.block = none)
    {tb : MiriTbState} {nt : Nat}
    (h : Runs (e.all p q) e.root e.names tb frames emptyOps) :
    Chain e tb nt :=
  let ⟨tb1, h1, r1⟩ := reads (id := e.idI) h rfl rfl
  let ⟨tb2, h2, r2⟩ := reads (id := e.idJ) r1 rfl rfl
  let ⟨_, h3, r3⟩ := exit (m := e.mem) r2 rfl rfl (hv.live hmore)
  let ⟨tb3, h3, r3⟩ := exits hv.toHasVec hunused h3 r3 rfl rfl rfl rfl
  have h {req k tag x prot m} := empty_reborrow (e := e) (req := req) (k := k)
    (tag := tag) (x := x) (prot := prot) (m := m) hb
  ⟨⟨tb1, tb2, tb3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h, h, h2,
    h, h, h, h, h3, h, h, empty_uses hb, empty_uses hb,
    (hv.kept r3).1⟩⟩

/-- What it does if they are not. Ranges 5 and 6 are the first and the second
slice. -/
abbrev sliceOps : List Op := [
  .access 7 0 .read,
  .reborrow 5 0 8 (kindOf .mut) none false,
  .reborrow 5 8 9 (kindOf .mut) none false,
  .access 8 0 .read,
  .reborrow 6 0 10 (kindOf .shared) none false,
  .reborrow 6 10 11 (kindOf .shared) none false,
  .reborrow 5 9 12 (kindOf .mut) none false,
  .reborrow 6 11 13 (kindOf .shared) none false,
  .exit 1,
  .access 7 0 .write,
  .access 8 0 .write,
  .onlyOwn 0 1,
  -- The caller can use the slices.
  also [] [.access 5 12 .write],
  also [] [.access 6 13 .read],
  .reborrow 5 12 14 (kindOf .mut) none false,
  .reborrow 6 13 15 (kindOf .shared) none false]

/-- Reborrows of slices of the buffer `b`. -/
theorem chain_buffer (hv : Valid e e.mem a vs) (hlast : HasVec e e.last a)
    (hunused : Unused e) (hf : Fits e) {b : AllocId} (hb : e.block = some b)
    (htag : e.bufTag = .ptrTag (some (e.root b)))
    {tb : MiriTbState}
    (h : Runs (e.all (e.part₁ b) (e.part₂ b)) e.root e.names tb frames
      sliceOps) : Chain e tb (e.names 7) := by
  have hin := Slices.in_buffer hv.toHasVec hf hb
  have hin' := Slices.in_buffer hlast hf hb
  let ⟨tb1, h1, r1⟩ := reads (id := e.idI) h rfl rfl
  let ⟨tb2, h2, r2⟩ :=
    slice_reborrow hb r1 rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb3, h3, r3⟩ :=
    slice_reborrow hb r2 rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb4, h4, r4⟩ := reads (id := e.idJ) r3 rfl rfl
  let ⟨tb5, h5, r5⟩ :=
    slice_reborrow hb r4 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨tb6, h6, r6⟩ :=
    slice_reborrow hb r5 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨tb7, h7, r7⟩ :=
    slice_reborrow hb r6 rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb8, h8, r8⟩ :=
    slice_reborrow hb r7 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨_, h9, r9⟩ := exit (m := e.mem) r8 rfl rfl (hv.live hin.live)
  let ⟨tb9, h9, r9⟩ := exits hv.toHasVec hunused h9 r9 rfl rfl rfl rfl
  let ⟨hkept, r9⟩ := hv.kept r9
  let ⟨use1, r9⟩ := Runs.also r9
  let ⟨use2, r9⟩ := Runs.also r9
  let ⟨tb10, h10, r10⟩ :=
    slice_reborrow hb r9 rfl rfl rfl hin.bound₁ hv.n hin'.first
  let ⟨tb11, h11, _⟩ :=
    slice_reborrow hb r10 rfl rfl rfl hin.bound₂ hv.n hin'.second
  exact ⟨⟨tb1, tb4, tb9, (tb2, _), (tb3, _), (tb5, _), (tb6, _), (tb7, _),
    (tb8, _), (tb10, _), (tb11, _), _, _, _, _, _, _, _, _, h1, htag ▸ h2, h3,
    h4, htag ▸ h5, h6, h7, h8, h9, h10, h11, slice_uses hb use1 rfl rfl,
    slice_uses hb use2 rfl rfl, hkept⟩⟩

/-- The function after `as_mut_ptr`. -/
theorem to_end (hv : Valid e e.mem a vs) (hlast : HasVec e e.last a)
    (hf : Fits e) (hret : Returnable e slab) {tb : MiriTbState} {nt : Nat}
    (hchain : Chain e tb nt) (hk : post (.returned ⟨e.pair, e.cm⟩)) :
    execOutcomeStateTb prog {} post (fun _ => False) (0 + 10 + 8 + 19 + 23)
      (e.at_ tb 5 nt 14 0 [0, 46]
        [int 22 e.n, (45, .ptr e.buf, e.bufTag)]) := by
  let ⟨tb1, tb2, tb3, y1, y2, y3, y4, y5, y6, y7, y8, t1, t2, t3, t4, t5, t6,
    t7, t8, hi, h1, h2, hj, h3, h4, h5, h6, hexit, h7, h8, use1, use2,
    hkept⟩ := hchain.run
  have hlen : e.len.toNat < 2 ^ 64 := e.len.toBitVec.isLt
  have hpi := hv.part .mut hf.2.1
  have hpj := hv.part .shared hf.2.2
  have hi' := hf.2.1
  have hj' := hf.2.2
  refine first (x := (tb1, nt)) hv hpi (by omega) hi h1 h2 ?_
  refine second_ptr (x := (tb2, y2.2)) hv hpj (by omega) hj ?_
  refine second hv hpj h3 h4 ?_
  exact returns hlast hpi hpj hret h5 h6 hexit h7 h8 use1 use2 hkept hk

end End

/-! ### The scripts -/

/-- Whether a byte is in `self` if it is in one of its fields. Range 0 is
`self`, and ranges 1 to 4 are in it. -/
abbrev Nested (in₁ in₂ in₃ in₄ in₅ : Bool) : Prop :=
  (in₁ || !(in₂ || (in₃ || (in₄ || (in₅ || false))))) = true

/-- The script has no undefined behavior for any byte of the allocation of
`self`, and uses `self` only for its own bytes. -/
theorem self_runs : ∀ in₁ in₂ in₃ in₄ in₅ : Bool, Nested in₁ in₂ in₃ in₄ in₅ →
    run [true, true, true, true, true, false, false]
      [in₁, in₂, in₃, in₄, in₅, false, false] (entryOps (script sliceOps)) []
      rootTree rootEntries = true := by
  decide +kernel

/-- Nor for any byte of the buffer, as the slices are disjoint. -/
theorem buffer_runs : ∀ in₆ in₇ : Bool, (in₆ && in₇) = false →
    run [false, false, false, false, false, true, true]
      [false, false, false, false, false, in₆, in₇]
      (entryOps (script sliceOps)) [] rootTree rootEntries = true := by
  decide +kernel

/-- Nor for a byte elsewhere, also if the slices are empty. -/
theorem elsewhere_runs : ∀ ops, ops ∈ [sliceOps, emptyOps] →
    run (.replicate 7 false) (.replicate 7 false) (entryOps (script ops)) []
      rootTree rootEntries = true
  | _, .head _ => by decide +kernel
  | _, .tail _ (.head _) => by decide +kernel

/-- So it has none for any byte, as `self` and the buffer are in different
allocations. -/
theorem script_runs : ∀ inSelf inBuf in₁ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    (inSelf && inBuf) = false →
    ((inBuf && in₆) && (inBuf && in₇)) = false → Nested in₁ in₂ in₃ in₄ in₅ →
    run [inSelf, inSelf, inSelf, inSelf, inSelf, inBuf, inBuf]
      [inSelf && in₁, inSelf && in₂, inSelf && in₃, inSelf && in₄,
        inSelf && in₅, inBuf && in₆, inBuf && in₇]
      (entryOps (script sliceOps)) [] rootTree rootEntries = true
  | true, false, _, _, _, _, _, _, _, _, _, h => self_runs _ _ _ _ _ h
  | false, true, _, _, _, _, _, _, _, _, h, _ => buffer_runs _ _ h
  | false, false, _, _, _, _, _, _, _, _, _, _ => elsewhere_runs _ (.head _)
  | true, true, _, _, _, _, _, _, _, h, _, _ => nomatch h

theorem short_runs_in : ∀ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    run (.replicate 7 true) [true, in₂, in₃, in₄, in₅, in₆, in₇]
      (entryOps (script emptyOps)) [] rootTree rootEntries = true := by
  decide +kernel

theorem short_runs_out : ∀ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    Nested false in₂ in₃ in₄ in₅ →
    run (.replicate 7 true) [false, in₂, in₃, in₄, in₅, in₆, in₇]
      (entryOps (script emptyOps)) [] rootTree rootEntries = true := by
  decide +kernel

/-- The script of a run that does not reach the slices, or has empty ones. -/
theorem short_runs : ∀ here in₁ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    Nested in₁ in₂ in₃ in₄ in₅ →
    run [here, here, here, here, here, here, here]
      [here && in₁, here && in₂, here && in₃, here && in₄, here && in₅,
        here && in₆, here && in₇]
      (entryOps (script emptyOps)) [] rootTree rootEntries = true
  | true, true, _, _, _, _, _, _, _ => short_runs_in _ _ _ _ _ _
  | true, false, _, _, _, _, _, _, h => short_runs_out _ _ _ _ _ _ h
  | false, _, _, _, _, _, _, _, _ => elsewhere_runs _ (.tail _ (.head _))

theorem panic_runs : ∀ here in₁ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    run [here, here, here, here, here, here, here]
      [here && in₁, here && in₂, here && in₃, here && in₄, here && in₅,
        here && in₆, here && in₇]
      (entryOps panicOps) [] rootTree rootEntries = true := by
  decide +kernel

/-- The rest of these scripts also runs for the allocation of `i`, from the time
that it exists. -/
theorem i_runs : ∀ ops, ops ∈ [script sliceOps, script emptyOps, panicOps] →
    ∀ b, run (.replicate 7 false ++ [true]) (.replicate 7 false ++ [b])
      ((assertOps 7 ops).drop 1) frames rootTree rootEntries = true
  | _, .head _ => by decide +kernel
  | _, .tail _ (.head _) => by decide +kernel
  | _, .tail _ (.tail _ (.head _)) => by decide +kernel

/-- And for that of `j`. -/
theorem j_runs : ∀ ops, ops ∈ [script sliceOps, script emptyOps, panicOps] →
    ∀ b, run (.replicate 8 false ++ [true]) (.replicate 8 false ++ [b])
      ((assertOps 7 ops).drop 4) frames rootTree rootEntries = true
  | _, .head _ => by decide +kernel
  | _, .tail _ (.head _) => by decide +kernel
  | _, .tail _ (.tail _ (.head _)) => by decide +kernel

/-! ## The outcome -/

/-- The function returns the two slices if the ranges fit, and aborts if they do
not. -/
def Outcome (e : Env) (out : TerminalOut) : Prop :=
  Fits e ∧ out = .returned ⟨e.pair, e.cm⟩ ∨ ¬ Fits e ∧ out = .aborted e.cm

/-- `prog` runs to the outcome from the entry `e`. -/
def Runs (e : Env) : Prop :=
  ∃ s fuel, initStateTbWith prog {} ⟨[e.self, usize e.i, usize e.j], e.cm⟩ =
      .ok s ∧
    execOutcomeStateTb prog {} (Outcome e) (fun _ => False) fuel s

section Cases

variable {e : Env} {a : Allocation} {vs : List Val}

/-- No bytes, at `self`. -/
noncomputable abbrev _root_.Slices.Env.nothing (e : Env) : Span :=
  ⟨e.aid, e.off.toNat, 0⟩

theorem nothing_live (hv : Valid e e.mem a vs) :
    ∀ s, s ∈ [e.nothing, e.nothing] → Live e.mem .shared s
  | _, .head _ | _, .tail _ (.head _) =>
    ⟨a, hv.slab.find, hv.slab.live, fun h => nomatch h⟩

theorem nothing_exists (hv : Valid e e.given a vs) :
    ∀ s, s ∈ [e.nothing, e.nothing] →
      ∃ a, findAllocation s.aid e.given.allocations = some a ∧
        s.off + s.size ≤ a.bytes.length
  | _, .head _ | _, .tail _ (.head _) => ⟨a, hv.slab.find, Nat.le_trans
      (Nat.add_le_add_left (Nat.zero_le 32) _)
      (Nat.le_of_ble_eq_true hv.slab.bounds)⟩

/-- The run that panics because `i == j`. -/
theorem runs_equal (hq : ValidEntryArgsTb Captured.body_0
      ⟨[e.self, usize e.i, usize e.j], e.cm⟩)
    (hv : Valid e e.given a vs) (hs : Starting e slab) (h : e.i = e.j) :
    Runs e := by
  let ⟨tb, hinit, hrun⟩ := enters (rest := panicOps) hq hv hs
    (nothing_exists hv) fun s _ x => panic_runs _ _ _ _ _ _ _ _
  refine ⟨_, _, hinit, asserted (n := 0 + 1 + 1 + 1 + 2) hv hs hrun
    (i_runs _ (.tail _ (.tail _ (.head _))))
    (j_runs _ (.tail _ (.tail _ (.head _)))) fun tb h' => ?_⟩
  rw [ite_eq_left h]
  exact equal hv.later h' (.inr ⟨fun hf => hf.1 h, rfl⟩)

/-- The runs that abort later, or that return slices without a buffer. -/
theorem runs_without_buffer (hq : ValidEntryArgsTb Captured.body_0
      ⟨[e.self, usize e.i, usize e.j], e.cm⟩)
    (hv : Valid e e.given a vs) (hs : Starting e slab) (hne : e.i ≠ e.j)
    (hret : Fits e → Returnable e slab)
    (hnone : Fits e → e.block = none) : Runs e := by
  let ⟨tb, hinit, hrun⟩ := enters (rest := script emptyOps) hq hv hs
    (nothing_exists hv) fun s _ x => short_runs _ _ _ _ _ _ _ _
      (inside_self (fields := [(24, 8), (0, 24), (8, 16), (16, 8)]) rfl)
  refine ⟨_, _, hinit, asserted (n := 0 + 10 + 8 + 19 + 23 + 11 + 28 + 26 + 1 +
    9) hv hs hrun (i_runs _ (.tail _ (.head _)))
    (j_runs _ (.tail _ (.head _))) fun tb h => ?_⟩
  rw [ite_eq_right hne]
  refine to_ptr (n := 0 + 10 + 8 + 19 + 23) hv.later (nothing_live hv.later) hne
    h (fun hf => .inr ⟨hf, rfl⟩) fun hf tb h => ?_
  exact to_end hv.later hv.last hf (hret hf) (chain_empty hv.later
    (hv.unused hs) (nothing_live hv.later) (hnone hf) h) (.inl ⟨hf, rfl⟩)

/-- The runs that return slices of the buffer `b`. -/
theorem runs_with_buffer (hq : ValidEntryArgsTb Captured.body_0
      ⟨[e.self, usize e.i, usize e.j], e.cm⟩)
    (hv : Valid e e.given a vs) (hs : Starting e slab)
    (hret : Fits e → Returnable e slab) {b : AllocId} (hb : e.block = some b)
    (hf : Fits e) : Runs e := by
  have hin := Slices.in_buffer hv.later.toHasVec hf hb
  let ⟨c, hc, hbounds⟩ := (Slices.in_buffer hv.toHasVec hf hb).exists_
  have hapart : Nat.beq e.aid b = false := hv.vec.apart b hb
  let ⟨tb, hinit, hrun⟩ := enters (p := e.part₁ b) (q := e.part₂ b)
    (rest := script sliceOps) hq hv hs (fun s hs => by
      have h := hbounds s hs
      match s, hs with
      | _, .head _ | _, .tail _ (.head _) => exact ⟨c, hc, h⟩)
    fun s _ x => script_runs _ _ _ _ _ _ _ _ _ (by
      refine bool_eq_false_of_ne_true fun hboth => ?_
      have h1 : e.aid = s.aid := nat_eq_of_beq (bool_and_left hboth)
      have h2 : b = s.aid := nat_eq_of_beq (bool_and_right hboth)
      rw [h1, h2, Anneal.InitLemmas.nat_beq_refl] at hapart
      cases hapart) (hf.apart_bytes _ _)
        (inside_self (fields := [(24, 8), (0, 24), (8, 16), (16, 8)]) rfl)
  refine ⟨_, _, hinit, asserted (n := 0 + 10 + 8 + 19 + 23 + 11 + 28 + 26 + 1 +
    9) hv hs hrun (i_runs _ (.head _))
    (j_runs _ (.head _)) fun tb h => ?_⟩
  rw [ite_eq_right hf.1]
  refine to_ptr (n := 0 + 10 + 8 + 19 + 23) hv.later hin.live hf.1 h
    (fun hf => .inr ⟨hf, rfl⟩) fun hf tb h => ?_
  exact to_end hv.later hv.last hf (hret hf) (chain_buffer hv.later hv.last
    (hv.unused hs) hf hb (tag_of_buffer hv hs hb hc) h) (.inl ⟨hf, rfl⟩)

theorem runs (hq : ValidEntryArgsTb Captured.body_0
      ⟨[e.self, usize e.i, usize e.j], e.cm⟩)
    (hv : Valid e e.given a vs) (hs : Starting e slab)
    (hret : Fits e → Returnable e slab) : Runs e := by
  cases Nat.decEq e.i e.j with
  | isTrue h => exact runs_equal hq hv hs h
  | isFalse hne =>
    cases hb : e.block with
    | none => exact runs_without_buffer hq hv hs hne hret fun _ => hb
    | some b =>
      cases (inferInstance : Decidable (Fits e)) with
      | isFalse hf =>
        exact runs_without_buffer hq hv hs hne hret fun h => absurd h hf
      | isTrue hf => exact runs_with_buffer hq hv hs hret hb hf

end Cases

/-- Every valid entry is one of the runs above. -/
theorem every_entry {q : Query} (hq : ClaimEntryTb Captured.body_0 q) :
    ∃ e a vs, q = ⟨[e.self, usize e.i, usize e.j], e.cm⟩ ∧
      Valid e e.given a vs ∧
      (Fits e → Returnable e slab) ∧ Runs e := by
  let ⟨aid, off, block, start, cap, len, n, i, j, a, vs, hargs, hv⟩ := entry hq
  let ⟨args, cm⟩ := q
  have hargs : args = [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] := hargs
  subst hargs
  let st := allocated cm (entryMemoryWithCaller cm)
  have hv := hv st.allocRootTags (tbSeedEntryMemTags st.allocRootTags
    (entryMemoryWithCaller cm) [.ref .mut slab, usizeTy, usizeTy]
    [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] []) st.nextTag
  have hret := caller_gets hv ⟨rfl, rfl, rfl⟩ hq.1
  exact ⟨_, a, vs, rfl, hv, hret, runs hq.1 hv ⟨rfl, rfl, rfl⟩ hret⟩

/-! ## The specification -/

section Specification

variable {e : Env} {a : Allocation} {vs : List Val}

theorem holds (hv : Valid e e.given a vs) :
    Spec.Holds e.cm ⟨some e.aid, e.off, .isize⟩ e.buf e.len.toNat e.n := by
  have h := hv.slab.load
  rw [hv.fields] at h
  exact ⟨e.aid, e.cap, e.len, rfl, rfl, hv.n, h⟩

theorem paired (hv : Valid e e.given a vs) (hf : Fits e) :
    Spec.paired e.query e.pair e.cm :=
  ⟨_, e.buf, e.len.toNat, e.n, e.i, e.j, _, _, rfl, hv.i, hv.j, holds hv, hf,
    hf.apart, rfl, ⟨rfl, hv.in_buffer hf.2.1⟩, ⟨rfl, hv.in_buffer hf.2.2⟩, rfl⟩

theorem refused (hv : Valid e e.given a vs) (hf : ¬ Fits e) :
    Spec.refused e.query e.cm :=
  ⟨_, e.buf, e.len.toNat, e.n, e.i, e.j, rfl, hv.i, hv.j, holds hv, hf, rfl⟩

end Specification

/-- A caller with three rows of two bytes. -/
noncomputable def caller : Query :=
  ⟨[.ptr ⟨some 1, 0, .isize⟩, usize 0, usize 2], ⟨[
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 6 6 ++
        [2, 0, 0, 0, 0, 0, 0, 0].map (.init · none) },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := List.replicate 6 (.init 7 none) }]⟩⟩

theorem caller_valid : ClaimEntryTb Captured.body_0 caller := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem satisfies : BodySatisfiesEntry MirProfileV3Tb Captured.program 0
    Spec.specs.gaps Captured.body_0 Spec.pairMut := by
  refine ⟨rfl, rfl, rfl, ?_, fun q hq _ => ?_, fun q hq _ => ?_, .inl ⟨rfl,
    .inl ⟨caller, caller_valid, fun _ => True.intro, True.intro⟩⟩⟩
  · intro g h
    match g, h with
    | _, .head _ => exact .tail _ (.head _)
    | _, .tail _ (.head _) => exact .tail _ (.tail _ (.head _))
    | _, .tail _ (.tail _ (.head _)) =>
      exact .tail _ (.tail _ (.tail _ (.head _)))
  · let ⟨e, a, vs, he, hv, hret, s, fuel, hinit, hrun⟩ := every_entry hq
    subst he
    exact (Claims.of_run rfl hinit hrun).1
  · let ⟨e, a, vs, he, hv, hret, s, fuel, hinit, hrun⟩ := every_entry hq
    subst he
    let ⟨_, hdiv, hout⟩ := Claims.of_run rfl hinit hrun
    refine ⟨fun _ => hdiv, fun r m hp => ?_, fun m hp => ?_, fun m hp => ?_⟩
    · let ⟨out, ho, hm⟩ := hout _ hp
      cases ho with
      | inl h =>
        have hm := (congrArg _ h.2).symm.trans hm
        cases hm
        have hr := hret h.1
        exact ⟨⟨rfl, hv.memory, hr.stay, hr.after.valid,
          owns_nothing e _, hr.after.disjoint⟩,
          paired hv h.1⟩
      | inr h => cases (congrArg _ h.2).symm.trans hm
    · let ⟨out, ho, hm⟩ := hout _ hp
      cases ho with
      | inl h => cases (congrArg _ h.2).symm.trans hm
      | inr h => cases (congrArg _ h.2).symm.trans hm
    · let ⟨out, ho, hm⟩ := hout _ hp
      cases ho with
      | inl h => cases (congrArg _ h.2).symm.trans hm
      | inr h =>
        have hm := (congrArg _ h.2).symm.trans hm
        cases hm
        exact ⟨hv.memory, rfl, refused hv h.1⟩

/-- The captured crate. -/
theorem envelope : EnvelopeTheorem (mkEnvelope
    (mirEnvelopeModel Captured.program) Captured.program Spec.specs.entries
    Spec.specs.stubs Spec.specs.refutations Spec.specs.claimShapes
    Spec.specs.gaps) := by
  have bodies : ∀ {motive : Nat → Body → Prop}, motive 0 Captured.body_0 →
      ∀ i body, Trusted.MirSemantics.getElem? Captured.program.bodies i =
        some body → motive i body := by
    intro motive h0 i body h
    match i, h with
    | 0, h => cases h; exact h0
    | i + 1, h => cases h
  refine ⟨⟨(by decide : "mir_profile_v3_tb" ≠ ""), rfl, bodies rfl, rfl,
      fun h => (nomatch h), ⟨rfl, .head _⟩, ?_, ?_⟩,
    ?_, ?_, ?_, fun _ h => (nomatch h), fun _ h => (nomatch h), ?_⟩
  · intro cs h
    match cs, h with
    | _, .head _ => exact ⟨rfl, fun _ h => (nomatch h)⟩
  · exact fun g h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  · exact fun e h => ⟨.head _, match e, h with
      | _, .head _ => fun h => (nomatch h)⟩
  · exact ⟨by decide, fun _ h => (nomatch h), True.intro⟩
  · intro e h
    match e, h with
    | _, .head _ => exact ⟨0, Captured.body_0, rfl, satisfies⟩
  · exact bodies (.head _)

theorem verify : Expected.claim :=
  have h := And.intro envelope (And.intro True.intro True.intro)
  ⟨rfl, fun h => (nomatch h), h⟩

end Proof
