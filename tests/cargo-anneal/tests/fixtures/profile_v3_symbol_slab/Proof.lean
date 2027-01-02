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
`get_pair_mut` has no undefined behavior under Tree Borrows for any valid entry
whose slab has all its symbols. It returns the two symbols if both are in range
and different, and aborts if not.

The invariant of the slab bounds the products `dest * ss` and `src * ss`, which
the function computes without overflow checks.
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

/-- The locals of `get_pair_mut`, as in `Slices.Env.later`. Those listed here
have no value, or the unit value, throughout the body. -/
noncomputable abbrev _root_.Slices.Env.locals (e : Env) (unset : List Nat)
    (vals : Locals) : List Slot :=
  (List.range 61).map
    (e.later ([13, 15, 27, 28, 34, 35, 59, 60] ++ unset)
      (vals ++ [14, 16, 17, 18, 19, 20, 21, 22, 29, 36].map unit))

/-- `get_pair_mut` at statement `i` of block `b`, as in `Slices.Env.state`. -/
noncomputable abbrev _root_.Slices.Env.at_ (e : Env) (tb : MiriTbState)
    (fid nt b i : Nat) (unset : List Nat) (vals : Locals) : StateTb :=
  e.state (e.started slab true) (e.locals unset vals) tb fid nt b i

/-! ## The script -/

/-- `self`, `self.count`, `self.symbol_size`, and `self.data`, the pointer and
the length of the vector, and two more ranges. -/
noncomputable abbrev _root_.Slices.Env.spans (e : Env) (p q : Span) :
    List Span :=
  [⟨e.aid, e.off.toNat, 40⟩, ⟨e.aid, e.off.toNat + 24, 8⟩,
    ⟨e.aid, e.off.toNat + 32, 8⟩, ⟨e.aid, e.off.toNat, 24⟩,
    ⟨e.aid, e.off.toNat + 8, 16⟩, p, q]

/-- These ranges, and `dest` and `src`. -/
noncomputable abbrev _root_.Slices.Env.all (e : Env) (p q : Span) : List Span :=
  (e.spans p q ++ [e.spanI]) ++ [e.spanJ]

/-- What the body does to the borrow trees after `assert_ne!(dest, src)`, until
it has the pointer to the buffer, and then `rest`. Tag 1 is that of `self`.
Where the body can abort, the script checks what `self` was used for. -/
abbrev opsMutPtr (rest : List Op) : List Op :=
  .access 2 1 .read :: .access 7 0 .read :: .access 8 0 .read ::
    .reborrow 3 1 2 (kindOf .mut) none false ::
      methodOps .mut true 2 3 4 2 3 rest

abbrev script (rest : List Op) : List Op :=
  .forget 1 6 :: .access 7 0 .read :: .access 1 1 .read :: .onlyOwn 0 1 ::
    .access 8 0 .read :: .access 1 1 .read :: .onlyOwn 0 1 :: opsMutPtr rest

/-- The script of the panic, whose message has `dest` and `src`. -/
abbrev panicOps : List Op :=
  [.access 7 6 .read, .access 8 7 .read, .onlyOwn 0 1]

/-! ## The body -/

/-- What the memory `m` has at `self`, whose fields have the values `vs`. -/
structure Valid (e : Env) (m : MemoryState) (count : Nat) (a : Allocation)
    (vs : List Val) : Prop extends HasVec e m a where
  slab : Stored m e.aid a e.off.toNat ⟨40, 3⟩ slab (.tuple vs)
  fields : vs = [.vec e.buf e.cap e.len, usize count, usize e.n]
  countLt : count < 2 ^ 64
  storedCount : Stored m e.aid a (e.off.toNat + 24) ⟨8, 3⟩
    (.int .isize false) (usize count)
  plainCount : tbValBytesProvOk ((a.bytes.drop (e.off.toNat + 24)).take 8)
    (usize count) (.int .isize false) = true
  storedSize : Stored m e.aid a (e.off.toNat + 32) ⟨8, 3⟩
    (.int .isize false) (usize e.n)
  plainSize : tbValBytesProvOk ((a.bytes.drop (e.off.toNat + 32)).take 8)
    (usize e.n) (.int .isize false) = true
  offset : e.off.toNat + 32 < 2 ^ 64

theorem Valid.later {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) : Valid e e.mem count a vs :=
  { hv.toHasVec.later, hv with
    slab := hv.slab.keep (later_frame hv.memory) rfl
    storedCount := hv.storedCount.keep (later_frame hv.memory) rfl
    storedSize := hv.storedSize.keep (later_frame hv.memory) rfl }

/-- The assertions hold. -/
def Good (e : Env) (count : Nat) : Prop :=
  e.i ≠ e.j ∧ e.i < count ∧ e.j < count

theorem Good.fits {e : Env} {count : Nat} (h : Good e count)
    (hinv : count * e.n ≤ e.len.toNat) : Fits e := by
  have hle : ∀ {k : Nat}, k < count → k * e.n + e.n ≤ e.len.toNat := by
    intro k hk
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hk) hinv
  exact ⟨h.1, hle h.2.1, hle h.2.2⟩

section Body

variable {e : Env} {count : Nat} {a : Allocation} {vs : List Val} {p q : Span}
  {rest : List Op} {tb : MiriTbState} {n : Nat} {post : TerminalOut → Prop}

/-- Nothing that the function has done is undefined behavior for a safe caller.
The next operation of the script checks this. -/
theorem Valid.kept {m : MemoryState} (hv : Valid e m count a vs)
    {tags : Nat → Nat} {F : List MiriFrameProtectors}
    (h : Runs (e.all p q) e.root tags tb F (.onlyOwn 0 1 :: rest))
    (htag : tags 0 = e.next := by rfl) :
    Kept e (e.started Proof.slab true) tb ∧
      Runs (e.all p q) e.root tags tb F rest :=
  hv.toHasVec.kept (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl h rfl rfl htag

theorem Valid.live (hv : Valid e e.mem count a vs)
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

/-- Reads of `self.count` and `self.symbol_size`. -/
theorem load {i sub x : Nat} {ls : List LocalSlot} {ts : List TbTagVal}
    {st : StateTb} {ops : List Op} (hv : Valid e e.mem count a vs)
    (h : Runs (e.all p q) e.root e.names st.tbState frames
      (.access i 1 .read :: ops))
    (hi : i = 1 ∧ sub = 24 ∧ x = count ∨ i = 2 ∧ sub = 32 ∧ x = e.n)
    (hself : Trusted.MirSemantics.getElem? ls 1 =
      some (.immediate (some e.self)))
    (htag : (Trusted.MirSemantics.getElem? ts 1).getD .none =
      .ptrTag (some e.next)) (hmem : st.mem = e.mem) :
    ∃ tb', evalOperandToSlotTb Captured.body_0.locals ls ts st
        (.copy ⟨1, [.deref, .field i (.int .isize false)]⟩) =
          .ok (.int .isize false, some (usize x), .none, ls, ts,
            { st with tbState := tb' }) ∧
      Runs (e.all p q) e.root e.names tb' frames ops := by
  match i, sub, x, hi with
  | _, _, _, .inl ⟨rfl, rfl, rfl⟩ =>
    let ⟨tb', h1, hr⟩ := h.access rfl
    refine ⟨tb', load_field rfl hself htag rfl rfl (hmem ▸ hv.slab.toHeld)
      (hmem ▸ hv.storedCount.toHeld) (Nat.lt_of_le_of_lt (by omega) hv.offset)
      hv.plainCount ?_ rfl, hr⟩
    show (match miriPerformRangedAccess st.tbState e.aid e.next
        (e.off.toNat + 24) 8 .read .visitChildrenOfAccessed with
      | .ok tb' => (.ok { st with tbState := tb' } : Except FaultKind StateTb)
      | .err _ _ => .error .undefined) = _
    rw [show miriPerformRangedAccess st.tbState e.aid e.next (e.off.toNat + 24)
      8 .read .visitChildrenOfAccessed = .ok tb' from h1]
  | _, _, _, .inr ⟨rfl, rfl, rfl⟩ =>
    let ⟨tb', h1, hr⟩ := h.access rfl
    refine ⟨tb', load_field rfl hself htag rfl rfl (hmem ▸ hv.slab.toHeld)
      (hmem ▸ hv.storedSize.toHeld) hv.offset hv.plainSize ?_ rfl, hr⟩
    show (match miriPerformRangedAccess st.tbState e.aid e.next
        (e.off.toNat + 32) 8 .read .visitChildrenOfAccessed with
      | .ok tb' => (.ok { st with tbState := tb' } : Except FaultKind StateTb)
      | .err _ _ => .error .undefined) = _
    rw [show miriPerformRangedAccess st.tbState e.aid e.next (e.off.toNat + 32)
      8 .read .visitChildrenOfAccessed = .ok tb' from h1]

/-- `dest < self.count` -/
theorem bound_i (hv : Valid e e.mem count a vs) {ops : List Op}
    (h : Runs (e.all p q) e.root e.names tb frames
      (.access 7 0 .read :: .access 1 1 .read :: ops))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames ops →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 2 (e.names 1) 3 15 [0, 25, 26]
          [unit 23, bool 24 (decide (e.i < count))])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 15)
      (e.at_ tb 2 (e.names 1) 3 0 [0, 10, 11, 12] [unit 4,
        (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
        (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]) := by
  let ⟨tb0, hread, h⟩ := reads h rfl rfl
  refine set_number (k := 11) (s1 := e.at_ tb 2 (e.names 1) 3 11 [0, 24, 25]
    [unit 23]) (s2 := e.at_ tb0 2 (e.names 1) 3 12 [0, 24]
    [unit 23, int 25 e.i]) hv.number_i hread rfl ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  let l := e.locals [0, 24, 26] [unit 23, int 25 e.i]
  let ⟨tb1, h1, hr⟩ := load (ls := l.map (·.1)) (ts := l.map (·.2))
    (st := e.at_ tb0 2 (e.names 1) 3 13 [0, 24, 26] [unit 23, int 25 e.i]) hv h
    (.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl
  refine steps_and (k := 1) (s1 := e.at_ tb0 2 (e.names 1) 3 13 [0, 24, 26]
      [unit 23, int 25 e.i])
    (s2 := e.at_ tb1 2 (e.names 1) 3 14 [0, 24]
      [unit 23, int 25 e.i, int 26 count]) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h1 rfl) rfl
      (usize_valid hv.countLt) rfl rfl rfl) rfl) ?_
  exact step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
    (binary (fun h => nomatch h) rfl rfl (usize_lt hv.i hv.countLt)) rfl rfl
      rfl rfl rfl) rfl) (hk tb1 hr)

/-- `src < self.count` -/
theorem bound_j (hv : Valid e e.mem count a vs) {ops : List Op}
    (h : Runs (e.all p q) e.root e.names tb frames
      (.access 8 0 .read :: .access 1 1 .read :: ops))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames ops →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 2 (e.names 1) 4 12 [0, 32, 33]
          [unit 30, bool 31 (decide (e.j < count))])) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 13)
      (e.at_ tb 2 (e.names 1) 3 15 [0, 25, 26] [unit 23, bool 24 true]) := by
  let ⟨tb0, hread, h⟩ := reads h rfl rfl
  refine set_number (k := 9) (s1 := e.at_ tb 2 (e.names 1) 4 8 [0, 31, 32]
    [unit 30]) (s2 := e.at_ tb0 2 (e.names 1) 4 9 [0, 31]
    [unit 30, int 32 e.j]) hv.number_j hread rfl ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  let l := e.locals [0, 31, 33] [unit 30, int 32 e.j]
  let ⟨tb1, h1, hr⟩ := load (ls := l.map (·.1)) (ts := l.map (·.2))
    (st := e.at_ tb0 2 (e.names 1) 4 10 [0, 31, 33] [unit 30, int 32 e.j]) hv h
    (.inl ⟨rfl, rfl, rfl⟩) rfl rfl rfl
  refine steps_and (k := 1) (s1 := e.at_ tb0 2 (e.names 1) 4 10 [0, 31, 33]
      [unit 30, int 32 e.j])
    (s2 := e.at_ tb1 2 (e.names 1) 4 11 [0, 31]
      [unit 30, int 32 e.j, int 33 count]) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h1 rfl) rfl
      (usize_valid hv.countLt) rfl rfl rfl) rfl) ?_
  exact step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
    (binary (fun h => nomatch h) rfl rfl (usize_lt hv.j hv.countLt)) rfl rfl
      rfl rfl rfl) rfl) (hk tb1 hr)

/-- `dest == src`. The message of the panic has both, so it reads them again. -/
theorem equal (hv : Valid e e.mem count a vs)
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
  let s2 := e.at_ tb1 2 (e.names 1) 1 3 [0, 10] (l ++ [int 59 e.i])
  refine step (s' := s2) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h1 rfl)
    rfl (usize_valid hv.i) rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, r2⟩ := Locals.load_ref (src := 9) (ty := usizeTy)
    (tys := Captured.body_0.locals)
    (ls := (e.locals [0, 10] (l ++ [int 59 e.i])).map (·.1))
    (ts := (e.locals [0, 10] (l ++ [int 59 e.i])).map (·.2)) (st := s2)
    (lay := ⟨8, 3⟩) (aid := e.idJ) (off := 0) (tag' := .none) r1 rfl rfl rfl rfl
    rfl rfl rfl hv.number_j.stored rfl rfl
  refine step (s' := e.at_ tb2 2 (e.names 1) 1 4 [0, 10]
    (l ++ [int 59 e.i, int 60 e.j])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (use h2 rfl) rfl (usize_valid hv.j) rfl rfl rfl) rfl) ?_
  let ⟨hroot, hid⟩ := next_id e
  exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ r2 rfl hroot hid rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (hv.kept r2).1) habort

/-- Another assertion fails, and the function panics in block `b`. -/
theorem fails {b : Nat} (hv : Valid e e.mem count a vs)
    {unset : List Nat} {vals : Locals} {s : StateTb}
    (h : Runs (e.all p q) e.root e.names tb frames (.onlyOwn 0 1 :: rest))
    (habort : post (.aborted e.cm))
    (hs : evalStepTbWith prog {} 0 s =
      .step (e.at_ tb 2 (e.names 1) b 0 unset vals))
    (hb : b = 5 ∧ unset = [0, 24, 25, 26] ∧ vals = [unit 23] ∨
      b = 8 ∧ unset = [0, 31, 32, 33] ∧ vals = [unit 30]) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 1 + 1) s := by
  let ⟨hroot, hid⟩ := next_id e
  refine step hs ?_
  match b, unset, vals, hb with
  | _, _, _, .inl ⟨rfl, rfl, rfl⟩ =>
    exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ h rfl hroot hid rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (hv.kept h).1) habort
  | _, _, _, .inr ⟨rfl, rfl, rfl⟩ =>
    exact panics hv.toHasVec (Panic.aborts ⟨rfl, rfl, rfl⟩ h rfl hroot hid rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (hv.kept h).1) habort

/-- What the function computes from the fields of the slab. -/
noncomputable abbrev _root_.Slices.Env.sizes (e : Env) : Locals :=
  [int 37 e.n, int 38 (e.i * e.n), int 41 (e.j * e.n)]

/-- `dest * ss` and `src * ss` do not overflow. -/
theorem product {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : x * y < 2 ^ 64) :
    evalBinOp .mul (usize x) (usize y) = .ok (usize (x * y)) := by
  rw [usize_mul_wrapping hx hy, show Nat.mod _ _ = _ from Nat.mod_eq_of_lt h]

/-- From `let ss = self.symbol_size` to `let ptr = self.data.as_mut_ptr()`. -/
theorem mut_ptr (hv : Valid e e.mem count a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s)
    (hi : e.i * e.n < 2 ^ 64) (hj : e.j * e.n < 2 ^ 64)
    (h : Runs (e.all p q) e.root e.names tb frames (opsMutPtr rest))
    (hk : ∀ tb, Runs (e.all p q) e.root e.names tb frames rest →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 3 (e.names 3) 10 0 [0, 45]
          (e.sizes ++ [(44, .ptr e.buf, e.bufTag)]))) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 28)
      (e.at_ tb 2 (e.names 1) 4 12 [0, 32, 33] [unit 30, bool 31 true]) := by
  let l := e.locals [0, 37] []
  let ⟨tb1, h1, hr1⟩ := load (ls := l.map (·.1)) (ts := l.map (·.2))
    (st := e.at_ tb 2 (e.names 1) 7 6 [0, 37] []) hv h
    (.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl
  refine steps_and (k := 7) (s1 := e.at_ tb 2 (e.names 1) 7 6 [0, 37] [])
    (s2 := e.at_ tb1 2 (e.names 1) 7 7 [0] [int 37 e.n]) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h1 rfl) rfl
      (usize_valid hv.n) rfl rfl rfl) rfl) ?_
  let ⟨tb2, hread1, hr2⟩ := reads hr1 rfl rfl
  refine set_number (k := 2) (s1 := e.at_ tb1 2 (e.names 1) 7 9 [0, 38, 39]
    [int 37 e.n]) (s2 := e.at_ tb2 2 (e.names 1) 7 10 [0, 38]
    [int 37 e.n, int 39 e.i]) hv.number_i hread1 rfl ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ tb2 2 (e.names 1) 7 12 [0, 38]
    [int 37 e.n, int 39 e.i, int 40 e.n]) hv.n rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl
      rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ tb2 2 (e.names 1) 7 13 [0, 39, 40]
    [int 37 e.n, int 38 (e.i * e.n)]) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl (product hv.i hv.n hi)) rfl
      (usize_valid hi) rfl rfl rfl) rfl) ?_
  let ⟨tb3, hread2, hr3⟩ := reads hr2 rfl rfl
  refine set_number (k := 4) (s1 := e.at_ tb2 2 (e.names 1) 7 17 [0, 41, 42]
    [int 37 e.n, int 38 (e.i * e.n)]) (s2 := e.at_ tb3 2 (e.names 1) 7 18
    [0, 41] [int 37 e.n, int 38 (e.i * e.n), int 42 e.j]) hv.number_j hread2 rfl
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine set_int (k := 1) (s2 := e.at_ tb3 2 (e.names 1) 7 20 [0, 41]
    [int 37 e.n, int 38 (e.i * e.n), int 42 e.j, int 43 e.n]) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ tb3 2 (e.names 1) 7 21 [0, 42, 43] e.sizes)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl (product hv.j hv.n hj)) rfl
      (usize_valid hj) rfl rfl rfl) rfl) ?_
  let ⟨tb4, h4, hr4⟩ := reborrow
    (st := e.at_ tb3 2 (e.names 1) 7 25 [0, 44, 45] e.sizes)
    (req := .mut) (pt := .vec byte) (v := e.self) (vtables := [])
    (sff := []) hr3 rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    ⟨a, hv.slab.find, hv.slab.live, fun _ _ => hv.slab.writable⟩ rfl
  let s := e.at_ tb4 2 (e.names 2) 7 26 [0, 44]
    (e.sizes ++ [(45, e.self, e.tag 1)])
  refine steps_and (k := 4) (s2 := s) rfl (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_field rfl rfl rfl rfl rfl rfl rfl
      hv.slab UInt64.ofNat_toNat (hv.vec.valid .mut) h4)
      rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb5, h5, hr5⟩ := as_mut_ptr (tmeta := {}) (d := 44) (vtables := [])
    (st := s) (i := 3) (j := 4) (parent := 2) (new := 3) hr4 rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl hv.vec (hv.live hmore) rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl h5 rfl rfl rfl) rfl) (hk tb5 hr5)

/-- The first slice, which has the tag `t`. -/
theorem first (hv : Valid e e.mem count a vs)
    (hpart : Part e e.mem .mut (e.i * e.n))
    (hlt : e.i * e.n < 2 ^ 64) {x y : MiriTbState × Nat} {t : TbTagVal}
    (h : Reborrows e .mut (e.slice (e.i * e.n)) e.bufTag t x y)
    (hk : execOutcomeStateTb prog {} post (fun _ => False) n
      (e.at_ y.1 3 y.2 12 0 [0, 47, 50]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag),
          (46, e.slice (e.i * e.n), t)]))) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 13)
      (e.at_ x.1 3 x.2 10 0 [0, 45]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag)])) := by
  let l := e.sizes ++ [(44, .ptr e.buf, e.bufTag)]
  refine set_int (k := 6) (s2 := e.at_ x.1 3 x.2 10 7 [0, 46, 47]
    (l ++ [(48, .ptr e.buf, e.bufTag), int 49 (e.i * e.n)])) hlt rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ x.1 3 x.2 11 0 [0, 46, 48, 49]
    (l ++ [(47, .ptr (e.ptr (e.i * e.n)), e.bufTag)])) (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ptr_add hlt hpart.ptr) rfl rfl rfl) rfl) ?_
  refine set_int (k := 3) (s2 := e.at_ x.1 3 x.2 11 4 [0, 46]
    (l ++ [(47, .ptr (e.ptr (e.i * e.n)), e.bufTag), int 50 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  exact step (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (from_raw_parts (req := .mut) hv.n rfl rfl rfl hpart.valid
        (h _ rfl rfl rfl)) rfl rfl rfl) rfl) hk

/-- The second slice, which has the tag `t`. -/
theorem second (hv : Valid e e.mem count a vs)
    (hpart : Part e e.mem .shared (e.j * e.n))
    (hlt : e.j * e.n < 2 ^ 64) {x y : MiriTbState × Nat} {t1 t : TbTagVal}
    (h : Reborrows e .shared (e.slice (e.j * e.n)) e.bufTag t x y)
    (hk : execOutcomeStateTb prog {} post (fun _ => False) n
      (e.at_ y.1 3 y.2 14 0 [0, 52, 56]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag), (46, e.slice (e.i * e.n), t1),
          (51, e.slice (e.j * e.n), t)]))) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 17)
      (e.at_ x.1 3 x.2 12 0 [0, 47, 50]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag),
          (46, e.slice (e.i * e.n), t1)])) := by
  let l := e.sizes ++ [(44, .ptr e.buf, e.bufTag),
    (46, e.slice (e.i * e.n), t1)]
  refine set_int (k := 8) (s2 := e.at_ x.1 3 x.2 12 9 [0, 51, 52, 53]
    (l ++ [(54, .ptr e.buf, e.bufTag), int 55 (e.j * e.n)])) hlt rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine step (s' := e.at_ x.1 3 x.2 13 0 [0, 51, 52, 54, 55]
    (l ++ [(53, .ptr (e.ptr (e.j * e.n)), e.bufTag)])) (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ptr_add hlt hpart.ptr) rfl rfl rfl) rfl) ?_
  refine set_int (k := 5) (s2 := e.at_ x.1 3 x.2 13 6 [0, 51]
    (l ++ [(52, .ptr (e.ptr (e.j * e.n)), e.bufTag), int 56 e.n])) hv.n rfl
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  exact step (Eq.trans
    (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (from_raw_parts (req := .shared) hv.n rfl rfl rfl hpart.valid
        (h _ rfl rfl rfl)) rfl rfl rfl) rfl) hk

/-- The return of the pair. -/
theorem returns (hlast : HasVec e e.last a)
    (hpart1 : Part e e.mem .mut (e.i * e.n))
    (hpart2 : Part e e.mem .shared (e.j * e.n)) (hret : Returnable e slab)
    {u w x y z v : MiriTbState × Nat} {tb : MiriTbState}
    {t1 t2 t3 t4 t5 t6 t7 t8 : TbTagVal}
    (h3 : Reborrows e .mut (e.slice (e.i * e.n)) t1 t3 u w)
    (h4 : Reborrows e .shared (e.slice (e.j * e.n)) t2 t4 w x)
    (h5 : Reborrows e .mut (e.slice (e.i * e.n)) t3 t5 x y)
    (h6 : Reborrows e .shared (e.slice (e.j * e.n)) t4 t6 y z)
    (hexit : Exits e z.1 tb) {z' : MiriTbState × Nat}
    (h7 : Reborrows e .mut (e.slice (e.i * e.n)) t5 t7 (tb, z.2) z' none e.last)
    (h8 : Reborrows e .shared (e.slice (e.j * e.n)) t6 t8 z' v none e.last)
    (h9 : Uses e tb (e.i * e.n) t5 .write)
    (h10 : Uses e tb (e.j * e.n) t6 .read)
    (hkept : Kept e (e.started slab true) tb)
    (hk : post (.returned ⟨e.pair, e.cm⟩)) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 16)
      (e.at_ u.1 3 u.2 14 0 [0, 52, 56]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag), (46, e.slice (e.i * e.n), t1),
          (51, e.slice (e.j * e.n), t2)])) := by
  let l := e.sizes ++ [(44, .ptr e.buf, e.bufTag),
    (46, e.slice (e.i * e.n), t1), (51, e.slice (e.j * e.n), t2)]
  refine steps_and (k := 3) (s1 := e.at_ u.1 3 u.2 14 3 [0, 57] l)
    (s2 := e.at_ w.1 3 w.2 14 4 [0] (l ++ [(57, e.slice (e.i * e.n), t3)])) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl rfl
      hpart1.valid (h3 _ rfl rfl rfl)) rfl rfl rfl rfl rfl) rfl) ?_
  refine steps_and (k := 1) (s1 := e.at_ w.1 3 w.2 14 5 [0, 58]
      (l ++ [(57, e.slice (e.i * e.n), t3)]))
    (s2 := e.at_ x.1 3 x.2 14 6 [0] (l ++ [(57, e.slice (e.i * e.n), t3),
      (58, e.slice (e.j * e.n), t4)])) rfl
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref
      (v := e.slice (e.j * e.n)) rfl rfl rfl rfl hpart2.valid
      (h4 _ rfl rfl rfl)) rfl rfl rfl rfl rfl) rfl) ?_
  refine step (s' := e.at_ z.1 3 z.2 14 7 [57, 58]
    ((0, e.pair, .seq [t5, t6]) :: l)) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (pair_of_refs
        (st' := e.at_ x.1 3 x.2 14 6 [0] (l ++ [(57, e.slice (e.i * e.n), t3),
          (58, e.slice (e.j * e.n), t4)]))
        (v1 := e.slice (e.i * e.n)) (v2 := e.slice (e.j * e.n)) rfl rfl
        hpart1.valid hpart2.valid rfl rfl (reborrow_pair (h5 _ rfl rfl rfl)
          (h6 _ rfl rfl rfl))) rfl rfl rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ z.1 3 z.2 14 15 [] [(0, e.pair, .seq [t5, t6])]) 8
    rfl ?_
  let s := e.at_ z.1 3 z.2 14 15 [] [(0, e.pair, .seq [t5, t6])]
  have hafter : extractReturnMemoryV2 e.cm e.last
      ((e.locals [] [(0, e.pair, .seq [t5, t6])]).map (·.1)) = e.cm :=
    hlast.returned (.head _) (.tail _ (.head _))
  have hsafe : tbCallerSafe [] { s with tbState := tb, mem := e.last }
      (some (pairTy, e.pair, .seq [t5, t6])) e.cm = true :=
    caller_safe (hkept _ rfl rfl fun _ _ h => h) (args_valid rfl rfl hret.args)
      (hret.places _ _ _ _ rfl rfl rfl rfl h9 h10) rfl
      (hret.handles _ _ _ rfl rfl rfl rfl)
  have h := return_ (p := prog) (progMeta := {}) (s := s) (st1 := s)
    (body := Captured.body_0) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (hexit s _ _ _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    hret.rodata hret.stay hret.now.valid hret.now.disjoint (owns_nothing e _)
    (reborrow_pair (h7 _ rfl rfl rfl) (h8 _ rfl rfl rfl))
    ((congrArg (tbCallerSafe _ _ _) hafter).trans hsafe)
  refine done h ?_
  exact (congrArg (fun cm => post (.returned ⟨e.pair, cm⟩)) hafter).mpr hk

end Body

/-! ## Entry -/

/-- What a valid entry has. -/
theorem entry {q : Query} (h : ValidEntryArgsTb Captured.body_0 q)
    (hplain : Spec.plainIntegers q) (hpointer : Spec.plainPointer q) :
    ∃ aid off block start cap len count n i j a vs,
      q.args = [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] ∧
      ∀ roots memTags next, Valid ⟨q.callerMem, roots, memTags, aid, off, block,
        start, cap, len, n, i, j, next⟩ (entryMemoryWithCaller q.callerMem)
          count a vs := by
  let ⟨args, cm⟩ := q
  let ⟨hmem, hargs, hrefs, _⟩ := h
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
  have hbounds : off.toNat + 40 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hs.bounds
  have hlength : a.bytes.length < 2 ^ 64 :=
    allocIdsValid_bytes_lt hmem (findAllocation_mem hs.find)
  have hoffset : off.toNat + 32 < 2 ^ 64 := by omega
  let ⟨_, _, hself, hplain⟩ := hplain
  cases hself
  have plain := fun off h => hplain off h aid a rfl hs.find
  let ⟨block, start, cap, len, others, hvs, hvec⟩ := vec_field hs ho rfl
    (by decide)
    ⟨rfl, rfl⟩ rfl rfl rfl (plain 0 (.head _)) (plain 16 (.tail _ (.head _)))
  have hroom := Handles.vec_has_room hpointer
    (by rw [hvs] at hs; exact hs) rfl rfl rfl
  let ⟨w1, hw1, hcount⟩ := hs.field (i := 1) (sub := 24) (flay := ⟨8, 3⟩) rfl
    rfl rfl (by decide) rfl rfl
  let ⟨w2, hw2, hsize⟩ := hs.field (i := 2) (sub := 32) (flay := ⟨8, 3⟩) rfl rfl
    rfl (by decide) rfl rfl
  let ⟨count, hc, hec⟩ := usize_of_stored hcount
  let ⟨n, hn, hen⟩ := usize_of_stored hsize
  subst hec hen
  have hfields : vs = [.vec ⟨block, start, .isize⟩ cap len, usize count,
      usize n] := by
    have hlength := hs.fields_length
    subst hvs
    match others, hlength, hw1, hw2 with
    | [_, _], _, hw1, hw2 => cases hw1; cases hw2; rfl
  exact ⟨aid, off, block, start, cap, len, count, n, i, j, a, vs, rfl,
    fun _ _ _ => ⟨⟨hmem, .refl _ (canonicalMem_entryMemoryWithCaller hmem),
      hs.find, hvec, hroom, hi, hj, hn⟩, hs, hfields, hc, hcount,
      plain 24 (.tail _ (.tail _ (.head _))), hsize,
      plain 32 (.tail _ (.tail _ (.tail _ (.head _)))), hoffset⟩⟩

/-- At entry, the pointer to the buffer has the root tag of the buffer. -/
theorem tag_of_buffer {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) (hs : Starting e slab) {b : AllocId}
    {c : Allocation} (hb : e.block = some b)
    (hc : findAllocation b e.given.allocations = some c) :
    e.bufTag = .ptrTag (some (e.root b)) :=
  buffer_tag hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl hb hc

theorem Valid.unused {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) (hs : Starting e Proof.slab) : Unused e :=
  Slices.unused hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl

/-- What the caller gets is sound. -/
theorem caller_gets {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) (hs : Starting e slab)
    (hq : ValidEntryArgsTb Captured.body_0 e.query) (hf : Fits e) :
    Returnable e slab :=
  returnable hv.toHasVec hs (by
    have h := hv.slab
    rw [hv.fields] at h
    exact h) rfl rfl hq.2.2.1 hq.2.2.2.2 ⟨rfl, rfl⟩ hf

/-! ## The run -/

/-- The start of the function, the reborrow of `self`, and `assert_ne!`. -/
abbrev entryOps (rest : List Op) : List Op :=
  .enter 1 :: .reborrow 0 0 1 (kindOf .mut) (some 1) true :: assertOps 7 rest

/-- The locals at the start of the function. -/
noncomputable abbrev _root_.Slices.Env.args₀ (e : Env) : List Slot :=
  (List.range 61).map (slot [13, 15, 27, 28, 34, 35, 59, 60, 0]
    ((1, e.self, .ptrTag (some e.next)) :: int 2 e.i :: int 3 e.j ::
      [14, 16, 17, 18, 19, 20, 21, 22, 29, 36].map unit))

/-- The function at its start. -/
noncomputable abbrev _root_.Slices.Env.before (e : Env) (tb : MiriTbState) :
    StateTb :=
  during e (e.started slab true) e.given e.roots tb (e.next + 1) 0 0 e.args₀

section Run

variable {e : Env} {count : Nat} {a : Allocation} {vs : List Val} {p q : Span}
  {rest : List Op} {post : TerminalOut → Prop} {n : Nat}

theorem enters (hq : ValidEntryArgsTb Captured.body_0 e.query)
    (hv : Valid e e.given count a vs) (hs : Starting e slab)
    (hspans : ∀ s, s ∈ [p, q] → ∃ a, findAllocation s.aid e.given.allocations =
      some a ∧ s.off + s.size ≤ a.bytes.length)
    (hrun : ∀ s, s ∈ e.spans p q → ∀ x, run (inAlloc s.aid (e.spans p q))
      (withByte s.aid x (e.spans p q)) (entryOps rest) [] rootTree
        rootEntries = true) :
    ∃ tb, initStateTbWith prog {} e.query = .ok (e.before tb) ∧
      Runs (e.spans p q) (rootOf e.first) (fun i => e.next + i) tb frames
        (assertOps 7 rest) := by
  have hbounds : e.off.toNat + 40 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hv.slab.bounds
  have hself : ∀ off size, off + size ≤ e.off.toNat + 40 →
      ∃ a, findAllocation e.aid e.given.allocations = some a ∧
        off + size ≤ a.bytes.length := fun _ _ h =>
    ⟨a, hv.slab.find, Nat.le_trans h hbounds⟩
  have hstart : Runs (e.spans p q) (rootOf e.first) (fun i => e.next + i)
      e.first.tbState [] (entryOps rest) := by
    rw [hs.next]
    refine Entry.start hv.memory (fun s hs => ?_) hrun
    match s, hs with
    | _, .head _ => exact hself _ _ (Nat.le_refl _)
    | _, .tail _ (.head _) =>
      exact hself _ _ (Nat.add_le_add_left (by decide : 32 ≤ 40) _)
    | _, .tail _ (.tail _ (.head _)) => exact hself _ _ (Nat.le_refl _)
    | _, .tail _ (.tail _ (.tail _ (.head _)))
    | _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) =>
      exact hself _ _ (Nat.add_le_add_left (by decide : 24 ≤ 40) _)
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
  refine (Entry.init (p := prog) (progMeta := {}) (q := e.query)
    (body := Captured.body_0) (st := entry 1 tb2)
    (tags := [.ptrTag (some e.next), .none, .none]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq
      h1 ?_).trans rfl
  have htag : tbStampValFromRoots e.first.allocRootTags e.self =
      .ptrTag (some (rootOf e.first e.aid)) :=
    congrArg TbTagVal.ptrTag (root_tag hv.slab.find)
  show tbRetagParamsLoop {} { frames := [], nextFrameId := 2
                              nextTag := e.first.nextTag, tbState := tb1
                              memTags := tbSeedEntryMemTags
                                e.first.allocRootTags e.given
                                [.ref .mut slab, usizeTy, usizeTy]
                                e.query.args []
                              allocRootTags := e.first.allocRootTags
                              callerMem := e.cm, mem := e.given } (some 1) 1
    [.ref .mut slab, usizeTy, usizeTy] e.query.args
    [tbStampValFromRoots e.first.allocRootTags e.self, .none, .none] [] = _
  rw [htag, ← hs.next, ← hs.memTags, ← hs.roots]
  exact retag h2 rfl

/-- `assert_ne!(dest, src)`, which goes on at block 1 or 3. -/
theorem asserted (hv : Valid e e.given count a vs) (hs : Starting e slab)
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
        (e.at_ tb 2 (e.names 1) (if e.i = e.j then 1 else 3) 0 [0, 10, 11, 12]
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
  exact assert_ne (p := prog) (b := Captured.body_0) (target := 3) (e := e)
    (more := e.args₀.drop 13) hcan hv.i hv.j hrootI hrootJ hclearI hclearJ rfl h
    hrunI hrunJ hk

/-- The function after `assert_ne!(dest, src)`, up to `as_mut_ptr`. It aborts if
an assertion fails. -/
theorem to_ptr (hv : Valid e e.mem count a vs)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s) {tb : MiriTbState}
    (hne : e.i ≠ e.j)
    (h : Runs (e.all p q) e.root
      (Prune.skip 2 1 (Prune.skip 1 1 fun i => e.next + i)) tb frames
        (script rest))
    (hfits : Good e count → Fits e)
    (habort : ¬ Good e count → post (.aborted e.cm))
    (hk : Good e count → ∀ tb, Runs (e.all p q) e.root e.names tb frames rest →
      execOutcomeStateTb prog {} post (fun _ => False) n
        (e.at_ tb 3 (e.names 3) 10 0 [0, 45]
          (e.sizes ++ [(44, .ptr e.buf, e.bufTag)]))) :
    execOutcomeStateTb prog {} post (fun _ => False) (n + 28 + 13 + 15)
      (e.at_ tb 2 (e.names 1) 3 0 [0, 10, 11, 12] [unit 4,
        (5, .tuple [e.refI, e.refJ], .seq [e.newTag 5, e.newTag 6]),
        (8, e.refI, e.newTag 7), (9, e.refJ, e.newTag 8)]) := by
  have h := h.forget (tags' := e.names) fun
    | 0 => rfl
    | _ + 1 => rfl
  refine bound_i hv h fun tb h => ?_
  cases Nat.lt_or_ge e.i count with
  | inr hge =>
    have hge := Nat.not_lt_of_ge hge
    rw [decide_eq_false hge]
    exact fails hv h (habort fun hg => hge hg.2.1) rfl (.inl ⟨rfl, rfl, rfl⟩)
  | inl hi =>
    rw [decide_eq_true hi]
    refine bound_j hv (hv.kept h).2 fun tb h => ?_
    cases Nat.lt_or_ge e.j count with
    | inr hge =>
      have hge := Nat.not_lt_of_ge hge
      rw [decide_eq_false hge]
      exact fails hv h (habort fun hg => hge hg.2.2) rfl (.inr ⟨rfl, rfl, rfl⟩)
    | inl hj =>
      rw [decide_eq_true hj]
      have hg : Good e count := ⟨hne, hi, hj⟩
      let ⟨_, h1, h2⟩ := hfits hg
      have hlen : e.len.toNat < 2 ^ 64 := e.len.toBitVec.isLt
      exact mut_ptr hv hmore (by omega) (by omega) (hv.kept h).2 (hk hg)

/-- The reborrows of the slices, from `x`, and the end of the function. -/
structure Chain (e : Env) (x : MiriTbState × Nat) : Prop where
  run : ∃ (y1 y2 y3 y4 y5 y6 y7 y8 : MiriTbState × Nat)
      (tb : MiriTbState) (t1 t2 t3 t4 t5 t6 t7 t8 : TbTagVal),
    Reborrows e .mut (e.slice (e.i * e.n)) e.bufTag t1 x y1 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) e.bufTag t2 y1 y2 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t1 t3 y2 y3 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t2 t4 y3 y4 ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t3 t5 y4 y5 ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t4 t6 y5 y6 ∧
    Exits e y6.1 tb ∧
    Reborrows e .mut (e.slice (e.i * e.n)) t5 t7 (tb, y6.2) y7 none e.last ∧
    Reborrows e .shared (e.slice (e.j * e.n)) t6 t8 y7 y8 none e.last ∧
    Uses e tb (e.i * e.n) t5 .write ∧ Uses e tb (e.j * e.n) t6 .read ∧
    Kept e (e.started slab true) tb

/-- What the function does to the borrow trees from there if the slices are
empty. -/
abbrev emptyOps : List Op :=
  [.exit 1, .access 7 0 .write, .access 8 0 .write, .onlyOwn 0 1]

theorem chain_empty (hv : Valid e e.mem count a vs) (hunused : Unused e)
    (hmore : ∀ s, s ∈ [p, q] → Live e.mem .shared s) (hb : e.block = none)
    {tb : MiriTbState} {nt : Nat}
    (h : Runs (e.all p q) e.root e.names tb frames emptyOps) :
    Chain e (tb, nt) :=
  let ⟨_, hexit, r1⟩ := exit (m := e.mem) h rfl rfl (hv.live hmore)
  let ⟨tb1, hexit, r1⟩ := exits hv.toHasVec hunused hexit r1 rfl rfl rfl rfl
  have h {req k tag x prot m} := empty_reborrow (e := e) (req := req) (k := k)
    (tag := tag) (x := x) (prot := prot) (m := m) hb
  ⟨⟨_, _, _, _, _, _, _, _, tb1, _, _, _, _, _, _, _, _, h, h, h, h, h, h,
    hexit, h, h, empty_uses hb, empty_uses hb, (hv.kept r1).1⟩⟩

/-- What the function does to the slices. Ranges 5 and 6 are the first and the
second slice. -/
abbrev sliceOps : List Op := [
  .reborrow 5 0 4 (kindOf .mut) none false,
  .reborrow 6 0 5 (kindOf .shared) none false,
  .reborrow 5 4 6 (kindOf .mut) none false,
  .reborrow 6 5 7 (kindOf .shared) none false,
  .reborrow 5 6 8 (kindOf .mut) none false,
  .reborrow 6 7 9 (kindOf .shared) none false,
  .exit 1,
  .access 7 0 .write,
  .access 8 0 .write,
  .onlyOwn 0 1,
  -- The caller can use the slices.
  also [] [.access 5 8 .write],
  also [] [.access 6 9 .read],
  .reborrow 5 8 10 (kindOf .mut) none false,
  .reborrow 6 9 11 (kindOf .shared) none false]

/-- Reborrows of slices of the buffer `b`. -/
theorem chain_buffer (hv : Valid e e.mem count a vs) (hlast : HasVec e e.last a)
    (hunused : Unused e) (hf : Fits e) {b : AllocId} (hb : e.block = some b)
    (htag : e.bufTag = .ptrTag (some (e.root b)))
    {tb : MiriTbState}
    (h : Runs (e.all (e.part₁ b) (e.part₂ b)) e.root e.names tb frames
      sliceOps) : Chain e (tb, e.names 3) := by
  have hin := in_buffer hv.toHasVec hf hb
  have hin' := in_buffer hlast hf hb
  let ⟨tb1, h1, r1⟩ :=
    slice_reborrow hb h rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb2, h2, r2⟩ :=
    slice_reborrow hb r1 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨tb3, h3, r3⟩ :=
    slice_reborrow hb r2 rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb4, h4, r4⟩ :=
    slice_reborrow hb r3 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨tb5, h5, r5⟩ :=
    slice_reborrow hb r4 rfl rfl rfl hin.bound₁ hv.n hin.first
  let ⟨tb6, h6, r6⟩ :=
    slice_reborrow hb r5 rfl rfl rfl hin.bound₂ hv.n hin.second
  let ⟨_, h7, r7⟩ := exit (m := e.mem) r6 rfl rfl (hv.live hin.live)
  let ⟨tb7, h7, r7⟩ := exits hv.toHasVec hunused h7 r7 rfl rfl rfl rfl
  let ⟨hkept, r7⟩ := hv.kept r7
  let ⟨use1, r7⟩ := Runs.also r7
  let ⟨use2, r7⟩ := Runs.also r7
  let ⟨tb8, h8, r8⟩ :=
    slice_reborrow hb r7 rfl rfl rfl hin.bound₁ hv.n hin'.first
  let ⟨tb9, h9, _⟩ :=
    slice_reborrow hb r8 rfl rfl rfl hin.bound₂ hv.n hin'.second
  exact ⟨⟨(tb1, _), (tb2, _), (tb3, _), (tb4, _), (tb5, _), (tb6, _), (tb8, _),
    (tb9, _), tb7, _, _, _, _, _, _, _, _, htag ▸ h1, htag ▸ h2, h3, h4, h5, h6,
    h7, h8, h9, slice_uses hb use1 rfl rfl, slice_uses hb use2 rfl rfl,
    hkept⟩⟩

/-- The function after `as_mut_ptr`. -/
theorem to_end (hv : Valid e e.mem count a vs) (hlast : HasVec e e.last a)
    (hf : Fits e) (hret : Returnable e slab) {x : MiriTbState × Nat}
    (hchain : Chain e x)
    (hk : post (.returned ⟨e.pair, e.cm⟩)) :
    execOutcomeStateTb prog {} post (fun _ => False) (0 + 16 + 17 + 13)
      (e.at_ x.1 3 x.2 10 0 [0, 45]
        (e.sizes ++ [(44, .ptr e.buf, e.bufTag)])) := by
  let ⟨y1, y2, y3, y4, y5, y6, y7, y8, tb, t1, t2, t3, t4, t5, t6, t7, t8, h1,
    h2, h3, h4, h5, h6, hexit, h7, h8, use1, use2, hkept⟩ := hchain.run
  have hlen : e.len.toNat < 2 ^ 64 := e.len.toBitVec.isLt
  have hi := hv.part .mut hf.2.1
  have hj := hv.part .shared hf.2.2
  have hi' := hf.2.1
  have hj' := hf.2.2
  refine first hv hi (by omega) h1 ?_
  refine second hv hj (by omega) h2 ?_
  exact returns hlast hi hj hret h3 h4 h5 h6 hexit h7 h8 use1 use2 hkept hk

end Run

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

/-- Nor for a byte elsewhere. -/
theorem elsewhere_runs : run (.replicate 7 false) (.replicate 7 false)
    (entryOps (script sliceOps)) [] rootTree rootEntries = true := by
  decide +kernel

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
  | false, false, _, _, _, _, _, _, _, _, _, _ => elsewhere_runs
  | true, true, _, _, _, _, _, _, _, h, _, _ => nomatch h

/-- That of a run that does not reach the slices, or has empty ones. -/
theorem short_runs : ∀ here in₁ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    Nested in₁ in₂ in₃ in₄ in₅ →
    run [here, here, here, here, here, here, here]
      [here && in₁, here && in₂, here && in₃, here && in₄, here && in₅,
        here && in₆, here && in₇]
      (entryOps (script emptyOps)) [] rootTree rootEntries = true := by
  decide +kernel

theorem panic_runs : ∀ here in₁ in₂ in₃ in₄ in₅ in₆ in₇ : Bool,
    run [here, here, here, here, here, here, here]
      [here && in₁, here && in₂, here && in₃, here && in₄, here && in₅,
        here && in₆, here && in₇]
      (entryOps panicOps) [] rootTree rootEntries = true := by
  decide +kernel

/-- The rest of these scripts also runs for the allocation of `dest`, from the
time that it exists. -/
theorem i_runs : ∀ ops, ops ∈ [script sliceOps, script emptyOps, panicOps] →
    ∀ b, run (.replicate 7 false ++ [true]) (.replicate 7 false ++ [b])
      ((assertOps 7 ops).drop 1) frames rootTree rootEntries = true
  | _, .head _ => by decide +kernel
  | _, .tail _ (.head _) => by decide +kernel
  | _, .tail _ (.tail _ (.head _)) => by decide +kernel

/-- And for that of `src`. -/
theorem j_runs : ∀ ops, ops ∈ [script sliceOps, script emptyOps, panicOps] →
    ∀ b, run (.replicate 8 false ++ [true]) (.replicate 8 false ++ [b])
      ((assertOps 7 ops).drop 4) frames rootTree rootEntries = true
  | _, .head _ => by decide +kernel
  | _, .tail _ (.head _) => by decide +kernel
  | _, .tail _ (.tail _ (.head _)) => by decide +kernel

/-! ## The outcome -/

instance (e : Env) (count : Nat) : Decidable (Good e count) := by
  unfold Good
  infer_instance

/-- The function returns the two slices if the assertions hold, and aborts if
not. -/
def Outcome (e : Env) (count : Nat) (out : TerminalOut) : Prop :=
  Good e count ∧ out = .returned ⟨e.pair, e.cm⟩ ∨
    ¬ Good e count ∧ out = .aborted e.cm

/-- `prog` runs to the outcome from the entry `e`. -/
def Runs (e : Env) (count : Nat) : Prop :=
  ∃ s fuel, initStateTbWith prog {} e.query = .ok s ∧
    execOutcomeStateTb prog {} (Outcome e count) (fun _ => False) fuel s

section Cases

variable {e : Env} {count : Nat} {a : Allocation} {vs : List Val}

/-- No bytes, at `self`. -/
noncomputable abbrev _root_.Slices.Env.nothing (e : Env) : Span :=
  ⟨e.aid, e.off.toNat, 0⟩

theorem nothing_live (hv : Valid e e.mem count a vs) :
    ∀ s, s ∈ [e.nothing, e.nothing] → Live e.mem .shared s
  | _, .head _ | _, .tail _ (.head _) =>
    ⟨a, hv.slab.find, hv.slab.live, fun h => nomatch h⟩

theorem nothing_exists (hv : Valid e e.given count a vs) :
    ∀ s, s ∈ [e.nothing, e.nothing] →
      ∃ a, findAllocation s.aid e.given.allocations = some a ∧
        s.off + s.size ≤ a.bytes.length
  | _, .head _ | _, .tail _ (.head _) => ⟨a, hv.slab.find, Nat.le_trans
      (Nat.add_le_add_left (Nat.zero_le 40) _)
      (Nat.le_of_ble_eq_true hv.slab.bounds)⟩

/-- The run that panics because `dest == src`. -/
theorem runs_equal (hq : ValidEntryArgsTb Captured.body_0 e.query)
    (hv : Valid e e.given count a vs) (hs : Starting e slab) (h : e.i = e.j) :
    Runs e count := by
  let ⟨tb, hinit, hrun⟩ := enters (rest := panicOps) hq hv hs
    (nothing_exists hv) fun s _ x => panic_runs _ _ _ _ _ _ _ _
  refine ⟨_, _, hinit, asserted (n := 0 + 1 + 1 + 1 + 2) hv hs hrun
    (i_runs _ (.tail _ (.tail _ (.head _))))
    (j_runs _ (.tail _ (.tail _ (.head _)))) fun tb h' => ?_⟩
  rw [ite_eq_left h]
  exact equal hv.later h' (.inr ⟨fun hg => hg.1 h, rfl⟩)

/-- The runs that abort later, or that return slices without a buffer. -/
theorem runs_without_buffer (hq : ValidEntryArgsTb Captured.body_0 e.query)
    (hv : Valid e e.given count a vs) (hs : Starting e slab) (hne : e.i ≠ e.j)
    (hfits : Good e count → Fits e) (hret : Fits e → Returnable e slab)
    (hnone : Good e count → e.block = none) : Runs e count := by
  let ⟨tb, hinit, hrun⟩ := enters (rest := script emptyOps) hq hv hs
    (nothing_exists hv) fun s _ x => short_runs _ _ _ _ _ _ _ _
      (inside_self (fields := [(24, 8), (32, 8), (0, 24), (8, 16)]) rfl)
  refine ⟨_, _, hinit, asserted (n := 0 + 16 + 17 + 13 + 28 + 13 + 15) hv hs
    hrun (i_runs _ (.tail _ (.head _))) (j_runs _ (.tail _ (.head _)))
      fun tb h => ?_⟩
  rw [ite_eq_right hne]
  refine to_ptr (n := 0 + 16 + 17 + 13) hv.later (nothing_live hv.later) hne h
    hfits (fun hg => .inr ⟨hg, rfl⟩) fun hg tb h => ?_
  exact to_end (x := (tb, e.names 3)) hv.later hv.last (hfits hg)
    (hret (hfits hg)) (chain_empty hv.later (hv.unused hs)
      (nothing_live hv.later) (hnone hg) h) (.inl ⟨hg, rfl⟩)

/-- The runs that return slices of the buffer `b`. -/
theorem runs_with_buffer (hq : ValidEntryArgsTb Captured.body_0 e.query)
    (hv : Valid e e.given count a vs) (hs : Starting e slab)
    (hfits : Good e count → Fits e) (hret : Fits e → Returnable e slab)
    {b : AllocId} (hb : e.block = some b) (hg : Good e count) :
    Runs e count := by
  have hin := in_buffer hv.later.toHasVec (hfits hg) hb
  let ⟨c, hc, hbounds⟩ := (in_buffer hv.toHasVec (hfits hg) hb).exists_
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
      cases hapart) ((hfits hg).apart_bytes _ _)
        (inside_self (fields := [(24, 8), (32, 8), (0, 24), (8, 16)]) rfl)
  refine ⟨_, _, hinit, asserted (n := 0 + 16 + 17 + 13 + 28 + 13 + 15) hv hs
    hrun (i_runs _ (.head _)) (j_runs _ (.head _)) fun tb h => ?_⟩
  rw [ite_eq_right hg.1]
  refine to_ptr (n := 0 + 16 + 17 + 13) hv.later hin.live hg.1 h hfits
    (fun hg => .inr ⟨hg, rfl⟩) fun hg tb h => ?_
  exact to_end (x := (tb, e.names 3)) hv.later hv.last (hfits hg)
    (hret (hfits hg)) (chain_buffer hv.later hv.last (hv.unused hs) (hfits hg)
      hb (tag_of_buffer hv hs hb hc) h) (.inl ⟨hg, rfl⟩)

theorem runs (hq : ValidEntryArgsTb Captured.body_0 e.query)
    (hv : Valid e e.given count a vs) (hs : Starting e slab)
    (hfits : Good e count → Fits e) (hret : Fits e → Returnable e slab) :
    Runs e count := by
  cases Nat.decEq e.i e.j with
  | isTrue h => exact runs_equal hq hv hs h
  | isFalse hne =>
    cases hb : e.block with
    | none => exact runs_without_buffer hq hv hs hne hfits hret fun _ => hb
    | some b =>
      cases (inferInstance : Decidable (Good e count)) with
      | isFalse hg =>
        exact runs_without_buffer hq hv hs hne hfits hret fun h => absurd h hg
      | isTrue hg => exact runs_with_buffer hq hv hs hfits hret hb hg

theorem called (hv : Valid e e.given count a vs) :
    Spec.Called e.query ⟨some e.aid, e.off, .isize⟩ e.buf e.len.toNat count e.n
      e.i e.j := by
  have h := hv.slab.load
  rw [hv.fields] at h
  exact ⟨rfl, hv.i, hv.j, e.aid, e.cap, e.len, rfl, rfl, hv.countLt, hv.n, h⟩

end Cases

/-- Every valid entry with the invariant is one of the runs above. -/
theorem every_entry {q : Query} (hq : ValidEntryArgsTb Captured.body_0 q)
    (hsafe : Spec.plainIntegers q ∧ Spec.plainPointer q ∧ Spec.invariant q) :
    ∃ e count a vs, q = e.query ∧ Valid e e.given count a vs ∧
      (Good e count → Fits e) ∧ (Fits e → Returnable e slab) ∧
        Runs e count := by
  let ⟨hplain, hpointer, hinv⟩ := hsafe
  let ⟨aid, off, block, start, cap, len, count, n, i, j, a, vs, hargs, hv⟩ :=
    entry hq hplain hpointer
  let ⟨args, cm⟩ := q
  have hargs : args = [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] := hargs
  subst hargs
  let st := allocated cm (entryMemoryWithCaller cm)
  have hv := hv st.allocRootTags (tbSeedEntryMemTags st.allocRootTags
    (entryMemoryWithCaller cm) [.ref .mut slab, usizeTy, usizeTy]
    [.ptr ⟨some aid, off, .isize⟩, usize i, usize j] []) st.nextTag
  have hfits := fun hg => Good.fits hg (hinv _ _ _ _ _ _ _ (called hv))
  have hret := caller_gets hv ⟨rfl, rfl, rfl⟩ hq
  exact ⟨_, count, a, vs, rfl, hv, hfits, hret,
    runs hq hv ⟨rfl, rfl, rfl⟩ hfits hret⟩

/-! ## The specification -/

theorem paired {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) (hf : Fits e) :
    Spec.paired e.query e.pair e.cm :=
  ⟨_, _, _, _, _, _, _, _, _, called hv, hf.apart, rfl,
    ⟨rfl, hv.in_buffer hf.2.1⟩, ⟨rfl, hv.in_buffer hf.2.2⟩, rfl⟩

/-- `usize` keeps numbers below `2 ^ 64` apart. -/
theorem usize_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Spec.usize x = usize y) : x = y := by
  have h := congrArg BitVec.toNat (ScalarVal.mk.inj (Val.scalar.inj h)).2.2
  rw [toNat_bvOfNat_128 (Nat.lt_trans hx (by decide)),
    toNat_bvOfNat_128 (Nat.lt_trans hy (by decide))] at h
  exact h

theorem good {e : Env} {count : Nat} {a : Allocation} {vs : List Val}
    (hv : Valid e e.given count a vs) (h : Spec.InRange e.query) :
    Good e count := by
  let ⟨self, buf, len, count', size, dest, src, hcall, hne, hi, hj⟩ := h
  let ⟨hargs, hdest, hsrc, aid, cap, len', hself, _, hcount, _, hload⟩ := hcall
  injection hargs with h1 h2
  injection h2 with h2 h3
  injection h3 with h3 _
  have h2 := usize_inj hdest hv.i h2.symm
  have h3 := usize_inj hsrc hv.j h3.symm
  have h1 : ⟨some e.aid, e.off, .isize⟩ = self := Val.ptr.inj h1
  subst h1 h2 h3
  cases hself
  have hload' := (called hv).2.2.2
  let ⟨_, _, _, h', _, _, _, hload'⟩ := hload'
  cases h'
  rw [hload] at hload'
  injection hload' with h
  injection h with h
  injection h with h
  injection h with _ h
  injection h with h _
  have h := usize_inj hcount hv.countLt h
  exact ⟨hne, h ▸ hi, h ▸ hj⟩

/-- A caller with three symbols of two bytes. -/
noncomputable def caller : Query :=
  ⟨[.ptr ⟨some 1, 0, .isize⟩, usize 0, usize 2], ⟨[
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 6 6 ++
        [3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0].map (.init · none) },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := List.replicate 6 (.init 7 none) }]⟩⟩

theorem caller_valid : ValidEntryArgsTb Captured.body_0 caller := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem caller_plain : Spec.plainIntegers caller := by
  refine ⟨_, _, rfl, fun off h aid a ha hf => ?_⟩
  cases ha
  cases hf
  match off, h with
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ (.head _)) => rfl
  | _, .tail _ (.tail _ (.tail _ (.head _))) => rfl

theorem caller_slab : loadIndirectV2 (entryMemoryWithCaller caller.callerMem)
    Spec.slab ⟨1, 0⟩ = .ok (some (.tuple [.vec ⟨some 2, 0, .isize⟩ 6 6,
      Spec.usize 3, Spec.usize 2])) :=
  rfl

theorem caller_invariant : Spec.invariant caller := by
  intro self buf len count size dest src hcall
  let ⟨hargs, _, _, aid, cap, len', hself, hlen, hcount, hsize, hload⟩ := hcall
  injection hargs with h _
  have h : ⟨some 1, 0, .isize⟩ = self := Val.ptr.inj h
  subst h
  cases hself
  have h := (congrArg (fun r => r) caller_slab).symm.trans hload
  injection h with h
  injection h with h
  injection h with h
  injection h with hvec h
  injection h with h1 h
  injection h with h2 _
  have h1 := usize_inj (by decide) hcount h1
  have h2 := usize_inj (by decide) hsize h2
  injection hvec with _ _ h3
  subst h1 h2 h3 hlen
  decide

theorem caller_in_range : Spec.InRange caller :=
  ⟨_, _, _, _, _, 0, 2, ⟨rfl, by decide, by decide, 1, 6, 6, rfl, rfl,
    by decide, by decide, caller_slab⟩, by decide, by decide, by decide⟩

theorem satisfies : BodySatisfiesEntry MirProfileV3Tb Captured.program 0
    Spec.specs.gaps Captured.body_0 Spec.getPairMut := by
  refine ⟨rfl, rfl, rfl, ?_, fun q hq hsafe => ?_, fun q hq hpre => ?_,
    .inl ⟨rfl, .inl ⟨caller, caller_valid,
      fun _ => ⟨caller_plain, rfl, caller_invariant⟩, caller_in_range⟩⟩⟩
  · intro g h
    match g, h with
    | _, .head _ => exact .tail _ (.head _)
    | _, .tail _ (.head _) => exact .tail _ (.tail _ (.head _))
    | _, .tail _ (.tail _ (.head _)) =>
      exact .tail _ (.tail _ (.tail _ (.head _)))
  · let ⟨e, count, a, vs, he, hv, _, _, s, fuel, hinit, hrun⟩ :=
      every_entry hq (hsafe rfl)
    subst he
    exact (Claims.of_run rfl hinit hrun).1
  · let ⟨e, count, a, vs, he, hv, hfits, hret, s, fuel, hinit, hrun⟩ :=
      every_entry hq (hpre.1 rfl)
    subst he
    have hg := good hv hpre.2
    let ⟨_, hdiv, hout⟩ := Claims.of_run rfl hinit hrun
    have hout {result} (h : MirProfileV3Tb.produces prog e.query result) :
        result = .returned e.pair e.cm := by
      let ⟨out, ho, hm⟩ := hout result h
      cases ho with
      | inl h => rw [← hm, h.2]; rfl
      | inr h => exact absurd hg h.1
    refine ⟨fun _ => hdiv, fun r m h => ?_, fun m h => ?_, fun m h => ?_⟩
    · cases hout h
      have hr := hret (hfits hg)
      exact ⟨⟨rfl, hv.memory, hr.stay, hr.after.valid, owns_nothing e _,
          hr.after.disjoint⟩,
        paired hv (hfits hg)⟩
    · cases hout h
    · cases hout h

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
    | _, .tail _ (.head _) =>
      exact ⟨rfl, fun g h => .tail _ (.tail _ (.tail _ (.tail _ (match g, h with
        | _, .head _ => .head _))))⟩
  · exact fun g h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  · exact fun e h => ⟨.head _, fun _ => ⟨.tail _ (.head _),
      match e, h with
      | _, .head _ => ⟨rfl, rfl⟩⟩⟩
  · exact ⟨by decide, fun _ h => (nomatch h), True.intro⟩
  · intro e h
    match e, h with
    | _, .head _ => exact ⟨0, Captured.body_0, rfl, satisfies⟩
  · exact bodies (.head _)

theorem verify : Expected.claim :=
  have h := And.intro envelope (And.intro True.intro True.intro)
  ⟨rfl, fun h => (nomatch h), h⟩

end Proof
