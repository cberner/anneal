-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase
public import CompareIds

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Anneal.MirWp.V2Memory.Internal
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {xs ys : Bytes} {p : PtrVal} {len : UInt64} {t : TbTagVal}

theorem plain_prefix (xs : Bytes) (n : Nat) :
    tbBytesHaveNoProv ((xs.map (fun b => AllocByte.init b none)).take n) = true := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons _ xs => exact ih xs

theorem prefix_read (h : PlainSlice s.mem (p,len) xs)
    (tracked : Shared s bytes (.slicePtr p len) t) {n : Nat}
    (pos : 0 < n) (le : n ≤ len.toNat) :
    ∃ u, tbReadIntegerBytes s p t n = .ok u ∧ Stable s u := by
  let ⟨u, accessed, pres⟩ := (byte_range tracked).read
    (start := p.offsetBytes.toNat) (width := n) (Nat.add_le_add_left le _)
  let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv
    (sliceCheck_of_refValidInMem h.valid)
  cases e : p.allocId with
  | none =>
    have eq : len.toNat = 0 := (empty e).2
    rw [eq] at le
    exact False.elim (Nat.not_le_of_lt pos le)
  | some aid =>
    let ⟨a, found, _, _, _, _⟩ := backed aid e
    have plain : tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take n) = true := by
      rw [← list_take_take_le _ _ _ le, h.contents aid a e found]
      exact plain_prefix xs n
    refine ⟨u, ?_, pres⟩
    unfold tbReadIntegerBytes
    dsimp only
    rw [accessed]
    dsimp only
    rw [e]
    dsimp only
    rw [pres.mem, found]
    dsimp only
    rw [plain]
    rfl

theorem min_bounds (x y : Nat) : Nat.min x y ≤ x ∧ Nat.min x y ≤ y := by
  change (if x ≤ y then x else y) ≤ x ∧ (if x ≤ y then x else y) ≤ y
  cases Nat.lt_or_ge y x with
  | inl gt =>
    rw [ite_eq_right (Nat.not_le_of_lt gt)]
    exact ⟨Nat.le_of_lt gt, Nat.le_refl _⟩
  | inr le =>
    rw [ite_eq_left le]
    exact ⟨Nat.le_refl _, le⟩

theorem cmp_reads {l r : PtrVal × UInt64} {lt rt : TbTagVal}
    (hx : PlainSlice s.mem l xs) (hy : PlainSlice s.mem r ys)
    (left : Shared s bytes (.slicePtr l.1 l.2) lt)
    (right : Shared s bytes (.slicePtr r.1 r.2) rt) :
    ∃ u, tbCmpReads s l.1 r.1 lt rt (byteCmpReadSize .cmp l.2.toNat r.2.toNat) = .ok u ∧
      Stable s u := by
  let n := Nat.min l.2.toNat r.2.toNat
  have bound := min_bounds l.2.toNat r.2.toNat
  unfold tbCmpReads
  cases zero : Nat.beq (byteCmpReadSize .cmp l.2.toNat r.2.toNat) 0 with
  | true => exact ⟨s, rfl, .refl _⟩
  | false =>
    have pos : 0 < n := Nat.pos_of_ne_zero (fun bad => by
      change Nat.beq n 0 = false at zero
      rw [bad] at zero
      cases zero)
    let ⟨u, step, keep⟩ := prefix_read hx left pos bound.1
    have hy' : PlainSlice u.mem r ys := by rw [keep.mem]; exact hy
    let ⟨v, step', done⟩ := prefix_read hy' (right.keep keep.toPreserve) pos bound.2
    refine ⟨v, ?_, keep.trans done⟩
    change (match tbReadIntegerBytes s l.1 lt n with
      | .error k => Except.error k
      | .ok z => tbReadIntegerBytes z r.1 rt n) = _
    rw [step]
    exact step'

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

private def opposite : ByteCmp → ByteCmp
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

private theorem mirror (xs ys : Bytes) :
    byteListCmp ys xs = opposite (byteListCmp xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [byteListCmp, byteListCmp]
      unfold byteCmp
      cases Nat.lt_or_ge x.toNat y.toNat with
      | inl lt =>
        rw [nat_blt_true lt, nat_blt_false (Nat.le_of_lt lt)]
        rfl
      | inr le =>
        rw [nat_blt_false le]
        cases Nat.lt_or_eq_of_le le with
        | inl gt => rw [nat_blt_true gt]; rfl
        | inr eq =>
          rw [nat_blt_false (Nat.le_of_eq eq.symm)]
          exact ih ys

theorem byte_order (xs ys : Bytes) :
    ordering (byteListCmp xs ys) = order byteSlices xs ys := by
  unfold order
  change _ = if lex xs ys then OrderingVal.less else if lex ys xs then OrderingVal.greater else OrderingVal.equal
  unfold lex
  rw [mirror xs ys]
  cases byteListCmp xs ys <;> rfl

private theorem plain_cmp {m : MemoryState} {l r : PtrVal × UInt64} {xs ys : Bytes}
    (left : PlainSlice m l xs) (right : PlainSlice m r ys) :
    execByteCmp m .cmp l r .ordering =
      .ok (.ordering (order byteSlices xs ys), m) := by
  let ⟨lo, hi⟩ := min_bounds xs.length ys.length
  rw [← byte_order]
  exact exec_byte_cmp _ _ _ _ _ left.size right.size (left.read lo) (right.read hi)

theorem byte_core {s : StateTb} {xs ys : Bytes} {x y : Val} {lt rt : TbTagVal}
    (left : View s x lt xs) (right : View s y rt ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u : StateTb, execCoreCallTb {} 0 {} s (.byteSliceCmp .cmp false)
      [(slice,x), (slice,y)] [lt,rt] .ordering [] =
      (.ok (.ordering (order byteSlices xs ys)) u.mem, .none, u) ∧ Stable s u := by
  let ⟨p, n, hx, lhs⟩ := left.data
  let ⟨q, m, hy, rhs⟩ := right.data
  subst x y
  dsimp only [execCoreCallTb, slice, bytes, byteCmpSlice]
  rw [lhs.valid, rhs.valid]
  dsimp only
  apply ReadState.compare left.live right.live below
  intro u l r pres _ hl hr
  have l' : PlainSlice u.mem (p,n) xs := by rw [pres.mem]; exact lhs
  have r' : PlainSlice u.mem (q,m) ys := by rw [pres.mem]; exact rhs
  let ⟨v, reads, keep⟩ := cmp_reads l' r' hl hr
  have result := plain_cmp l' r'
  rw [← keep.mem] at result
  refine ⟨v, ?_, keep⟩
  simp only [tbByteCmpTag, ite_bool_true (show (!false) = true from rfl)]
  dsimp only at reads
  rw [reads]
  dsimp only
  rw [result]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

structure Cmp where
  entry : Nat
  k : Link
  x : Val
  y : Val
  left : TbTagVal
  right : TbTagVal

noncomputable abbrev Cmp.prog (c : Cmp) := entryProgForBody program c.entry

abbrev Cmp.point (c : Cmp) (s : StateTb) (i : Nat) (l r : LocalSlot)
    (lt rt : TbTagVal := .none) :=
  c.k.atPc s sliceCmpId 0 i [unset, live c.x, live c.y, l, r] [.none, c.left, c.right, lt, rt]

abbrev Cmp.finished (c : Cmp) (s : StateTb) (ord : OrderingVal) (pc : Nat) (l r : LocalSlot) :=
  c.k.atPc s sliceCmpId 1 pc [live (.ordering ord), live c.x, live c.y, l, r]
    [.none, c.left, c.right, .none, .none]

variable {s : StateTb} {t v : TbTagVal} {c : Cmp} {xs ys : Bytes}

private theorem left_ref (h : View s c.x c.left xs) :
    ∃ u t, Steps c.prog (c.point s 0 dead dead) (c.point u 2 (live c.x) dead t) ∧
      Stable s u ∧ Ref u bytes c.x t := by
  let ⟨u, t, step, keep, ref⟩ := borrow (p := c.prog) (k := c.k) (id := sliceCmpId) (b := 0)
    (i := 1) (src := 1) (dst := 3) (body := sliceCmpBody)
    (ls := [unset, live c.x, live c.y, unset, dead])
    (ts := [.none, c.left, c.right, .none, .none])
    (ts' := fun t => [.none, c.left, c.right, t, .none])
    h.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  exact ⟨u, t, Steps.move rfl step, keep, ref⟩

private theorem right_ref (t : TbTagVal) (h : View s c.y c.right ys) :
    ∃ u v, Steps c.prog (c.point s 2 (live c.x) dead t)
      (c.point u 4 (live c.x) (live c.y) t v) ∧ Stable s u ∧ Ref u bytes c.y v := by
  let ⟨u, v, step, keep, ref⟩ := borrow (p := c.prog) (k := c.k) (id := sliceCmpId) (b := 0)
    (i := 3) (src := 2) (dst := 4) (body := sliceCmpBody)
    (ls := [unset, live c.x, live c.y, live c.x, unset])
    (ts := [.none, c.left, c.right, t, .none])
    (ts' := fun v => [.none, c.left, c.right, t, v])
    h.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  exact ⟨u, v, Steps.move rfl step, keep, ref⟩

private theorem cmp_exec (l : View s c.x t xs) (r : View s c.y v ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.prog (c.point s 4 (live c.x) (live c.y) t v)
      (c.finished u (order byteSlices xs ys) 0 unset unset) ∧ Stable s u := by
  let st := c.point s 4 (live c.x) (live c.y) t v
  have eq : Stable s st := overlay _ _
  let ⟨u, exec, pres⟩ := byte_core (l.keep eq.toPreserve) (r.keep eq.toPreserve) below
  refine ⟨u, Steps.one ?_, eq.trans pres⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at rfl rfl rfl rfl rfl)

theorem byte_body (l : View s c.x c.left xs) (r : View s c.y c.right ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.prog (c.point s 0 dead dead)
      (c.finished u (order byteSlices xs ys) 2 dead dead) ∧ Stable s u := by
  let ⟨u, t, first, pres, lt⟩ := left_ref (c := c) l
  let ⟨v, w, second, keep, rt⟩ := right_ref (c := c) t (r.keep pres.toPreserve)
  have same := pres.trans keep
  have next : Below v.nextFrameId v.tbState.frames := by
    rw [same.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) same.next
  let ⟨z, run, done⟩ := cmp_exec (c := c) (l.retag same.mem (lt.live.keep keep.toPreserve))
    (r.retag same.mem rt.live) next
  exact ⟨z, Steps.thenDo first (Steps.thenDo second
    (Steps.thenDo run (Steps.move rfl (Steps.one rfl)))), same.trans done⟩

end Search
