-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafSlice
import WriterFrame
import WriterBytes
import SharedSubslice
import SharedArray

namespace WriterSlice
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafContext LeafMir PageInput WriterHeap
open SharedGet (byte refBytes slice)
open SharedArray (pagePtr success)
open SharedUse (usize)

variable {s : StateTb} {x : Heap} {d : Data} {t i off len size : Nat}

abbrev subslice (off len : Nat) :=
  Val.slicePtr (pagePtr off) (UInt64.ofNat len)

-- The returned slice has its own tag. Its parent is protected only for
-- the duration of the call, so the continuation needs the child's tag.
def Tagged (x : Heap) (m : MemoryState) (dst : Nat) (op : CoreCallOp)
    (values : List (MirTy × Val)) (ts : TbTrace.Tags) (ty : MirTy)
    (v : Val) (wrap : Nat → TbTagVal) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y t,
    execCoreCallTb {} dst {} (x.apply st) op values ts ty [] =
        (.ok v m, wrap t, y.apply st) ∧
      Valid m y ∧ Preserves x y ∧ (y.path 1).active t

theorem call {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    {op : CoreCallOp} {args : List Operand} {target : Nat}
    {values : List (MirTy × Val)} {tags ts : TbTrace.Tags} {xs : Slots}
    {aa : UnwindAction} {old : Option Val} {m : MemoryState}
    {ty : MirTy} {v : Val} {wrap : Nat → TbTagVal}
    (same : x.apply s = s) (mem : s.mem = m)
    (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall op args ⟨i, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals op args
      ⟨i, []⟩ = true)
    (place : (!moveDefinitelyDisjoint args ⟨i, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals i) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags s args =
      .ok (values, tags, xs, ts, s))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts mi f b) args values = .ok {})
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (run : Tagged x m i op values tags ty v wrap)
    (ok : checkValV2 v ty = true)
    (next : ∀ y t, Valid m y → Preserves x y → (y.path 1).active t →
      ∃ ys us, put i xs ts v (wrap t) = some (ys, us) ∧
        Runs p mi post (jump f rest (y.apply s) target ys us)) :
    Runs p mi post s := by
  let ⟨y, t, step, valid, grows, active⟩ := run s mem
  rw [same, ← tm, ← vt] at step
  let ⟨_, _, saved, cont⟩ := next y t valid grows active
  exact TbTrace.core head body block last term admitted place dest actual live
    recv step mem ok saved cont

private theorem bounds (small : size < isizeMaxBytes)
    (room : off + len ≤ size) :
    (pagePtr off).offsetBytes.toNat = off ∧ (UInt64.ofNat len).toNat = len ∧
      (pagePtr off).offsetBytes.toNat + len ≤ size := by
  have fits : off + len < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt room small) (by decide)
  have addr : (pagePtr off).offsetBytes.toNat = off :=
    toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits)
  refine ⟨addr, toNat_uint64_ofNat_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits), ?_⟩
  rw [addr]
  exact room

private theorem beginSlice (valid : Valid s.mem x)
    (found : SharedHeap.Found s.mem 1 size) (active : (x.path 1).active t)
    (small : size < isizeMaxBytes) (room : off + len ≤ size) :
    ∃ y, tbBeginTransientSliceCall {} {} (x.apply s) refBytes
        (subslice off len) (tag t) [] =
        .ok (x.frame, y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Active x y 1 := by
  let ⟨_, count, bound⟩ := bounds small room
  refine beginCall (p := pagePtr off) {} (.slice byte)
    (some (UInt64.ofNat len)) valid found active rfl ?_ bound
  change some ((UInt64.ofNat len).toNat * 1) = _
  rw [count, Nat.mul_one]

private theorem borrowSlice (valid : Valid s.mem x)
    (found : SharedHeap.Found s.mem 1 size) (active : (x.path 1).active t)
    (small : size < isizeMaxBytes) (room : off + len ≤ size) :
    ∃ y, tbReborrowVal (x.apply s) none .default_ false refBytes
        (subslice off len) (tag t) {} none [] = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Preserves x y ∧ (y.path 1).active x.next := by
  let ⟨_, count, bound⟩ := bounds small room
  let ⟨y, step, ok, more, fresh⟩ :=
    borrow (ptr := pagePtr off) rules valid found active rfl bound
  refine ⟨y, ?_, ok, more, .inr fresh⟩
  change tbReborrowOnePtr (x.apply s) none .default_ false .shared false
    (pagePtr off) (tag t) {} ((UInt64.ofNat len).toNat * 1) = _
  rw [count, Nat.mul_one, step]

-- Indexing protects the entire page. Only the requested interval needs
-- a fresh tag that survives the return, even for an empty interval.
theorem sliceIndexRange {l r : Nat} (h : Backing d s) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (order : l ≤ r) (bound : r ≤ d.page.length) :
    Tagged x s.mem i (.sliceIndexRange .shared byte)
      [(refBytes, view d.page),
       (.range usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      [tag t, .none] refBytes (slice l r) tag := by
  intro st eq
  have page := h.page
  have found := h.pageAlloc
  rw [← eq] at page found valid ⊢
  have small : d.page.length < isizeMaxBytes := h.stored.small
  have room : l + (r - l) ≤ d.page.length := by
    rw [Nat.add_sub_of_le order]
    exact bound
  let ⟨y, start, validY, protectedPage⟩ :=
    beginSlice valid found active small (Nat.le_of_eq (Nat.zero_add _))
  let ⟨z, loan, validZ, more, fresh⟩ :=
    borrowSlice validY found (.inr protectedPage.tagged) small room
  let ⟨w, finish, validW, kept, keep⟩ :=
    endCall valid validZ (protectedPage.extend more) (slice l r) (tag y.next)
  have result : execCoreCallOpWithMemOutcome st.mem
      (.sliceIndexRange .shared byte) [(refBytes, view d.page),
        (.range usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      refBytes = .ok (slice l r) st.mem :=
    SharedGet.subslice page small order bound
  refine ⟨w, y.next, ?_, validW, kept, ?_⟩
  · change tbBeginTransientSliceCall {} {} (x.apply st) refBytes
      (view d.page) (tag t) [] = _ at start
    change tbReborrowVal (y.apply st) none .default_ false refBytes
      (slice l r) (tag x.next) {} none [] = _ at loan
    dsimp only [execCoreCallTb, refBytes, view, lookupLocalFacts]
      at start result loan ⊢
    rw [start]
    dsimp only
    rw [show (y.apply st).mem = st.mem from rfl, result]
    dsimp only
    rw [show { y.apply st with mem := st.mem } = y.apply st from rfl, loan]
    exact finish
  · rw [keep 1]
    exact fresh

theorem sliceIndex (h : Backing d s) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (bound : off + len ≤ d.page.length) :
    Tagged x s.mem i (.sliceIndexRange .shared byte)
      [(refBytes, view d.page),
       (.range usize, .range (UInt64.ofNat off) (UInt64.ofNat (off + len)))]
      [tag t, .none] refBytes (subslice off len) tag := by
  have step := sliceIndexRange (i := i) h valid active
    (Nat.le_add_right off len) bound
  unfold slice at step
  rw [Nat.add_sub_cancel_left] at step
  exact step

-- The source can be a mutable page reference or the shared result of
-- indexing. In both cases &*p validates and retags the shifted interval.
theorem refDeref {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}
    {mode : Mutability} {dst : Nat}
    (h : Backing d s) (valid : Valid s.mem x) (active : (x.path 1).active t)
    (bound : off + len ≤ d.page.length)
    (ty : Trusted.MirSemantics.getElem? tys i = some (.ref mode (.slice byte)))
    (val : Trusted.MirSemantics.getElem? ls i = some (slot (subslice off len)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    WriterSteps.Reads x s.mem {} dst tys ls ts refBytes
      (.ref .shared ⟨i, [.deref]⟩) (subslice off len) (tag x.next)
      (fun y => (y.path 1).active x.next) := by
  have good := WriterBytes.sliceRef (req := mode) h.page (fun _ => rfl)
    bound h.stored.small
  intro st eq
  let ⟨y, step, ok, more, fresh⟩ :=
    LeafSlice.refDeref (k := dst) valid active good ty val tv st eq
  exact ⟨y, step, ok, more, .inr fresh⟩

-- TryFrom protects the subslice for the integer read. The same field
-- supplies both the provenance check and the bytes of the owned array.
theorem copyWord {layout : AdtEnumLayout} {ok err : StructLayout}
    {k n eid : Nat}
    (h : Backing d s) (valid : Valid s.mem x) (active : (x.path 1).active t)
    (field : Fields.WordAt d.page off k n) (pos : 0 < k) (dst : Nat) :
    WriterSteps.Calls x s.mem {} dst {} (.arrayTryFromSlice byte k)
      [(refBytes, subslice off k)] [tag t]
      (SharedArray.resultTy k layout ok err eid) (success k n) .none := by
  intro st eq
  have page := h.page
  have found := h.pageAlloc
  rw [← eq] at page found valid ⊢
  have small : d.page.length < isizeMaxBytes := h.stored.small
  have fits := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left k off) field.bound) small
  let ⟨addr, count, bound⟩ := bounds small field.bound
  let ⟨check, loaded, clean⟩ := SharedArray.prepare page field addr count fits
  let ⟨y, start, validY, protectedSlice⟩ :=
    beginSlice valid found active small field.bound
  let ⟨z, readStep, validZ, more⟩ :=
    readIntegerBytes validY found (.inr protectedSlice.tagged)
      (p := pagePtr off) rfl bound clean
  let ⟨w, finish, validW, kept, _⟩ :=
    endCall valid validZ (protectedSlice.extend more) (success k n) .none
  refine ⟨w, ?_, validW, kept⟩
  have ne : Nat.beq k 0 = false :=
    Bool.eq_false_iff.mpr fun e => Nat.ne_of_gt pos (Nat.eq_of_beq_eq_true e)
  dsimp only [execCoreCallTb, refBytes, byte, subslice] at start ⊢
  rw [start]
  dsimp only
  rw [count, Nat.beq_refl, ne, ite_bool_true (b := true && !false) rfl,
    show IntWidth.i8.byteSize = 1 from rfl, Nat.mul_one, readStep]
  dsimp only
  rw [show (z.apply st).mem = st.mem from rfl,
    SharedArray.copy count check loaded]
  exact finish

theorem arrayTryFromSlice {n : Nat} (h : Backing d s) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (field : Fields.WordAt d.page off 4 n)
    (dst : Nat) :
    WriterSteps.Calls x s.mem {} dst {} (.arrayTryFromSlice byte 4)
      [(refBytes, subslice off 4)] [tag t] ty_12 (success 4 n) .none :=
  copyWord h valid active field (by decide) dst

end WriterSlice
