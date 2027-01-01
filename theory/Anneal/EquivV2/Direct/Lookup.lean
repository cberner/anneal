-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Operand
public import Anneal.EquivV2.Direct.Range

public section

/-!
# Entries of constant arrays (`Anneal.EquivV2.Direct.Lookup`)

The original calls `get_unchecked` with a reference to a constant array. The
other body runs the blocks of `entryBlocks` instead, which check the index and
read the entry of the array (`lookup_sim`). The check never fails, because
`get_unchecked` has undefined behavior for any other index.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-! ## Entries -/

theorem take_short {α : Type} : ∀ (xs : List α) (n : Nat),
    (xs.take n).length ≤ n
  | _, 0 => Nat.le_refl 0
  | [], _ + 1 => Nat.zero_le _
  | _ :: xs, n + 1 => Nat.succ_le_succ (take_short xs n)

/-- Entry `i` of values that are decoded one after the other. -/
theorem chunks_get {n : Nat}
    {f : List AllocByte → Except FaultKind (Option Val)} : ∀ {c : Nat}
    {bs : List AllocByte} {vs : List Val},
      decodeFixedChunks n f c bs = .ok (some vs) → vs.length = c ∧
        ∀ {i : Nat}, i < c → ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
          f ((bs.drop (i * n)).take n) = .ok (some v)
  | 0, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases bs with
    | cons b bs => injection h
    | nil =>
      injection h with h
      injection h with h
      subst h
      exact ⟨rfl, fun hi => absurd hi (Nat.not_lt_zero _)⟩
  | c + 1, bs, vs, h => by
    unfold decodeFixedChunks at h
    induction h1 : f (bs.take n) with
    | error k => rw [h1] at h; injection h
    | ok o =>
      induction h2 : decodeFixedChunks n f c (bs.drop n) with
      | error k => rw [h1, h2] at h; induction o <;> injection h
      | ok us =>
        rw [h1, h2] at h
        induction o with
        | none => injection h with h; injection h
        | some v =>
          induction us with
          | none => injection h with h; injection h
          | some us =>
            injection h with h
            injection h with h
            subst h
            have ih := chunks_get h2
            refine ⟨congrArg Nat.succ ih.1, fun {i} hi => ?_⟩
            cases i with
            | zero =>
              refine ⟨v, rfl, ?_⟩
              rw [Nat.zero_mul]
              exact h1
            | succ i =>
              have hE := ih.2 (Nat.lt_of_succ_lt_succ hi)
              rw [drop_drop] at hE
              rw [Nat.succ_mul, Nat.add_comm (i * n) n]
              exact hE

/-- Entry `i` of a constant array is a constant. -/
theorem ValueAt.entry {al : Allocation} {o n : Nat} {w : IntWidth} {s : Bool}
    {v : Val} (h : ValueAt al o (.array (.int w s) n) v) :
    ∃ vs, v = .array vs ∧ vs.length = n ∧ ∀ {i : Nat}, i < n →
      ∃ x, Trusted.MirSemantics.getElem? vs i = some x ∧
        ValueAt al (o + i * (intLayout w).size) (.int w s) x := by
  exact match h with
  | ⟨lay, _, h2⟩ => by
    have h2 : (if !Nat.beq ((al.bytes.drop o).take lay.size).length
          (n * (intLayout w).size) then Except.error FaultKind.unsupported
        else match decodeFixedChunks (intLayout w).size
            (decodeValV2 profileV2TargetEndian (.int w s)) n
              ((al.bytes.drop o).take lay.size) with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (.array vs))) = .ok (some v) := h2
    have hLen := nat_eq_of_beq (bool_not_false_eq_true (ok_check h2).1)
    have h2 := (ok_check h2).2
    induction hD : decodeFixedChunks (intLayout w).size
        (decodeValV2 profileV2TargetEndian (.int w s)) n
          ((al.bytes.drop o).take lay.size) with
    | error k => rw [hD] at h2; injection h2
    | ok us =>
      rw [hD] at h2
      induction us with
      | none => injection h2 with h2; injection h2
      | some us =>
        injection h2 with h2
        injection h2 with h2
        subst h2
        have hG := chunks_get hD
        refine ⟨us, rfl, hG.1, fun {i} hi => ?_⟩
        exact match hG.2 hi with
        | ⟨x, h3, h4⟩ => by
          refine ⟨x, h3, intLayout w, rfl, ?_⟩
          have hIn : i * (intLayout w).size + (intLayout w).size ≤ lay.size :=
            by
              have hT : ((al.bytes.drop o).take lay.size).length ≤ lay.size :=
                take_short _ _
              rw [hLen] at hT
              refine Nat.le_trans ?_ hT
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ hi
          rw [window_window _ hIn] at h4
          exact h4

section
variable {m m₁ m' : MemoryState} {tys : List MirTy} {ls ls₁ : List LocalSlot}
  {k z : LocalId} {w : IntWidth} {g : Bool} {n : Nat} {v : Val}

/-- What `get_unchecked` does with index `i`. -/
theorem unchecked_run {vt : List VTableDesc} {mu : Mutability} {p : PtrVal}
    {len : UInt64} {i : Nat} (d : MirTy) (hi : i < Nat.pow 2 64) :
    (∃ k, coreRun vt m .sliceGetUncheckedIndex
        [(.ref mu (.slice (.int w g)), .slicePtr p len),
          (usizeTy, iteratorUsize i)] d = .fault k) ∨
      i < len.toNat ∧ ∃ q, coreRun vt m .sliceGetUncheckedIndex
          [(.ref mu (.slice (.int w g)), .slicePtr p len),
            (usizeTy, iteratorUsize i)] d = .ok (.ptr q) m ∧
        ptrAddInMem m (intLayout w).size p i = .ok q := by
  cases d with
  | ref outMut outElem =>
    have hE : coreRun vt m .sliceGetUncheckedIndex
        [(.ref mu (.slice (.int w g)), .slicePtr p len),
          (usizeTy, iteratorUsize i)] (.ref outMut outElem) =
        match (if (!(isSizedNoRefV2Ty (.int w g) ||
              isOwnedDataTyV2 (.int w g)) ||
                !MirTy.beq (.int w g) outElem) = true then
            Except.error FaultKind.unsupported
          else if (Mutability.beq mu .shared &&
              Mutability.beq outMut .mut) = true then .error .undefined
          else match refValidInMem m mu (.slice (.int w g))
              (.slicePtr p len) with
            | .error k => .error k
            | .ok () =>
              if (!Nat.blt (truncateBits .isize (BitVec.ofNat 128 i)).toNat
                len.toNat) = true then .error .undefined
              else match ptrAddInMem m (intLayout w).size p
                  (truncateBits .isize (BitVec.ofNat 128 i)).toNat with
                | .error k => .error k
                | .ok p' => .ok (Val.ptr p')) with
        | .ok v => .ok v m
        | .error k => .fault k := rfl
    rw [trunc_usize hi, bits_usize hi] at hE
    rw [hE]
    induction !(isSizedNoRefV2Ty (.int w g) || isOwnedDataTyV2 (.int w g)) ||
        !MirTy.beq (.int w g) outElem with
    | true => exact .inl ⟨_, rfl⟩
    | false =>
      induction Mutability.beq mu .shared && Mutability.beq outMut .mut with
      | true => exact .inl ⟨_, rfl⟩
      | false =>
        induction refValidInMem m mu (.slice (.int w g)) (.slicePtr p len) with
        | error k => exact .inl ⟨k, rfl⟩
        | ok _ =>
          induction h4 : Nat.blt i len.toNat with
          | false => exact .inl ⟨_, rfl⟩
          | true =>
            induction ptrAddInMem m (intLayout w).size p i with
            | error k => exact .inl ⟨k, rfl⟩
            | ok q => exact .inr ⟨(nat_blt_iff _ _).mp h4, q, rfl, rfl⟩
  | _ => exact .inl ⟨_, rfl⟩

/-- The address of an entry of a constant array. -/
theorem entry_addr {p q : PtrVal} {a : AllocId} {al : Allocation} {i : Nat}
    (hp : p.allocId = some a) (hA : look m a = some al)
    (hB : al.bytes.length < Nat.pow 2 64)
    (h : ptrAddInMem m (intLayout w).size p i = .ok q) :
    q.allocId = some a ∧
      q.offsetBytes.toNat = p.offsetBytes.toNat + i * (intLayout w).size := by
  unfold ptrAddInMem at h
  have h := (ok_check h).2
  rw [hp] at h
  dsimp only at h
  rw [show findAllocation a m.allocations = some al from hA] at h
  have h1 := ok_check h
  have h := h1.2
  injection h with h
  subst h
  exact ⟨rfl, toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true
    (bool_not_false_eq_true (bool_or_eq_false h1.1).2)) hB)⟩

/-- The entry of a constant array to which `get_unchecked` refers. -/
theorem ConstRef.entry {p q : PtrVal} {len : UInt64} {i : Nat}
    (h : ConstRef m m' (.array (.int w g) n) (.slicePtr p len) v)
    (hn : n < Nat.pow 2 64) (hi : i < len.toNat)
    (hq : ptrAddInMem m (intLayout w).size p i = .ok q) :
    i < n ∧ ∃ vs x, v = .array vs ∧ vs.length = n ∧
      Trusted.MirSemantics.getElem? vs i = some x ∧
        ConstRef m m' (.int w g) (.ptr q) x := by
  exact match h with
  | ⟨_, _, _, .inl h1, _⟩ => by injection h1
  | ⟨a, al, _, .inr ⟨_, _, h0, h1⟩, h2, h3, h4, h5, h6⟩ => by
    injection h0 with _ h0
    subst h0
    injection h1 with h1 h7
    subst h1
    subst h7
    rw [toNat_uint64_ofNat_lt hn] at hi
    exact match h6.entry, entry_addr h2 h4 h5.2 hq with
    | ⟨vs, g1, g2, g3⟩, ⟨g4, g5⟩ => by
      exact match g3 hi with
      | ⟨x, g6, g7⟩ => ⟨hi, vs, x, g1, g2, g6, a, al, q, .inl rfl, g4, h3, h4,
          h5, g5 ▸ g7⟩

/-- Reading entry `i` of an array in a local. -/
theorem index_read {vs : List Val} {i : Nat} {x : Val}
    (hk : Trusted.MirSemantics.getElem? tys k = some (.array (.int w g) n))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.array vs))))
    (hz : Trusted.MirSemantics.getElem? tys z = some usizeTy)
    (hi : Trusted.MirSemantics.getElem? ls z =
      some (.immediate (some (iteratorUsize i))))
    (hLen : vs.length = n) (hn : n < Nat.pow 2 64) (hLt : i < n)
    (hx : Trusted.MirSemantics.getElem? vs i = some x) :
    evalOperandToSlotV2 tys ls m (.copy ⟨k, [.index z]⟩) =
      .ok (.int w g, some x, ls, m) := by
  have hR : readIndexLocalV2 tys ls m z = .ok i := by
    unfold readIndexLocalV2
    rw [hz, hi]
    change (Except.ok (BitVec.ofNat 128 i).toNat : Except FaultKind Nat) = _
    rw [bits_usize (Nat.lt_trans hLt hn)]
  have hRes : resolveIndexProjsV2 tys ls m [.index z] =
      .ok [.constantIndex i (i + 1) false] := by
    unfold resolveIndexProjsV2
    rw [hR]
    rfl
  have hOne : projectOneElemV2 (.array (.int w g) n) (.array vs)
      (.constantIndex i (i + 1) false) = .ok (.int w g, x) := by
    unfold projectOneElemV2 constantIndexOffset
    dsimp only
    rw [hLen, nat_beq_refl, nat_ble_true (Nat.succ_le_of_lt hLt),
      nat_blt_true hLt]
    change (match Trusted.MirSemantics.getElem? vs i with
      | some elemVal => Except.ok (MirTy.int w g, elemVal)
      | none => Except.error FaultKind.undefined) = _
    rw [hx]
  have hP := projectVal_one (.inr ⟨_, _, _, rfl⟩) hOne
  change readPlaceV2 tys ls m false ⟨k, [.index z]⟩ = _
  unfold readPlaceV2
  rw [hk, hs]
  dsimp only
  rw [hRes]
  dsimp only
  rw [hP]
  rfl

end

/-! ## The new blocks -/

section
variable {p : Program} {frame : FrameState} {callers : List FrameState}
  {body : Body} {bb : BasicBlock} {m : MemoryState} {cm : CallerMemory}
  {k x z : LocalId} {i len : Nat} {tgt : BasicBlockId}

/-- The value of a `usize` literal. -/
theorem usize_lit {tys : List MirTy} {ls : List LocalSlot}
    (h : len < Nat.pow 2 64) :
    evalOperandToSlotV2 tys ls m (.constant ⟨usizeTy,
      .scalar (BitVec.ofNat 128 len)⟩) =
        .ok (usizeTy, some (iteratorUsize len), ls, m) := by
  have hL : evalConstLit usizeTy (.scalar (BitVec.ofNat 128 len)) =
      .ok (iteratorUsize len) := by
    change (if (truncateBits .isize (BitVec.ofNat 128 len) !=
        BitVec.ofNat 128 len) = true then Except.error FaultKind.unsupported
      else .ok (Val.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len)⟩)) = _
    rw [trunc_usize h, bne_self_eq_false]
    rfl
  unfold evalOperandToSlotV2
  dsimp only [usizeTy] at hL
  dsimp only [usizeTy]
  rw [hL]

/-- The check of an index `i` in local `z` that is less than `len`. -/
theorem check_run {uw : UnwindAction}
    (hA : At p frame body bb [.assign ⟨z + 2, []⟩ (.binaryOp .lt (copyOf z)
      (.constant ⟨usizeTy, .scalar (BitVec.ofNat 128 len)⟩))])
    (ht : bb.terminator = .assert (copyOf (z + 2)) true .boundsCheck tgt uw)
    (hV : body.vtables = []) (hI : AllOpen frame.locals)
    (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (hz : Trusted.MirSemantics.getElem? body.locals z = some usizeTy)
    (hs : Trusted.MirSemantics.getElem? frame.locals z =
      some (.immediate (some (iteratorUsize i))))
    (hn : len < Nat.pow 2 64) (hi : i < len) :
    ∃ ls₁, StepsTo p 2 ⟨frame :: callers, cm, m⟩
        (jumpState frame callers ls₁ m cm tgt) ∧
      SetAt frame.locals (z + 2) (.immediate (some (.bool true))) ls₁ ∧
      AllOpen ls₁ := by
  have hCmp : ∀ {d : MirTy} {v : Val} {l : List LocalSlot} {mm : MemoryState},
      evalRvalueV2 body.locals frame.locals m d (.binaryOp .lt (copyOf z)
        (.constant ⟨usizeTy, .scalar (BitVec.ofNat 128 len)⟩)) [] =
          .ok (v, l, mm) →
      v = .bool true ∧ l = frame.locals ∧ mm = m := by
    intro d v l mm h
    exact match binary_inv (fun hE => by injection hE) (fun hE => by
        have hT := (copy_inv hs hI hE).1
        rw [hz] at hT
        injection hT with hT
        rw [← hT]
        rfl) h with
    | ⟨x, l', mm', y, g1, g2, g3⟩ => by
      exact match prim_inv g1, prim_inv g2 with
      | ⟨_, g1⟩, ⟨_, g2⟩ => by
        have e1 := copy_inv hs hI g1
        have hE := e1.2.2.1
        subst hE
        have hE := e1.2.2.2
        subst hE
        have hx := e1.2.1
        injection hx with hx
        injection hx with hx
        subst hx
        rw [usize_lit hn] at g2
        injection g2 with g2
        injection g2 with _ g2
        injection g2 with hy g2
        injection g2 with e2 e3
        injection hy with hy
        subst hy
        rw [lt_usize (Nat.lt_trans hi hn) hn, nat_blt_true hi] at g3
        injection g3 with g3
        exact ⟨g3.symm, e2.symm, e3.symm⟩
  exact match assign_run hA hV hI hS (fun h => hCmp h) with
  | ⟨_, l₁, _, _, h1, i1, a1, st1, s1⟩ => by
    exact match assert_inv a1.term ht (fun k hk => s1.here k hk) with
    | ⟨b, l, mm, g1, g2⟩ => by
      exact match prim_inv g1 with
      | ⟨_, g1⟩ => by
        have e := copy_inv h1.here i1 g1
        have hE := e.2.2.1
        subst hE
        have hE := e.2.2.2
        subst hE
        have hb := e.2.1
        injection hb with hb
        injection hb with hb
        injection hb with hb
        subst hb
        exact match g2 with
        | .inl ⟨_, g3⟩ => ⟨l, ⟨_, st1, _, g3, rfl⟩, h1, i1⟩
        | .inr ⟨hE, _⟩ => by injection hE

/-- Reading entry `i` of the array in local `k`. -/
theorem read_run {w : IntWidth} {g c : Bool} {v : Val}
    (hA : At p frame body ⟨[.assign ⟨x, []⟩ (.use (.copy ⟨k, [.index z]⟩))],
      .goto tgt, c⟩ [.assign ⟨x, []⟩ (.use (.copy ⟨k, [.index z]⟩))])
    (hV : body.vtables = []) (hI : AllOpen frame.locals)
    (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (hE : evalOperandToSlotV2 body.locals frame.locals m
      (.copy ⟨k, [.index z]⟩) = .ok (.int w g, some v, frame.locals, m)) :
    ∃ d ls₁, Trusted.MirSemantics.getElem? body.locals x = some d ∧
      writePlaceDestV2 frame.locals m (.local x) d v = .ok (ls₁, m) ∧
      StepsTo p 2 ⟨frame :: callers, cm, m⟩
        (jumpState frame callers ls₁ m cm tgt) :=
  match assign_run hA hV hI hS (fun h => use_known hE h) with
  | ⟨d, l₁, hd, hW, _, _, a1, st1, _⟩ =>
    ⟨d, l₁, hd, hW, ⟨_, st1, _, step_goto a1.term rfl, rfl⟩⟩

end

/-! ## The simulation -/

section
variable {p : Program} {T : List Part} {i : Nat} {q : Part} {b : Body}
  {bb : BasicBlock} {f f' : FrameState} {cs cs' : List FrameState}
  {cm : CallerMemory} {m m' : MemoryState} {cls : List Cls}
  {k : LocalId} {len : Nat} {op : Operand} {dst : Place}
  {t : BasicBlockId} {uw : UnwindAction}

theorem conArray_inv {a : Operand} (h : conArray cls a = some (k, len)) :
    wholeOp a = some k ∧ ∃ w s, Trusted.MirSemantics.getElem? cls k =
      some (.con (.array (.int w s) len)) := by
  unfold conArray at h
  induction h1 : wholeOp a with
  | none => rw [h1] at h; injection h
  | some k' =>
    rw [h1] at h
    dsimp only at h
    induction h2 : conOf cls k' with
    | none => rw [h2] at h; injection h
    | some u =>
      rw [h2] at h
      dsimp only at h
      induction h3 : asIntArray u with
      | none => rw [h3] at h; injection h
      | some r =>
        exact match r, h3 with
        | (w, s, n), h3 => by
          rw [h3] at h
          injection h with h
          injection h with e1 e2
          subst e1
          subst e2
          refine ⟨rfl, w, s, ?_⟩
          rw [← asIntArray_eq h3]
          exact conOf_eq h2

theorem entry_inv {term : TerminatorKind}
    (h : siteOf cls term = some (.entry k len op dst t uw)) :
    ∃ a, term = .coreCall .sliceGetUncheckedIndex [a, op] dst (some t) uw ∧
      conArray cls a = some (k, len) := by
  induction term with
  | coreCall o ops d t' uw' =>
    induction o with
    | rangeNext =>
      exact match ops, t', h with
      | [a], some t', h => by
        unfold siteOf at h
        dsimp only at h
        induction hL : lentOf cls a with
        | none => rw [hL] at h; injection h
        | some j => rw [hL] at h; injection h with h; injection h
      | [_], none, h => by injection h
      | [], _, h => by injection h
      | _ :: _ :: _, _, h => by injection h
    | sliceGetUncheckedIndex =>
      exact match ops, t', h with
      | [a, i], some t', h => by
        unfold siteOf at h
        dsimp only at h
        induction hL : conArray cls a with
        | none => rw [hL] at h; injection h
        | some r =>
          exact match r, hL with
          | (k', n), hL => by
            rw [hL] at h
            injection h with h
            injection h with h1 h2 h3 h4 h5 h6
            subst h1
            subst h2
            subst h3
            subst h4
            subst h5
            subst h6
            exact ⟨a, rfl, hL⟩
      | [_, _], none, h => by injection h
      | [], _, h => by injection h
      | [_], _, h => by injection h
      | _ :: _ :: _ :: _, _, h => by injection h
    | _ => injection h
  | _ => injection h

/-- What `okTerm` says about a lookup. -/
theorem okLookup_inv {term : TerminatorKind} {w : IntWidth} {s : Bool}
    (hO : okTerm p T cls b term = true)
    (hS : siteOf cls term = some (.entry k len op dst t uw))
    (hk : Trusted.MirSemantics.getElem? cls k =
      some (.con (.array (.int w s) len))) :
    (∃ x mu, dst = ⟨x, []⟩ ∧
      Trusted.MirSemantics.getElem? cls x = some (.con (.int w s)) ∧
      Trusted.MirSemantics.getElem? b.locals k =
        some (.ref mu (.slice (.int w s)))) ∧
      len < Nat.pow 2 64 ∧ okOp cls b.locals op = true ∧
        isLive b t = true := by
  unfold okTerm at hO
  rw [hS] at hO
  have hO : ((okEntry cls b.locals k dst && Nat.blt len (Nat.pow 2 64)) &&
    (okOp cls b.locals op && isLive b t)) = true := hO
  have h1 := bool_and_left (bool_and_left hO)
  have h2 := bool_and_right hO
  refine ⟨?_, (nat_blt_iff _ _).mp (bool_and_right (bool_and_left hO)),
    bool_and_left h2, bool_and_right h2⟩
  exact match dst, h1 with
  | ⟨_, _ :: _⟩, h1 => by injection h1
  | ⟨x, []⟩, h1 => by
    unfold okEntry at h1
    dsimp only at h1
    induction h3 : conOf cls x with
    | none => rw [h3] at h1; injection h1
    | some e =>
      rw [h3] at h1
      dsimp only at h1
      unfold okTable at h1
      have h4 : conOf cls k = some (.array (.int w s) len) := by
        unfold conOf
        rw [nth_eq, hk]
      rw [nth_eq, h4] at h1
      induction h5 : Trusted.MirSemantics.getElem? b.locals k with
      | none => rw [h5] at h1; injection h1
      | some u =>
        rw [h5] at h1
        dsimp only at h1
        induction h6 : asSliceRef u with
        | none => rw [h6] at h1; injection h1
        | some r =>
          exact match r, h6 with
          | (mu, w', s'), h6 => by
            rw [h6] at h1
            have h7 := mirTy_beq_sound _ _ (bool_and_left h1)
            have h8 : e = .int w s := mirTy_beq_sound _ _ (bool_and_right h1)
            subst h8
            rw [asSliceRef_eq h6, ← h7]
            exact ⟨x, mu, rfl, conOf_eq h3, rfl⟩

/-- The value of an operand that is used has the type of the destination. -/
theorem use_ty {tys : List MirTy} {ls ls₁ : List LocalSlot} {m₁ : MemoryState}
    {d : MirTy} {v : Val}
    (h : evalRvalueV2 tys ls m d (.use op) [] = .ok (v, ls₁, m₁)) :
    evalOperandToSlotV2 tys ls m op = .ok (d, some v, ls₁, m₁) := by
  unfold evalRvalueV2 at h
  dsimp only at h
  induction hE : evalOperandToSlotV2 tys ls m op with
  | error e => rw [hE] at h; injection h
  | ok r =>
    exact match r, hE with
    | (t, o, l, mm), hE => by
      rw [hE] at h
      have h1 := ok_check h
      have h2 := h1.2
      induction o with
      | none => injection h2
      | some w =>
        injection h2 with h2
        injection h2 with e1 h2
        injection h2 with e2 e3
        rw [mirTy_beq_sound _ _ (bool_not_false_eq_true h1.1), e1, e2, e3]

/-- The first statement of the new blocks puts the index into local `z`. -/
theorem index_run {Rest : AllocId → Prop} {tys : List MirTy}
    {ls ls₁ : List LocalSlot} {frame : FrameState} {callers : List FrameState}
    {body : Body} {rest : List StatementKind} {m₁ : MemoryState} {v : Val}
    {τ : MirTy} {c : Cls} {z : LocalId} (hC : ClsOk cls tys)
    (hR : Rel Rest cls tys body.locals ls frame.locals m m')
    (hOp : okOp cls tys op = true)
    (h : evalOperandToSlotV2 tys ls m op = .ok (τ, some v, ls₁, m₁))
    (hA : At p frame body bb (.assign ⟨z, []⟩ (.use (genOp cls op)) :: rest))
    (hV : body.vtables = []) (hS : SafeFrom p ⟨frame :: callers, cm, m'⟩)
    (hz : Trusted.MirSemantics.getElem? body.locals z = some usizeTy)
    (hcz : cls.length = z)
    (hk : Trusted.MirSemantics.getElem? cls k = some c) (hc : c ≠ .same) :
    ∃ i l, i < Nat.pow 2 64 ∧ τ = usizeTy ∧ v = iteratorUsize i ∧ m₁ = m ∧
      Rel Rest cls tys body.locals ls₁ l m m' ∧
      Trusted.MirSemantics.getElem? l k =
        Trusted.MirSemantics.getElem? frame.locals k ∧
      Trusted.MirSemantics.getElem? l z =
        some (.immediate (some (iteratorUsize i))) ∧
      At p { frame with stmtIdx := frame.stmtIdx + 1, locals := l } body bb
        rest ∧
      evalStepV2 p ⟨frame :: callers, cm, m'⟩ =
        .step ⟨{ frame with stmtIdx := frame.stmtIdx + 1, locals := l } ::
          callers, cm, m'⟩ ∧
      SafeFrom p ⟨{ frame with stmtIdx := frame.stmtIdx + 1, locals := l } ::
        callers, cm, m'⟩ := by
  exact match stmt_inv hA rfl (fun k hk => hS.here k hk) with
  | ⟨s, he, hStep⟩ => by
    exact match assign_inv hV he with
    | ⟨d, dest, w, l, mm, l₂, m₂, h1, h2, h3, h4, h5⟩ => by
      rw [static_local, hz] at h1
      injection h1 with h1
      subst h1
      injection h2 with h2
      subst h2
      have h3 := use_ty h3
      have hE := op_sim hC hR hOp h h3
      have hV := hE.2.1 _ rfl
      injection hV with hV
      subst hV
      have hT := hE.1
      subst hT
      have hM := hE.2.2.1
      subst hM
      have hM := hE.2.2.2.1
      subst hM
      have hI : AllOpen l := fun k pl => hE.2.2.2.2.slots.noMem k pl
      have hKeep := genOp_keeps hOp (fun k pl => hR.slots.noMem k pl) h3 hk hc
      induction hs : Trusted.MirSemantics.getElem? l z with
      | none =>
        unfold writePlaceDestV2 at h4
        have h4 := (ok_check h4).2
        dsimp only at h4
        rw [hs] at h4
        injection h4
      | some sl =>
        exact match write_slot hs (fun pl hp => hI z pl (hp ▸ hs)) h4 with
        | ⟨e1, e2, e3⟩ => by
          subst e1
          subst h5
          exact match int_check_inv e2 with
          | ⟨bits, hb, hB⟩ => by
            subst hb
            have hBits : bits = BitVec.ofNat 128 bits.toNat :=
              (bitVec128_ofNat_toNat bits).symm
            have hLt : bits.toNat < Nat.pow 2 64 := by
              rw [← hB, Anneal.MirWp.toNat_truncateBits]
              exact Nat.mod_lt _ (by decide)
            have hkz : k ≠ z := Nat.ne_of_lt (hcz ▸ lt_of_getElem? hk)
            have hU : (.scalar ⟨.isize, false, bits⟩ : Val) =
                iteratorUsize bits.toNat := by
              unfold iteratorUsize
              rw [← hBits]
            rw [hU] at e3
            rw [hU]
            exact ⟨bits.toNat, l₂, hLt, rfl, rfl, rfl,
              hE.2.2.2.2.scratch hcz (e3.below (Nat.le_refl z))
                (e3.open (fun _ hE => by injection hE) hI),
              (e3.other hkz).trans hKeep, e3.here, hA.next l₂, hStep,
              hS.next hStep⟩

/-- Both sides read an entry of a constant array. -/
theorem lookup_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : SafeFrom (genProg p T) ⟨f' :: cs', cm, m'⟩)
    (hS : siteOf q.cs bb.terminator = some (.entry k len op dst t uw)) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hC := hT.here.classed
  have hV := (okBody_inv hT.here.ok).2.1
  have hV' : (genBody T i q.cs b).vtables = [] := hV
  exact match entry_inv hS with
  | ⟨a, ht, hA⟩ => by
    exact match conArray_inv hA with
    | ⟨hW, w, s, hk⟩ => by
      exact match okLookup_inv hT.here.term hS hk with
      | ⟨⟨x, mu, hx, hcx, hkt⟩, hn, hOp, hLive⟩ => by
        subst hx
        have hxz := lt_of_getElem? hcx
        rw [hC.len] at hxz
        exact match getElem?_of_lt hxz with
        | ⟨d, hd⟩ => by
          have hd' : Trusted.MirSemantics.getElem? (genLocals q.cs b) x =
            some (.int w s) := genLocals_get hC hcx hd
          have hkz : k < b.locals.length := lt_of_getElem? hkt
          have hk' : Trusted.MirSemantics.getElem? (genLocals q.cs b) k =
            some (.array (.int w s) len) := genLocals_get hC hk hkt
          have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx
              bb).terminator = .goto (b.basicBlocks.length + 3 * f.blockIdx) :=
            by
              change genTerm T q.cs _ _ bb.terminator = _
              unfold genTerm
              rw [hS]
          have hBlocks : newBlocks q.cs b.basicBlocks.length b.locals.length
              f.blockIdx bb = entryBlocks (b.basicBlocks.length +
                3 * f.blockIdx) b.locals.length k len (genOp q.cs op) ⟨x, []⟩ t
                  uw := by
            unfold newBlocks
            rw [hS]
          have hNew := fun {r : Nat} (hr : r < 3) =>
            genBody_new (T := T) (i := i) hT.here.left.block hS hr
          rw [hBlocks] at hNew
          have hH := (hNew (r := 0) (by decide)).1
          have hz : Trusted.MirSemantics.getElem? (genBody T i q.cs b).locals
              b.locals.length = some usizeTy := genLocals_new (r := 0) hC hH
          -- The start of one of the new blocks.
          have hAt := fun {l : List LocalSlot} {r : Nat} {bb' : BasicBlock}
              (hr : r < 3) (hB : Trusted.MirSemantics.getElem? (entryBlocks
                (b.basicBlocks.length + 3 * f.blockIdx) b.locals.length k len
                  (genOp q.cs op) ⟨x, []⟩ t uw) r = some bb') =>
            (⟨hT.here.right.code, (hNew hr).2.trans hB, rfl, Nat.zero_le _⟩ :
              At (genProg p T) { f' with
                locals := l
                blockIdx := b.basicBlocks.length + 3 * f.blockIdx + r
                stmtIdx := 0 } (genBody T i q.cs b) bb' bb'.statements)
          have st0 := step_goto (callers := cs') (cm := cm) (m := m')
            hT.here.right.term hG
          have s0 := hN'.next st0
          have a0 := hAt (l := f'.locals) (r := 0) (by decide) rfl
          exact match core_inv hT.here.left.term ht rfl hd hN with
          | ⟨args, l₂, m₂, h1, h2⟩ => by
            exact match args_cons h1 with
            | ⟨τ, va, l₁, m₁, rs, g1, g2, g3⟩ => by
              exact match args_cons g2 with
              | ⟨τ', vi, l₂', m₂', rs', g4, g5, g6⟩ => by
                injection g5 with g5
                injection g5 with e1 g5
                injection g5 with e2 e3
                subst e1
                subst e2
                subst e3
                subst g6
                subst g3
                exact match con_read hC.ok hT.rel hk hW g1 with
                | ⟨c1, c2, c3, v₀, c4, c5⟩ => by
                  subst c2
                  have hTy := getElem_inj c1 hkt
                  subst hTy
                  exact match index_run (rest := _) hC.ok c3 hOp g4 a0 hV' s0
                      hz hC.len hk (fun hE => by injection hE) with
                  | ⟨j, l, i1, i2, i3, i4, i5, i6, i7, a1, st1, s1⟩ => by
                    subst i2
                    subst i3
                    subst i4
                    rw [coreExec_run rfl, hV] at h2
                    have hSlice : ∃ pt, va = .slicePtr pt (UInt64.ofNat len) :=
                      by
                        exact match c5 with
                        | ⟨_, _, pt, .inl hE, _⟩ => by
                          subst hE
                          exact absurd h2 (hN .unsupported)
                        | ⟨_, _, pt, .inr ⟨_, _, hE, hE'⟩, _⟩ => by
                          injection hE with _ hE
                          subst hE
                          exact ⟨pt, hE'⟩
                    exact match hSlice with
                    | ⟨pt, hE⟩ => by
                      subst hE
                      exact match unchecked_run (vt := []) (m := m₂') (mu := mu)
                          (p := pt) (len := UInt64.ofNat len) (w := w) (g := s)
                          d i1 with
                      | .inl ⟨e, hR⟩ => by
                        rw [hR] at h2
                        exact absurd h2 (hN e)
                      | .inr ⟨hj, qt, hR, hq⟩ => by
                        rw [hR] at h2
                        exact match c5.entry hn hj hq with
                        | ⟨hj, vs, y, k1, k2, k3, k4⟩ => by
                          subst k1
                          exact match check_run a1 rfl hV'
                              (fun k pl => i5.slots.noMem k pl) s1 hz i7 hn hj
                            with
                          | ⟨l₃, st2, h3, i8⟩ => by
                            have hk₃ : Trusted.MirSemantics.getElem? l₃ k =
                                some (.immediate (some (.array vs))) :=
                              (h3.other (Nat.ne_of_lt (Nat.lt_of_lt_of_le hkz
                                (Nat.le_add_right _ 2)))).trans (i6.trans c4)
                            have hz₃ : Trusted.MirSemantics.getElem? l₃
                                b.locals.length = _ :=
                              (h3.other (Nat.ne_of_lt (Nat.lt_succ_of_lt
                                (Nat.lt_succ_self _)))).trans i7
                            exact match read_run (callers := cs') (cm := cm)
                                (hAt (l := l₃) (r := 1) (by decide) rfl) hV' i8
                                (safe_steps s1 st2) (index_read (m := m') hk'
                                  hk₃ hz hz₃ k2 hn hj k3) with
                            | ⟨d', l₄, f1, f2, st3⟩ => by
                              have hE := getElem_inj f1 hd'
                              subst hE
                              unfold coreOut at h2
                              dsimp only at h2
                              induction hWr : writePlaceV2 b.locals l₂' m₂'
                                  ⟨x, []⟩ d (.ptr qt) with
                              | error e =>
                                rw [hWr] at h2
                                exact absurd h2 (hN e)
                              | ok r =>
                                exact match r, hWr with
                                | (l₅, m₅), hWr => by
                                  rw [hWr] at h2
                                  have hR₃ := i5.scratch hC.len
                                    (h3.below (Nat.le_add_right _ 2)) i8
                                  exact match hR₃.write_con hcx k4 hWr f2 with
                                  | ⟨hU, e1, _⟩ => by
                                    subst e1
                                    exact .on h2 ⟨_, st0, steps_append
                                      (one_step st1) (steps_append st2 st3)⟩
                                        (hT.jump hLive hU Stays.refl rfl)

end

end Anneal.EquivV2.Direct
