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
public import Anneal.EquivV2.Direct.Steps

public section

/-!
# The new blocks for `next` (`Anneal.EquivV2.Direct.RangeRun`)

What the blocks of `rangeBlocks` do with a range that is the value of a local.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-! ## Values -/

theorem trunc_usize {n : Nat} (h : n < Nat.pow 2 64) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_ofNat_of_lt .isize h

theorem bits_usize {n : Nat} (h : n < Nat.pow 2 64) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

/-- Comparing two `usize` values. -/
theorem lt_usize {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .lt (iteratorUsize a) (iteratorUsize b) =
      .ok (.bool (Nat.blt a b)) := by
  have h := evalBinOp_lt (trunc_usize ha) (trunc_usize hb)
  rw [bits_usize ha, bits_usize hb] at h
  exact h

/-- Adding one to a `usize` value that is not the largest one. -/
theorem add_one {n : Nat} (h : n + 1 < Nat.pow 2 64) :
    evalBinOp .add (iteratorUsize n) (iteratorUsize 1) =
      .ok (iteratorUsize (n + 1)) := by
  have h0 : n < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self n) h
  have h1 : (1 : Nat) < Nat.pow 2 64 := by decide
  have hE := Anneal.MirWp.evalBinOp_unsigned_add .isize (BitVec.ofNat 128 n)
    (BitVec.ofNat 128 1)
  rw [decodeScalar_unsigned (trunc_usize h0),
    decodeScalar_unsigned (trunc_usize h1), bits_usize h0, bits_usize h1] at hE
  have hB : bvOfInt 128 (Int.ofNat n + Int.ofNat 1) =
      BitVec.ofNat 128 (n + 1) := by
    change BitVec.ofNat 128 (Nat.mod (n + 1) (Nat.pow 2 128)) = _
    rw [nat_mod_eq_of_lt (Nat.lt_trans h (by decide))]
  rw [hB, trunc_usize h] at hE
  exact hE

/-! ## Operands -/

section
variable {p : Program} {frame : FrameState} {callers : List FrameState}
  {body : Body} {bb : BasicBlock} {m m₁ : MemoryState} {cm : CallerMemory}
  {tys : List MirTy} {ls ls₁ : List LocalSlot} {k : LocalId} {t : MirTy}
  {o : Option Val}

/-- No local is in memory. -/
@[expose] def AllOpen (ls : List LocalSlot) : Prop :=
  ∀ (k : LocalId) (pl : MemPlace),
    Trusted.MirSemantics.getElem? ls k ≠ some (.indirect pl)

theorem SetAt.open {s : LocalSlot} (hl : SetAt ls k s ls₁)
    (hs : ∀ pl, s ≠ .indirect pl) (hI : AllOpen ls) : AllOpen ls₁ := by
  intro j pl hj
  cases hb : Nat.beq j k with
  | true =>
    have hE := nat_eq_of_beq hb
    subst hE
    rw [hl.here] at hj
    injection hj with hj
    exact hs pl hj
  | false =>
    rw [hl.other (fun hc => by
      rw [hc, nat_beq_refl] at hb
      injection hb)] at hj
    exact hI j pl hj

/-- Reading a whole local that is not in memory. -/
theorem copy_inv {s : LocalSlot}
    (hs : Trusted.MirSemantics.getElem? ls k = some s) (hI : AllOpen ls)
    (h : evalOperandToSlotV2 tys ls m (copyOf k) = .ok (t, o, ls₁, m₁)) :
    Trusted.MirSemantics.getElem? tys k = some t ∧ s = .immediate o ∧
      ls₁ = ls ∧ m₁ = m := by
  have h : readPlaceV2 tys ls m false ⟨k, []⟩ = _ := h
  exact match read_open (hI k) h with
  | ⟨u, hu⟩ => by
    have hE := getElem_inj hs hu
    subst hE
    rw [readPlace_imm m false hs] at h
    cases ht : Trusted.MirSemantics.getElem? tys k with
    | none => rw [ht] at h; injection h
    | some t' =>
      rw [ht] at h
      have h := (ok_check h).2
      injection h with h
      injection h with e1 h
      injection h with e2 h
      injection h with e3 e4
      subst e1
      subst e2
      exact ⟨rfl, rfl, e3.symm, e4.symm⟩

/-- Reading the ends of a range. -/
theorem range_field {lo hi : UInt64}
    (ht : Trusted.MirSemantics.getElem? tys k = some rangeTy)
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.range lo hi)))) :
    evalOperandToSlotV2 tys ls m (.copy ⟨k, [.field 0 usizeTy]⟩) =
        .ok (usizeTy, some (iteratorUsize lo.toNat), ls, m) ∧
      evalOperandToSlotV2 tys ls m (.copy ⟨k, [.field 1 usizeTy]⟩) =
        .ok (usizeTy, some (iteratorUsize hi.toNat), ls, m) := by
  have hLo : iteratorUsize lo.toNat = .scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 lo.toNat)⟩ := by
    rw [trunc_usize (u64_toNat_lt lo)]
    rfl
  have hHi : iteratorUsize hi.toNat = .scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 hi.toNat)⟩ := by
    rw [trunc_usize (u64_toNat_lt hi)]
    rfl
  rw [hLo, hHi]
  constructor
  · change readPlaceV2 tys ls m false ⟨k, [.field 0 usizeTy]⟩ = _
    unfold readPlaceV2
    rw [ht, hs]
    rfl
  · change readPlaceV2 tys ls m false ⟨k, [.field 1 usizeTy]⟩ = _
    unfold readPlaceV2
    rw [ht, hs]
    rfl

/-- The start of a range that has no value cannot be read. -/
theorem range_none {v : Val}
    (ht : Trusted.MirSemantics.getElem? tys k = some rangeTy)
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate none)) :
    evalOperandToSlotV2 tys ls m (.copy ⟨k, [.field 0 usizeTy]⟩) ≠
      .ok (t, some v, ls₁, m₁) := by
  intro h
  have h : readPlaceV2 tys ls m false ⟨k, [.field 0 usizeTy]⟩ = _ := h
  unfold readPlaceV2 at h
  rw [ht, hs] at h
  injection h

/-- The value of an operand that is known. -/
theorem use_known {op : Operand} {w v : Val} {d : MirTy}
    (h : evalOperandToSlotV2 tys ls m op = .ok (t, some w, ls, m))
    (h' : evalRvalueV2 tys ls m d (.use op) [] = .ok (v, ls₁, m₁)) :
    v = w ∧ ls₁ = ls ∧ m₁ = m := by
  exact match use_inv (.inl h') with
  | ⟨t', h'⟩ => by
    rw [h] at h'
    injection h' with h'
    injection h' with _ h'
    injection h' with e1 h'
    injection h' with e2 e3
    injection e1 with e1
    exact ⟨e1.symm, e2.symm, e3.symm⟩

/-! ## Statements -/

/-- What an assignment to a whole local did, if its right-hand side has the
value `w` and changes nothing else. -/
theorem assign_run {rest : List StatementKind} {rv : Rvalue} {w : Val}
    (hA : At p frame body bb (.assign ⟨k, []⟩ rv :: rest))
    (hV : body.vtables = []) (hI : AllOpen frame.locals)
    (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (hE : ∀ {d : MirTy} {v : Val} {ls₁ : List LocalSlot} {m₁ : MemoryState},
      evalRvalueV2 body.locals frame.locals m d rv [] = .ok (v, ls₁, m₁) →
        v = w ∧ ls₁ = frame.locals ∧ m₁ = m) :
    ∃ d ls₁, Trusted.MirSemantics.getElem? body.locals k = some d ∧
      writePlaceDestV2 frame.locals m (.local k) d w = .ok (ls₁, m) ∧
      SetAt frame.locals k (.immediate (some w)) ls₁ ∧ AllOpen ls₁ ∧
      At p { frame with stmtIdx := frame.stmtIdx + 1, locals := ls₁ } body bb
        rest ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step ⟨{ frame with stmtIdx := frame.stmtIdx + 1, locals := ls₁ } ::
          callers, cm, m⟩ ∧
      SafeFrom p ⟨{ frame with stmtIdx := frame.stmtIdx + 1, locals := ls₁ } ::
        callers, cm, m⟩ := by
  exact match stmt_inv hA rfl (fun k hk => hS.here k hk) with
  | ⟨s, he, hStep⟩ => by
    exact match assign_inv hV he with
    | ⟨d, dest, v, l, mm, ls₂, m₂, h1, h2, h3, h4, h5⟩ => by
      rw [static_local] at h1
      injection h2 with h2
      subst h2
      have hR := hE h3
      rw [hR.1, hR.2.1, hR.2.2] at h4
      cases hs : Trusted.MirSemantics.getElem? frame.locals k with
      | none =>
        unfold writePlaceDestV2 at h4
        have h4 := (ok_check h4).2
        dsimp only at h4
        rw [hs] at h4
        injection h4
      | some sl =>
        have hW := write_slot hs (fun pl hp => hI k pl (hp ▸ hs)) h4
        have hE := hW.1
        subst hE
        subst h5
        exact ⟨d, ls₂, h1, h4, hW.2.2,
          hW.2.2.open (fun _ hE => by injection hE) hI, hA.next ls₂, hStep,
          hS.next hStep⟩

/-! ## Blocks -/

/-- Both lists have the same slots for the locals below `z`. -/
@[expose] def SameBelow (z : LocalId) (ls ls₁ : List LocalSlot) : Prop :=
  ∀ {x : LocalId}, x < z → Trusted.MirSemantics.getElem? ls₁ x =
    Trusted.MirSemantics.getElem? ls x

theorem SetAt.below {s : LocalSlot} {z : LocalId} (hl : SetAt ls k s ls₁)
    (hk : z ≤ k) : SameBelow z ls ls₁ :=
  fun {_} hx => hl.other fun hE =>
    absurd (Nat.lt_of_lt_of_le hx hk) (hE ▸ Nat.lt_irrefl _)

theorem SameBelow.trans {z : LocalId} {ls₂ : List LocalSlot}
    (h : SameBelow z ls ls₁) (h' : SameBelow z ls₁ ls₂) : SameBelow z ls ls₂ :=
  fun hx => (h' hx).trans (h hx)

theorem steps_append : ∀ {n n' : Nat} {s s' s'' : State},
    StepsTo p n s s' → StepsTo p n' s' s'' → StepsTo p (n' + n) s s''
  | 0, _, _, _, _, h, h' => by
    have h : _ = _ := h
    subst h
    exact h'
  | _ + 1, _, _, _, _, ⟨u, hu, hr⟩, h' => ⟨u, hu, steps_append hr h'⟩

theorem safe_steps : ∀ {n : Nat} {s s' : State}, SafeFrom p s →
    StepsTo p n s s' → SafeFrom p s'
  | 0, _, _, hS, h => by
    have h : _ = _ := h
    subst h
    exact hS
  | _ + 1, _, _, hS, ⟨_, hu, hr⟩ => safe_steps (hS.next hu) hr

/-- The first new block reads the ends `lo` and `hi` of the range in local `j`,
and compares them. -/
theorem head_run {n : Nat} {j z : LocalId} {lo hi : UInt64}
    {rest : List BasicBlock} {dst : Place} {tgt : BasicBlockId}
    (hB : rangeBlocks n z j dst tgt = bb :: rest)
    (hA : At p frame body bb bb.statements) (hV : body.vtables = [])
    (hI : AllOpen frame.locals) (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (hz : Trusted.MirSemantics.getElem? body.locals z = some usizeTy)
    (hj : Trusted.MirSemantics.getElem? body.locals j = some rangeTy)
    (hjz : j < z)
    (hs : Trusted.MirSemantics.getElem? frame.locals j =
      some (.immediate (some (.range lo hi)))) :
    ∃ ls₁, StepsTo p 4 ⟨frame :: callers, cm, m⟩
        (jumpState frame callers ls₁ m cm
          (match Nat.blt lo.toNat hi.toNat with
            | true => n + 1
            | false => n + 2)) ∧
      SameBelow z frame.locals ls₁ ∧ AllOpen ls₁ ∧
      Trusted.MirSemantics.getElem? ls₁ z =
        some (.immediate (some (iteratorUsize lo.toNat))) ∧
      Trusted.MirSemantics.getElem? ls₁ (z + 1) =
        some (.immediate (some (iteratorUsize hi.toNat))) := by
  unfold rangeBlocks at hB
  injection hB with hB _
  subst hB
  -- The start of the range.
  exact match assign_run hA hV hI hS
      (fun h => use_known (range_field (m := m) hj hs).1 h) with
  | ⟨_, l₁, _, _, h1, i1, a1, st1, s1⟩ => by
    have hs1 : Trusted.MirSemantics.getElem? l₁ j = _ :=
      (h1.other (Nat.ne_of_lt hjz)).trans hs
    -- The end of the range.
    exact match assign_run a1 hV i1 s1
        (fun h => use_known (range_field (m := m) hj hs1).2 h) with
    | ⟨_, l₂, _, _, h2, i2, a2, st2, s2⟩ => by
      have hz2 : Trusted.MirSemantics.getElem? l₂ z = _ :=
        (h2.other (Nat.ne_of_lt (Nat.lt_succ_self z))).trans h1.here
      -- The comparison.
      have hCmp : ∀ {d : MirTy} {v : Val} {l : List LocalSlot}
          {mm : MemoryState}, evalRvalueV2 body.locals l₂ m d
            (.binaryOp .lt (copyOf z) (copyOf (z + 1))) [] = .ok (v, l, mm) →
          v = .bool (Nat.blt lo.toNat hi.toNat) ∧ l = l₂ ∧ mm = m := by
        intro d v l mm h
        exact match binary_inv (fun hE => by injection hE) (fun hE => by
            have hT := (copy_inv hz2 i2 hE).1
            rw [hz] at hT
            injection hT with hT
            rw [← hT]
            rfl) h with
        | ⟨x, l', mm', y, g1, g2, g3⟩ => by
          exact match prim_inv g1, prim_inv g2 with
          | ⟨_, g1⟩, ⟨_, g2⟩ => by
            have e1 := copy_inv hz2 i2 g1
            have hE := e1.2.2.1
            subst hE
            have hE := e1.2.2.2
            subst hE
            have e2 := copy_inv h2.here i2 g2
            have hx := e1.2.1
            have hy := e2.2.1
            injection hx with hx
            injection hx with hx
            injection hy with hy
            injection hy with hy
            subst hx
            subst hy
            rw [lt_usize (u64_toNat_lt lo) (u64_toNat_lt hi)] at g3
            injection g3 with g3
            exact ⟨g3.symm, e2.2.2⟩
      exact match assign_run a2 hV i2 s2 (fun h => hCmp h) with
      | ⟨_, l₃, _, _, h3, i3, a3, st3, s3⟩ => by
        have hz3 : Trusted.MirSemantics.getElem? l₃ z = _ :=
          (h3.other (Nat.ne_of_lt (Nat.lt_succ_of_lt
            (Nat.lt_succ_self z)))).trans hz2
        have hz3' : Trusted.MirSemantics.getElem? l₃ (z + 1) = _ :=
          (h3.other (Nat.ne_of_lt (Nat.lt_succ_self (z + 1)))).trans h2.here
        -- The branch.
        exact match switch_run a3.term rfl (fun k hk => s3.here k hk) with
        | ⟨v, l, mm, t, g1, g2, g3⟩ => by
          exact match prim_inv g1 with
          | ⟨_, g1⟩ => by
            have e := copy_inv h3.here i3 g1
            have hE := e.2.2.1
            subst hE
            have hE := e.2.2.2
            subst hE
            have hv := e.2.1
            injection hv with hv
            injection hv with hv
            subst hv
            have ht : t = (match Nat.blt lo.toNat hi.toNat with
                | true => n + 1
                | false => n + 2) := by
              cases hB : Nat.blt lo.toNat hi.toNat with
              | true =>
                rw [hB] at g2
                have g2 : (.ok (n + 1) : Except FaultKind BasicBlockId) =
                  .ok t := g2
                injection g2 with g2
                exact g2.symm
              | false =>
                rw [hB] at g2
                have g2 : (.ok (n + 2) : Except FaultKind BasicBlockId) =
                  .ok t := g2
                injection g2 with g2
                exact g2.symm
            subst ht
            exact ⟨l, ⟨_, st1, _, st2, _, st3, _, g3, rfl⟩,
              SameBelow.trans (SameBelow.trans (h1.below (Nat.le_refl z))
                (h2.below (Nat.le_succ z)))
                  (h3.below (Nat.le_add_right z 2)),
              i3, hz3, hz3'⟩

/-- The second new block writes the next range to local `j`, and its old start
to `k`. -/
theorem some_run {n : Nat} {j z : LocalId} {lo hi : UInt64}
    {tgt : BasicBlockId}
    (hB : (rangeBlocks n z j ⟨k, []⟩ tgt).drop 1 = bb :: [⟨[.assign ⟨k, []⟩
      (.aggregateOption 0 usizeTy none)], .goto tgt, false⟩])
    (hA : At p frame body bb bb.statements) (hV : body.vtables = [])
    (hI : AllOpen frame.locals) (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (hz : Trusted.MirSemantics.getElem? body.locals z = some usizeTy)
    (hjz : j < z) (hLt : Nat.blt lo.toNat hi.toNat = true)
    (hs : Trusted.MirSemantics.getElem? frame.locals z =
      some (.immediate (some (iteratorUsize lo.toNat))))
    (hs' : Trusted.MirSemantics.getElem? frame.locals (z + 1) =
      some (.immediate (some (iteratorUsize hi.toNat)))) :
    ∃ d ls₁ ls₂ ls₃, SameBelow z frame.locals ls₁ ∧ AllOpen ls₁ ∧
      SetAt ls₁ j (.immediate (some (.range (UInt64.ofNat (lo.toNat + 1)) hi)))
        ls₂ ∧
      Trusted.MirSemantics.getElem? body.locals k = some d ∧
      writePlaceDestV2 ls₂ m (.local k) d
        (.optionVal (some (iteratorUsize lo.toNat))) = .ok (ls₃, m) ∧
      StepsTo p 4 ⟨frame :: callers, cm, m⟩
        (jumpState frame callers ls₃ m cm tgt) := by
  unfold rangeBlocks at hB
  have hB : (_ :: _ : List BasicBlock) = bb :: _ := hB
  injection hB with hB _
  subst hB
  have hSucc : lo.toNat + 1 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ((nat_blt_iff _ _).mp hLt))
      (u64_toNat_lt hi)
  -- The next start.
  have hAdd : ∀ {d : MirTy} {v : Val} {l : List LocalSlot} {mm : MemoryState},
      evalRvalueV2 body.locals frame.locals m d (.binaryOp .add (copyOf z)
        (.constant ⟨usizeTy, .scalar 1⟩)) [] = .ok (v, l, mm) →
      v = iteratorUsize (lo.toNat + 1) ∧ l = frame.locals ∧ mm = m := by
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
        have g2 : (.ok (usizeTy, some (iteratorUsize 1), frame.locals, mm') :
          Except FaultKind (MirTy × Option Val × List LocalSlot ×
            MemoryState)) = _ := g2
        injection g2 with g2
        injection g2 with _ g2
        injection g2 with hy g2
        injection g2 with e2 e3
        injection hy with hy
        subst hy
        rw [add_one hSucc] at g3
        injection g3 with g3
        exact ⟨g3.symm, e2.symm, e3.symm⟩
  exact match assign_run hA hV hI hS (fun h => hAdd h) with
  | ⟨_, l₁, _, _, h1, i1, a1, st1, s1⟩ => by
    have hz1 : Trusted.MirSemantics.getElem? l₁ z = _ :=
      (h1.other (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt
        (Nat.lt_succ_self z))))).trans hs
    have hz1' : Trusted.MirSemantics.getElem? l₁ (z + 1) = _ :=
      (h1.other (Nat.ne_of_lt (Nat.lt_succ_of_lt
        (Nat.lt_succ_self (z + 1))))).trans hs'
    -- The next range.
    have hRange : ∀ {d : MirTy} {v : Val} {l : List LocalSlot}
        {mm : MemoryState}, evalRvalueV2 body.locals l₁ m d
          (.aggregateRange usizeTy (copyOf (z + 3)) (copyOf (z + 1))) [] =
            .ok (v, l, mm) →
        v = .range (UInt64.ofNat (lo.toNat + 1)) hi ∧ l = l₁ ∧ mm = m := by
      intro d v l mm h
      unfold evalRvalueV2 at h
      dsimp only [usizeTy] at h
      have h := (ok_check h).2
      cases hE : evalOperandToSlotV2 body.locals l₁ m (copyOf (z + 3)) with
      | error e => rw [hE] at h; injection h
      | ok q =>
        exact match q, hE with
        | (t, o, l', mm'), hE => by
          have e1 := copy_inv h1.here i1 hE
          have hx := e1.2.1
          injection hx with hx
          subst hx
          rw [hE] at h
          have hE := e1.2.2.1
          subst hE
          have hE := e1.2.2.2
          subst hE
          have hT : t = .int .isize false ∨ ∀ {A : Prop}, A := by
            cases t with
            | int w s =>
              cases w <;> cases s <;>
                first | exact .inl rfl | (dsimp only at h; injection h)
            | _ => dsimp only at h; injection h
          induction hT with
          | inr hT => exact hT
          | inl hT =>
            subst hT
            dsimp only [iteratorUsize] at h
            cases hE : evalOperandToSlotV2 body.locals l' mm'
                (copyOf (z + 1)) with
            | error e => rw [hE] at h; injection h
            | ok q =>
              exact match q, hE with
              | (t, o, l'', mm''), hE => by
                have e2 := copy_inv hz1' i1 hE
                have hy := e2.2.1
                injection hy with hy
                subst hy
                rw [hE] at h
                have hT : t = .int .isize false ∨ ∀ {A : Prop}, A := by
                  cases t with
                  | int w s =>
                    cases w <;> cases s <;>
                      first | exact .inl rfl | (dsimp only at h; injection h)
                  | _ => dsimp only at h; injection h
                induction hT with
                | inr hT => exact hT
                | inl hT =>
                  subst hT
                  dsimp only [iteratorUsize] at h
                  rw [bits_usize hSucc, bits_usize (u64_toNat_lt hi),
                    uint64_ofNat_toNat] at h
                  injection h with h
                  injection h with e3 h
                  injection h with e4 e5
                  exact ⟨e3.symm, e4.symm.trans e2.2.2.1,
                    e5.symm.trans e2.2.2.2⟩
    exact match assign_run a1 hV i1 s1 (fun h => hRange h) with
    | ⟨_, l₂, _, _, h2, i2, a2, st2, s2⟩ => by
      have hz2 : Trusted.MirSemantics.getElem? l₂ z = _ :=
        (h2.other (Nat.ne_of_gt hjz)).trans hz1
      -- The result.
      have hSome : ∀ {d : MirTy} {v : Val} {l : List LocalSlot}
          {mm : MemoryState}, evalRvalueV2 body.locals l₂ m d
            (.aggregateOption 1 usizeTy (some (copyOf z))) [] =
              .ok (v, l, mm) →
          v = .optionVal (some (iteratorUsize lo.toNat)) ∧ l = l₂ ∧
            mm = m := by
        intro d v l mm h
        unfold evalRvalueV2 at h
        have h := (ok_check h).2
        have h : ((match evalOperandToSlotV2 body.locals l₂ m (copyOf z) with
          | .error k => .error k
          | .ok (t, some w, l', mm') =>
            if (!MirTy.beq t usizeTy || !checkValV2 w usizeTy) = true then
              .error .unsupported
            else .ok (.optionVal (some w), l', mm')
          | .ok (_, none, _, _) => .error .undefined) : Except FaultKind
            (Val × List LocalSlot × MemoryState)) = .ok (v, l, mm) := h
        cases hE : evalOperandToSlotV2 body.locals l₂ m (copyOf z) with
        | error e => rw [hE] at h; injection h
        | ok q =>
          exact match q, hE with
          | (t, o, l', mm'), hE => by
            have e1 := copy_inv hz2 i2 hE
            have hx := e1.2.1
            injection hx with hx
            subst hx
            rw [hE] at h
            have h := (ok_check h).2
            injection h with h
            injection h with e3 h
            injection h with e4 e5
            exact ⟨e3.symm, e4.symm.trans e1.2.2.1, e5.symm.trans e1.2.2.2⟩
      exact match assign_run a2 hV i2 s2 (fun h => hSome h) with
      | ⟨d, l₃, hd, hW, _, i3, a3, st3, _⟩ =>
        ⟨d, l₁, l₂, l₃, h1.below (Nat.le_add_right z 3), i1, h2, hd, hW,
          ⟨_, st1, _, st2, _, st3, _, step_goto a3.term rfl, rfl⟩⟩

/-- The third new block writes `None` to `k`. -/
theorem none_run {tgt : BasicBlockId} {c : Bool}
    (hA : At p frame body ⟨[.assign ⟨k, []⟩ (.aggregateOption 0 usizeTy none)],
      .goto tgt, c⟩ [.assign ⟨k, []⟩ (.aggregateOption 0 usizeTy none)])
    (hV : body.vtables = []) (hI : AllOpen frame.locals)
    (hS : SafeFrom p ⟨frame :: callers, cm, m⟩) :
    ∃ d ls₁, Trusted.MirSemantics.getElem? body.locals k = some d ∧
      writePlaceDestV2 frame.locals m (.local k) d (.optionVal none) =
        .ok (ls₁, m) ∧
      StepsTo p 2 ⟨frame :: callers, cm, m⟩
        (jumpState frame callers ls₁ m cm tgt) := by
  have hNone : ∀ {d : MirTy} {v : Val} {l : List LocalSlot} {mm : MemoryState},
      evalRvalueV2 body.locals frame.locals m d
        (.aggregateOption 0 usizeTy none) [] = .ok (v, l, mm) →
      v = .optionVal none ∧ l = frame.locals ∧ mm = m := by
    intro d v l mm h
    unfold evalRvalueV2 at h
    have h := (ok_check h).2
    injection h with h
    injection h with e3 h
    injection h with e4 e5
    exact ⟨e3.symm, e4.symm, e5.symm⟩
  exact match assign_run hA hV hI hS (fun h => hNone h) with
  | ⟨d, l₁, hd, hW, _, _, a1, st1, _⟩ =>
    ⟨d, l₁, hd, hW, ⟨_, st1, _, step_goto a1.term rfl, rfl⟩⟩

end

end Anneal.EquivV2.Direct
