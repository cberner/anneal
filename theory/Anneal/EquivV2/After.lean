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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Changes
public import Anneal.EquivV2.Effect
public import Anneal.EquivV2.Inv
public import Anneal.EquivV2.Keys
public import Anneal.EquivV2.Loads
public import Anneal.EquivV2.Normal

public section

/-!
# The table after a change of memory (`Anneal.EquivV2.After`)

An effect changes at most the allocation in its `Foot`. A field that was read
from another allocation keeps its value, so a load that one body moved out of a
loop is still equal to the loads in the loop of the other body.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- What an effect changes in the memory that existed before:
- `new`: nothing.
- `own k`: at most the local at the address in entry `k`.
- `apart y`: at most one allocation, and entry `y` does not point into it.
- `one`: at most one allocation.
- `any`: more than that, or it is not known. -/
inductive Foot where
  | new
  | own (k : Nat)
  | apart (y : Nat)
  | one
  | any

/-- The change from `m` to `m'` is not larger than the footprint. -/
@[expose] def Foot.Ok (ρ : List LocalSlot) (m m' : MemoryState) : Foot → Prop
  | .new => Changes none m m'
  | .own k => ∃ b, Changes b m m' ∧ ∀ {a : AllocId}, b = some a → ∃ p,
      Trusted.MirSemantics.getElem? ρ k = some (.indirect p) ∧ p.allocId = a
  | .apart y => ∃ b w, Changes b m m' ∧
      Trusted.MirSemantics.getElem? ρ y = some (.immediate (some w)) ∧
        ∀ {a : AllocId}, homeOf w = some a → b ≠ some a
  | .one => ∃ b, Changes b m m'
  | .any => True

/-- The elements of a `Vec` of integers. -/
@[expose] def isIntVec : MirTy → Bool
  | .vec (.int _ _) => true
  | _ => false

/-- The footprint of a store through the pointer in entry `q`. An element of a
`Vec` is not in the allocation of the `Vec` itself. -/
@[expose] noncomputable def storeFoot (es : List Entry) (q : Nat) : Foot :=
  match valueAt es q with
  | some e =>
    match e.call with
    | some (.vecIndexMut, as) =>
      match firstArg as with
      | some y =>
        match refAt es y with
        | some pt =>
          match isIntVec pt with
          | true => .apart y
          | false => .one
        | none => .one
      | none => .one
    | _ => .one
  | none => .one

/-- Whether an operation, whose argument has type `t`, is a step of an iterator
that changes only the iterator. -/
@[expose] noncomputable def steps (op : CoreCallOp) (t : MirTy) : Bool :=
  match pointee t with
  | some t =>
    !isBufferCursorV2 t &&
      match op with
      | .rangeNext => isRange t
      | .sliceNext => true
      | _ => false
  | none => false

/-- The footprint of a core operation. -/
@[expose] noncomputable def coreFoot (es : List Entry) (op : CoreCallOp)
    (as : List Operand) : Foot :=
  match firstArg as with
  | some r =>
    match valueAt es r with
    | some e =>
      match steps op e.ty, refersTo e with
      | true, some k =>
        match nth es k with
        | some l =>
          match l.mem with
          | true => .own k
          | false => .any
        | none => .any
      | _, _ => .any
    | none => .any
  | none => .any

/-- The footprint of a store to a place that is not a whole local. -/
@[expose] noncomputable def partFoot (es : List Entry) (q : Nat)
    (ps : List ProjectionElem) : Foot :=
  match nth es q, rnProjs (ownRen es) ps with
  | some e, some _ =>
    match viaPointer ps || e.mem with
    | true =>
      match afterDeref ps with
      | some [] => storeFoot es q
      | _ => .one
    | false => .any
  | _, _ => .any

/-- The footprint of an effect. -/
@[expose] noncomputable def footOf (es : List Entry) : Eff → Foot
  | .dealloc k => .own k
  | .alloc _ c =>
    match refConstOk c with
    | true => .new
    | false => .any
  | .promote _ none => .new
  | .promote _ (some i) =>
    match valueAt es i with
    | some _ => .new
    | none => .any
  | .store dst _ _ =>
    match dst.projection with
    | [] => .own dst.localId
    | p :: ps => partFoot es dst.localId (p :: ps)
  | .core op as _ => coreFoot es op as

/-- The entry through which the pointer in entry `x` was borrowed. Both point
into the same allocation. -/
@[expose] noncomputable def rootStep (es : List Entry) (x : Nat) : Option Nat :=
  match valueAt es x with
  | some e =>
    match borrows e with
    | some (z, ps) =>
      match refAt es z with
      | some pt =>
        match !isUnsizedTy pt && noIndex ps with
        | true => some z
        | false => none
      | none => none
    | none => none
  | none => none

/-- The entry that the pointer in entry `x` goes back to, through at most 8
borrows. -/
@[expose] noncomputable def rootOf (es : List Entry) (x : Nat) : Nat :=
  follow (rootStep es) 8 x

/-- Whether a field that is read through entry `x` is not changed. -/
@[expose] noncomputable def isApart (es : List Entry) (x : Nat) : Foot → Bool
  | .new | .own _ => true
  | .apart y => Nat.beq (rootOf es y) (rootOf es x)
  | .one | .any => false

/-- Whether the load that computes `e` reads nothing that changes. -/
@[expose] noncomputable def loadStays (es : List Entry) (F : Foot)
    (e : Entry) : Bool :=
  match e.key with
  | some (rv, false) =>
    match reads rv with
    | some (x, ps) =>
      match valueAt es x with
      | some p =>
        match p.fact, pointee p.ty with
        | .outside, some pt => isApart es x F && readsPointee pt ps
        | _, _ => false
      | none => false
    | none => false
  | _ => false

/-- What is left of the table after a change with this footprint. -/
@[expose] noncomputable def afterFoot (es : List Entry) (F : Foot) :
    List Entry :=
  match F with
  | .any => forget es
  | F => es.map (fun e => keepKey true (loadStays es F e) (pureCall es e) e)

/-- The table after an effect. A new value has the last entry. -/
@[expose] noncomputable def afterEff (es : List Entry) (e : Eff) :
    List Entry :=
  match e.made with
  | some (t, b) => afterFoot es (footOf es e) ++ [⟨t, b, none, .none, none⟩]
  | none => afterFoot es (footOf es e)

section
variable {vt : List VTableDesc} {m m' : MemoryState} {τ : List MirTy}
  {ρ : List LocalSlot} {es : List Entry}

/-- A pointer that is borrowed through a reference points into the same
allocation. -/
theorem ref_home {sm mu : Mutability} {pt d : MirTy} {z : LocalId} {u v : Val}
    {ps : List ProjectionElem} {ls1 : List LocalSlot} {m1 : MemoryState}
    (ht : Trusted.MirSemantics.getElem? τ z = some (.ref sm pt))
    (hs : Trusted.MirSemantics.getElem? ρ z = some (.immediate (some u)))
    (hU : isUnsizedTy pt = false) (hN : noIndex ps = true)
    (h : evalRvalueV2 τ ρ m d (.ref mu ⟨z, .deref :: ps⟩) vt =
      .ok (v, ls1, m1)) : homeOf v = homeOf u := by
  cases ps with
  | nil => rw [reborrow_value hs h]
  | cons p qs =>
    have hR : isReslice (.deref :: p :: qs)
        ((Trusted.MirSemantics.getElem? τ z).getD .unsupported) = false := by
      rw [ht]
      cases pt with
      | slice t => injection hU
      | _ => induction p <;> rfl
    have hA : Gives (fun r => r.2.2.1.allocId = homeOf u)
        (placeAddrV2 τ ρ m true z (.deref :: p :: qs)) := by
      unfold placeAddrV2
      refine .locals ht hs ?_
      cases u with
      | ptr q =>
        refine .ite .error (.optExc (fun _ => .error)
          (fun _ _ => .optEq .error fun a hq => ?_)
          fun _ _ _ => .optEq .error fun a hq => ?_)
        · dsimp only
          refine .exc2 (fun _ => .error) fun _ _ => ?_
          dsimp only
          exact .opt .error fun _ => .ite .error (.ok hq.symm)
        · dsimp only
          exact .opt .error fun _ => .ite .error (.ok hq.symm)
      | slicePtr q len =>
        cases pt with
        | slice t => injection hU
        | _ => exact .error
      | _ => exact .error
    have hG : Gives (fun r => homeOf r.1 = homeOf u)
        (evalRefRvalueV2 τ ρ m d mu ⟨z, .deref :: p :: qs⟩ vt) := by
      rw [evalRef_general (fun hc => by cases hc) (fun hc => by cases hc)]
      refine .at2 (resolve_noIndex τ ρ m (ps := .deref :: p :: qs) hN) ?_
      refine .ite .error (.skip hR (.ite .error
        (.bind hA (fun _ => .error) fun r hr => ?_)))
      exact match r, hr with
      | (leaf, mu', p', l, mm), hr => by
        dsimp only
        exact .ite .error (.ite .error (.exc (fun _ => .error) fun _ => .ok hr))
    exact hG _ h

/-- `rootOf` is right. -/
theorem root_home (h : TableOk vt m es ρ) {x : Nat} {w : Val}
    (hw : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w))) :
    ∃ u, Trusted.MirSemantics.getElem? ρ (rootOf es x) =
      some (.immediate (some u)) ∧ homeOf u = homeOf w := by
  refine follow_ok (P := fun x => ∃ u, Trusted.MirSemantics.getElem? ρ x =
      some (.immediate (some u)) ∧ homeOf u = homeOf w)
    (fun {x z} hStep hx => ?_) 8 ⟨w, hw, rfl⟩
  exact match hx with
  | ⟨w', hw, hSame⟩ => by
    unfold rootStep at hStep
    induction he : valueAt es x with
    | none => rw [he] at hStep; injection hStep
    | some e =>
      rw [he] at hStep
      dsimp only at hStep
      induction hb : borrows e with
      | none => rw [hb] at hStep; injection hStep
      | some q =>
        exact match q, hb with
        | (y, ps), hb => by
          rw [hb] at hStep
          dsimp only at hStep
          induction hz : refAt es y with
          | none => rw [hz] at hStep; injection hStep
          | some pt =>
            rw [hz] at hStep
            dsimp only at hStep
            induction hG : !isUnsizedTy pt && noIndex ps with
            | false => rw [hG] at hStep; injection hStep
            | true =>
              rw [hG] at hStep
              injection hStep with hStep
              subst hStep
              exact match valueAt_inv he, borrows_inv hb, refAt_inv hz with
              | ⟨h1, h2⟩, ⟨mu, st, h3⟩, ⟨ez, sm, h4, h5, h6⟩ => by
                exact match h.value h1 h2, h.value h4 h5 with
                | ⟨v, h7, h8⟩, ⟨u, h9, _⟩ => by
                  rw [hw] at h7
                  injection h7 with h7
                  injection h7 with h7
                  injection h7 with h7
                  subst h7
                  have hR := h8 h3 _ _ m (Grows.refl _) (Grows.refl _)
                    (.inl rfl)
                  have hT := tysOf_get h4
                  rw [h6] at hT
                  have hH := ref_home hT h9
                    (bool_not_true_eq_false (bool_and_left hG))
                    (bool_and_right hG) hR
                  exact ⟨u, h9, hH.symm.trans hSame⟩

/-- A reference to a local in memory points into the local. -/
theorem borrow_own {mu : Mutability} {d : MirTy} {k : LocalId} {mp : MemPlace}
    {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (hs : Trusted.MirSemantics.getElem? ρ k = some (.indirect mp))
    (h : evalRvalueV2 τ ρ m d (.ref mu ⟨k, []⟩) vt = .ok (v, ls1, m1)) :
    homeOf v = some mp.allocId := by
  have h : evalRefRvalueV2 τ ρ m d mu ⟨k, []⟩ vt = .ok (v, ls1, m1) := h
  unfold evalRefRvalueV2 at h
  dsimp only at h
  induction ht : Trusted.MirSemantics.getElem? τ k with
  | none =>
    have hP : promoteLocalToMemory τ ρ m k = .error .unsupported := by
      unfold promoteLocalToMemory
      rw [ht]
    rw [hP] at h
    injection h
  | some t =>
    rw [promote_mem ht hs rfl] at h
    induction hU : isUnsizedTy t with
    | true => rw [hU] at h; injection h
    | false =>
      rw [hU] at h
      dsimp only at h
      induction hB : !MirTy.beq d (.ref mu t) with
      | true => rw [hB] at h; injection h
      | false =>
        rw [hB] at h
        have h : (match refValidInMem m mu t
            (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) with
          | .error k => Except.error k
          | .ok () => .ok (Val.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset,
              .isize⟩, ρ, m)) = .ok (v, ls1, m1) := h
        induction hV : refValidInMem m mu t
            (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) with
        | error k => rw [hV] at h; injection h
        | ok u =>
          rw [hV] at h
          injection h with h
          injection h with h _
          subst h
          rfl

/-- The value of the first argument. -/
theorem firstArg_ok {as : List Operand} {k : Nat} (hA : firstArg as = some k)
    {w : Val}
    (hs : Trusted.MirSemantics.getElem? ρ k = some (.immediate (some w)))
    {vs : List (MirTy × Val)} {ls1 : List LocalSlot} {m1 : MemoryState}
    (h : evalArgOperandsV2 τ ρ m as = .ok (vs, ls1, m1)) :
    ∃ t rest, Trusted.MirSemantics.getElem? τ k = some t ∧
      vs = (t, w) :: rest := by
  exact match firstArg_inv hA with
  | ⟨as, hE⟩ => by
    subst hE
    have hR : evalOperandToSlotV2 τ ρ m (.copy ⟨k, []⟩) = _ :=
      readPlace_imm m false hs
    unfold evalArgOperandsV2 at h
    rw [hR] at h
    induction ht : Trusted.MirSemantics.getElem? τ k with
    | none => rw [ht] at h; injection h
    | some t =>
      rw [ht] at h
      dsimp only at h
      induction hS : unsupportedLocalReadV2 false t with
      | true => rw [hS] at h; injection h
      | false =>
        rw [hS] at h
        have h : (match evalArgOperandsV2 τ ρ m as with
          | .error k => Except.error k
          | .ok (vs, l, mm) => .ok ((t, w) :: vs, l, mm)) =
            .ok (vs, ls1, m1) := h
        induction hT : evalArgOperandsV2 τ ρ m as with
        | error k => rw [hT] at h; injection h
        | ok q =>
          rw [hT] at h
          injection h with h
          injection h with h _
          exact ⟨t, _, rfl, h.symm⟩

/-- A reference to an element of a `Vec` does not point to the `Vec`. -/
theorem vecIndexMut_apart {mu : Mutability} {w : IntWidth} {sg : Bool}
    {u v : Val} {rest : List (MirTy × Val)} {d : MirTy} {a : AllocId}
    (hu : homeOf u = some a)
    (h : coreRun vt m .vecIndexMut ((.ref mu (.vec (.int w sg)), u) :: rest) d =
      .ok v m') : homeOf v ≠ some a := by
  have hNo : coreRun vt m .vecIndexMut
      ((.ref mu (.vec (.int w sg)), u) :: rest) d = .fault .unsupported →
        homeOf v ≠ some a := fun hF => by rw [hF] at h; injection h
  induction mu with
  | shared => exact hNo rfl
  | «mut» =>
  cases u with
  | ptr p =>
    cases rest with
    | nil => exact hNo rfl
    | cons b bs =>
    induction b with
    | mk t' v' =>
    cases t' with
    | int w' s' =>
      induction w' with
      | isize =>
        induction s' with
        | true => exact hNo rfl
        | false =>
          cases v' with
          | scalar sv =>
            cases bs with
            | cons c cs => exact hNo rfl
            | nil =>
              have h : (match (if !MirTy.beq d (.ref .mut (.int w sg)) then
                    some (CoreCallOutcome.fault .unsupported)
                  else some (evalVecIndexOutcome m .mut (.int w sg) p
                    (UInt64.ofNat sv.bits.toNat))) with
                | some res => res
                | none => CoreCallOutcome.fault .unsupported) = .ok v m' := h
              induction hB : !MirTy.beq d (.ref .mut (.int w sg)) with
              | true => rw [hB] at h; injection h
              | false => rw [hB] at h; exact index_apart hu h
          | _ => exact hNo rfl
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | slicePtr p len => exact hNo rfl
  | _ => injection hu

theorem isIntVec_inv {t : MirTy} (h : isIntVec t = true) :
    ∃ w s, t = .vec (.int w s) := by
  cases t with
  | vec t =>
    cases t with
    | int w s => exact ⟨w, s, rfl⟩
    | _ => injection h
  | _ => injection h

/-- `storeFoot` is right. -/
theorem storeFoot_ok (h : TableOk vt m es ρ) {q : LocalId} {d : MirTy}
    {dest : PlaceDestV2} {v : Val} {ρ' : List LocalSlot}
    (hR : resolvePlaceDestV2 (tysOf es) ρ m ⟨q, [.deref]⟩ d = .ok dest)
    (hW : writePlaceDestV2 ρ m dest d v = .ok (ρ', m'))
    (hI : inMemory dest = true) : (storeFoot es q).Ok ρ m m' := by
  have hOne : Foot.one.Ok ρ m m' := write_changes hI hW
  unfold storeFoot
  induction hq : valueAt es q with
  | none => exact hOne
  | some e =>
    dsimp only
    induction hc : e.call with
    | none => exact hOne
    | some c =>
      exact match c, hc with
      | (op, as), hc => by
        induction op with
        | vecIndexMut =>
          dsimp only
          induction hA : firstArg as with
          | none => exact hOne
          | some y =>
            dsimp only
            induction hy : refAt es y with
            | none => exact hOne
            | some pt =>
              dsimp only
              induction hV : isIntVec pt with
              | false => exact hOne
              | true =>
                exact match valueAt_inv hq, refAt_inv hy, isIntVec_inv hV with
                | ⟨h1, h2⟩, ⟨ey, mu, h3, h4, h5⟩, ⟨w, sg, h6⟩ => by
                  subst h6
                  exact match h.slot h1, h.value h3 h4 with
                  | ⟨s, h7, h8⟩, ⟨u, h9, _⟩ => by
                    unfold Entry.Ok at h8
                    rw [h2] at h8
                    exact match h8 with
                    | ⟨x, h10, _, _, _, h11⟩ => by
                      subst h10
                      refine ⟨homeOf x, u, storeDeref_changes h7 hR hW, h9,
                        fun ha => ?_⟩
                      exact match h11 hc with
                      | ⟨vs, h12, h13⟩ => by
                        exact match firstArg_ok hA h9
                            (h13 _ _ (Grows.refl _) (Grows.refl _)) with
                        | ⟨t, rest, h14, h15⟩ => by
                          rw [tysOf_get h3, h5] at h14
                          injection h14 with h14
                          subst h14
                          subst h15
                          exact vecIndexMut_apart ha h12
        | _ => exact hOne

/-- `partFoot` is right. -/
theorem partFoot_ok (h : TableOk vt m es ρ) {q : LocalId} {d : MirTy}
    {ps : List ProjectionElem} {dest : PlaceDestV2} {v : Val}
    {ρ' : List LocalSlot} (hN : ps ≠ [])
    (hR : resolvePlaceDestV2 (tysOf es) ρ m ⟨q, ps⟩ d = .ok dest)
    (hW : writePlaceDestV2 ρ m dest d v = .ok (ρ', m')) :
    (partFoot es q ps).Ok ρ m m' := by
  unfold partFoot
  rw [nth_eq]
  induction he : Trusted.MirSemantics.getElem? es q with
  | none => exact trivial
  | some e =>
    induction hP : rnProjs (ownRen es) ps with
    | none => exact trivial
    | some qs =>
      dsimp only
      induction hB : viaPointer ps || e.mem with
      | false => exact trivial
      | true =>
        have hMem : (ownRen es).mem q = e.mem := by
          change (match nth es q with
            | some e => e.mem
            | none => false) = _
          rw [nth_eq, he]
        have hI : inMemory dest = true := by
          exact match dest_rn (own_sees h (Grows.refl _) (Grows.refl _))
              (n := q) rfl hP (by rw [hMem]; exact hB) hR with
          | .inl ⟨h1, _⟩ => absurd h1 hN
          | .inr ⟨h1, _⟩ => h1
        have hOne : Foot.one.Ok ρ m m' := write_changes hI hW
        dsimp only
        induction hD : afterDeref ps with
        | none => exact hOne
        | some rs =>
          cases rs with
          | cons r rs => exact hOne
          | nil =>
            have hE := afterDeref_inv hD
            subst hE
            exact storeFoot_ok h hR hW hI

/-- `coreFoot` is right. -/
theorem coreFoot_ok (h : TableOk vt m es ρ) {op : CoreCallOp}
    {as : List Operand} {vs : List (MirTy × Val)} {ls1 : List LocalSlot}
    {m1 : MemoryState} {d : MirTy} {v : Val}
    (hA : evalArgOperandsV2 (tysOf es) ρ m as = .ok (vs, ls1, m1))
    (hR : coreRun vt m op vs d = .ok v m') :
    (coreFoot es op as).Ok ρ m m' := by
  unfold coreFoot
  induction hr : firstArg as with
  | none => exact trivial
  | some r =>
    dsimp only
    induction he : valueAt es r with
    | none => exact trivial
    | some e =>
      dsimp only
      induction hS : steps op e.ty with
      | false => exact trivial
      | true =>
        induction hk : refersTo e with
        | none => exact trivial
        | some k =>
          dsimp only
          rw [nth_eq]
          induction hl : Trusted.MirSemantics.getElem? es k with
          | none => exact trivial
          | some l =>
            dsimp only
            induction hM : l.mem with
            | false => exact trivial
            | true =>
              have hop : op = .rangeNext ∨ op = .sliceNext := by
                unfold steps at hS
                induction hP : pointee e.ty with
                | none => rw [hP] at hS; injection hS
                | some t =>
                  rw [hP] at hS
                  have hS := bool_and_right hS
                  induction op with
                  | rangeNext => exact .inl rfl
                  | sliceNext => exact .inr rfl
                  | _ => injection hS
              exact match valueAt_inv he, refersTo_inv hk, next_changes hop hR
                  with
              | ⟨h1, h2⟩, ⟨mu, st, h3⟩, ⟨t, p, h4, h5⟩ => by
                subst h4
                exact match h.slot hl, h.value h1 h2 with
                | ⟨s, h6, h7⟩, ⟨w, h8, h9⟩ => by
                  unfold Entry.Ok at h7
                  rw [hM] at h7
                  exact match h7, firstArg_ok hr h8 hA with
                  | ⟨mp, hmp⟩, ⟨t', _, h10, h11⟩ => by
                    subst hmp
                    injection h11 with h11 _
                    injection h11 with h11 h12
                    subst h11
                    subst h12
                    rw [tysOf_get h1] at h10
                    injection h10 with h10
                    rw [h10] at hS
                    refine ⟨p.allocId, h5 (fun ho => ?_)
                      (bool_not_true_eq_false (bool_and_left hS)),
                      fun {a} ha => ⟨mp, h6, ?_⟩⟩
                    · subst ho
                      exact bool_and_right hS
                    · have hB : p.allocId = some mp.allocId := borrow_own h6
                        (h9 h3 _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl))
                      rw [ha] at hB
                      injection hB with hB
                      exact hB.symm

/-- `footOf` is right. Unless the footprint is `any`, a new local gets a new
address. -/
theorem foot_ok (h : TableOk vt m es ρ) {e : Eff} {s : Option LocalSlot}
    (hR : e.run vt m (tysOf es) ρ = some (m', s)) :
    (footOf es e).Ok ρ m m' ∧ (footOf es e ≠ .any →
      ∀ {p : MemPlace}, s = some (.indirect p) →
        p.allocId = m.nextAllocId) := by
  induction e with
  | dealloc k =>
    unfold Eff.run at hR
    dsimp only at hR
    induction h1 : Trusted.MirSemantics.getElem? ρ k with
    | none => rw [h1] at hR; injection hR
    | some sl =>
      rw [h1] at hR
      dsimp only at hR
      induction h2 : deallocateLocal m sl with
      | error e => rw [h2] at hR; injection hR
      | ok m2 =>
        rw [h2] at hR
        injection hR with hR
        injection hR with hm hs
        subst hm
        subst hs
        refine ⟨?_, fun _ {p} hc => by injection hc⟩
        change ∃ b, Changes b m m2 ∧ _
        induction sl with
        | indirect p =>
          exact ⟨_, dealloc_changes h2, fun {a} ha => by
            injection ha with ha
            exact ⟨p, h1, ha⟩⟩
        | _ =>
          injection h2 with h2
          subst h2
          exact ⟨none, .refl _ _, fun hc => by injection hc⟩
  | alloc d c =>
    unfold Eff.run at hR
    dsimp only at hR
    induction h1 : evalOperandToSlotV2 [] [] m (.constant c) with
    | error e => rw [h1] at hR; injection hR
    | ok q =>
      exact match q, h1 with
      | (t, none, l, m2), h1 => by rw [h1] at hR; injection hR
      | (t, some v, l, m2), h1 => by
        rw [h1] at hR
        dsimp only at hR
        induction h2 : checkValV2 v d with
        | false => rw [h2] at hR; injection hR
        | true =>
          rw [h2] at hR
          injection hR with hR
          injection hR with hm hs
          subst hm
          subst hs
          refine ⟨?_, fun _ {p} hc => by injection hc with hc; injection hc⟩
          unfold footOf
          dsimp only
          induction hR : refConstOk c with
          | false => exact trivial
          | true => exact const_changes hR h1
  | promote t n =>
    unfold Eff.run at hR
    dsimp only at hR
    induction h1 : slotOf ρ n with
    | none => rw [h1] at hR; injection hR
    | some sl =>
      rw [h1] at hR
      dsimp only at hR
      induction h2 : promoteLocalToMemory [t] [sl] m 0 with
      | error e => rw [h2] at hR; injection hR
      | ok q =>
        exact match q, h2 with
        | (t', mp, ls, m2), h2 => by
          rw [h2] at hR
          injection hR with hR
          injection hR with hm hs
          subst hm
          subst hs
          have hImm : ∀ {o : Option Val}, sl = .immediate o →
              Foot.new.Ok ρ m m2 ∧ (Foot.new ≠ .any → ∀ {p : MemPlace},
                some (LocalSlot.indirect mp) = some (.indirect p) →
                  p.allocId = m.nextAllocId) := by
            intro o ho
            subst ho
            have hP := promote_changes h2
            refine ⟨hP.1, fun _ {p} hp => ?_⟩
            injection hp with hp
            injection hp with hp
            subst hp
            exact hP.2.1
          induction n with
          | none => injection h1 with h1; exact hImm h1.symm
          | some i =>
            unfold footOf
            dsimp only
            induction hi : valueAt es i with
            | none => exact ⟨trivial, fun hc => absurd rfl hc⟩
            | some e =>
              exact match valueAt_inv hi with
              | ⟨h4, h5⟩ => by
                exact match h.value h4 h5 with
                | ⟨w, h3, _⟩ => by
                  have h1 : Trusted.MirSemantics.getElem? ρ i = some sl := h1
                  rw [h3] at h1
                  injection h1 with h1
                  exact hImm h1.symm
  | store dst d n =>
    unfold Eff.run at hR
    dsimp only at hR
    induction h1 : Trusted.MirSemantics.getElem? ρ n with
    | none => rw [h1] at hR; injection hR
    | some sl =>
      rw [h1] at hR
      induction sl with
      | immediate o =>
        induction o with
        | none => injection hR
        | some v =>
          dsimp only at hR
          induction h2 : resolvePlaceDestV2 (tysOf es) ρ m dst d with
          | error e => rw [h2] at hR; injection hR
          | ok dest =>
            rw [h2] at hR
            dsimp only at hR
            induction h3 : writePlaceDestV2 ρ m dest d v with
            | error e => rw [h3] at hR; injection hR
            | ok q =>
              exact match q, h3 with
              | (ρ', m2), h3 => by
                rw [h3] at hR
                injection hR with hR
                injection hR with hm hs
                subst hm
                subst hs
                refine ⟨?_, fun _ {p} hc => by injection hc⟩
                exact match dst, h2 with
                | ⟨k, []⟩, h2 => by
                  injection h2 with h2
                  subst h2
                  exact writeLocal_changes h3
                | ⟨k, p :: ps⟩, h2 =>
                  partFoot_ok h (fun hc => by injection hc) h2 h3
      | _ => injection hR
  | core op args d =>
    unfold Eff.run at hR
    dsimp only at hR
    induction h1 : evalArgOperandsV2 (tysOf es) ρ m args with
    | error e => rw [h1] at hR; injection hR
    | ok q =>
      exact match q, h1 with
      | (vs, _, _), h1 => by
        rw [h1] at hR
        dsimp only at hR
        induction h2 : coreRun vt m op vs d with
        | ok v m2 =>
          rw [h2] at hR
          dsimp only at hR
          induction h3 : checkValV2 v d with
          | false => rw [h3] at hR; injection hR
          | true =>
            rw [h3] at hR
            injection hR with hR
            injection hR with hm hs
            subst hm
            subst hs
            exact ⟨coreFoot_ok h h1 h2, fun _ {p} hc => by
              injection hc with hc; injection hc⟩
        | _ => rw [h2] at hR; injection hR

/-- `loadStays` is right. -/
theorem loadStays_ok (h : TableOk vt m es ρ) {F : Foot} (hF : F.Ok ρ m m')
    {n : Nat} {e : Entry} {rv : Rvalue} {v : Val}
    (_ : Trusted.MirSemantics.getElem? es n = some e)
    (hl : loadStays es F e = true) (hk : e.key = some (rv, false))
    (hC : Computes vt m (tysOf es) ρ e.ty rv false v) :
    Computes vt m' (tysOf es) ρ e.ty rv false v := by
  unfold loadStays at hl
  rw [hk] at hl
  dsimp only at hl
  induction hr : reads rv with
  | none => rw [hr] at hl; injection hl
  | some q =>
    exact match q, hr with
    | (x, ps), hr => by
      rw [hr] at hl
      dsimp only at hl
      induction hx : valueAt es x with
      | none => rw [hx] at hl; injection hl
      | some e' =>
        rw [hx] at hl
        dsimp only at hl
        induction hO : e'.fact with
        | outside =>
          induction hp : pointee e'.ty with
          | none => rw [hO, hp] at hl; injection hl
          | some pt =>
            rw [hO, hp] at hl
            have hP := bool_and_right hl
            have hl := bool_and_left hl
            have hE := reads_inv hr
            subst hE
            exact match valueAt_inv hx, pointee_inv hp with
            | ⟨h1, h2⟩, ⟨mu, h3⟩ => by
              exact match h.value h1 h2 with
              | ⟨w, h4, _⟩ => by
                have hOut : Outside m ρ w := h.outside h1 hO h4
                have hT := tysOf_get h1
                rw [h3] at hT
                have hSame : ∀ {a : AllocId}, homeOf w = some a →
                    AutoV2.look m' a = AutoV2.look m a := by
                  intro a ha
                  have hA := hOut ha
                  induction F with
                  | new =>
                    have hF : Changes none m m' := hF
                    exact hF.same (fun hc => by injection hc) hA.1
                  | own k =>
                    exact match hF with
                    | ⟨b, h5, h6⟩ => h5.same (fun hc =>
                        match h6 hc with | ⟨_, h7, h8⟩ => hA.2 h7 h8) hA.1
                  | apart y =>
                    have hRoot := nat_eq_of_beq hl
                    exact match hF, root_home h h4 with
                    | ⟨b, u, h5, h6, h7⟩, ⟨r, h8, h9⟩ => by
                      exact match root_home h h6 with
                      | ⟨r', h10, h11⟩ => by
                        rw [hRoot, h8] at h10
                        injection h10 with h10
                        injection h10 with h10
                        injection h10 with h10
                        subst h10
                        exact h5.same (h7 (h11.symm.trans (h9.trans ha))) hA.1
                  | one => injection hl
                  | any => injection hl
                intro τ' ρ' m2 hτ hρ hm
                exact match hm with
                | .inr hc => nomatch hc
                | .inl hm => by
                  subst hm
                  exact use_local (hτ hT) (hρ h4) hP hSame
                    (hC τ' ρ' m hτ hρ (.inl rfl))
        | _ => rw [hO] at hl; injection hl

/-- `afterFoot` describes the table after a change with the footprint `F`. -/
theorem afterFoot_ok (h : TableOk vt m es ρ) {F : Foot} (hF : F.Ok ρ m m') :
    TableOk vt m' (afterFoot es F) ρ ∧ tysOf (afterFoot es F) = tysOf es ∧
      (afterFoot es F).length = es.length := by
  have hTys : ∀ G : Foot, tysOf (es.map (fun e =>
      keepKey true (loadStays es G e) (pureCall es e) e)) = tysOf es :=
    fun G => tysOf_map
      (f := fun e => keepKey true (loadStays es G e) (pureCall es e) e)
      (fun _ => rfl) es
  have hOne : ∀ {G : Foot} {b : Option AllocId}, G.Ok ρ m m' →
      Changes b m m' →
        TableOk vt m' (es.map (fun e =>
          keepKey true (loadStays es G e) (pureCall es e) e)) ρ :=
    fun {G _} hG hC => keep_ok h (out := true) (load := loadStays es G)
      (fun _ {_} hO {_} ha =>
        ⟨Nat.lt_of_lt_of_le (hO ha).1 hC.next, (hO ha).2⟩)
      (loadStays_ok h hG)
  induction F with
  | any => exact ⟨forget_ok h, tysOf_forget es, length_forget es⟩
  | new => exact ⟨hOne hF hF, hTys _, length_map _ es⟩
  | own k =>
    exact match hF with
    | ⟨_, hC, _⟩ => ⟨hOne hF hC, hTys _, length_map _ es⟩
  | apart y =>
    exact match hF with
    | ⟨_, _, hC, _⟩ => ⟨hOne hF hC, hTys _, length_map _ es⟩
  | one =>
    exact match hF with
    | ⟨_, hC⟩ => ⟨hOne hF hC, hTys _, length_map _ es⟩

/-- An entry that still is `Outside` was so before, unless nothing is known. -/
theorem afterFoot_outside {F : Foot} {n : Nat} {e' : Entry}
    (hn : Trusted.MirSemantics.getElem? (afterFoot es F) n = some e')
    (hO : e'.fact = .outside) : F ≠ .any ∧ ∃ e,
      Trusted.MirSemantics.getElem? es n = some e ∧ e.fact = .outside := by
  have hK : ∀ {o l c : Bool} {e : Entry}, (keepKey o l c e).fact = .outside →
      o = true ∧ e.fact = .outside := by
    intro o l c e h
    unfold keepKey at h
    dsimp only at h
    induction hf : e.fact with
    | outside =>
      induction o with
      | true => exact ⟨rfl, rfl⟩
      | false => rw [hf] at h; injection h
    | _ => rw [hf] at h; injection h
  have hMap : ∀ {o : Bool} {l : Entry → Bool}, Trusted.MirSemantics.getElem?
      (es.map (fun e => keepKey o (l e) (pureCall es e) e)) n = some e' →
        o = true ∧ ∃ e,
        Trusted.MirSemantics.getElem? es n = some e ∧ e.fact = .outside := by
    intro o l h
    rw [AutoV2.getElem?_map] at h
    induction he : Trusted.MirSemantics.getElem? es n with
    | none => rw [he] at h; injection h
    | some e =>
      rw [he] at h
      injection h with h
      subst h
      exact ⟨(hK hO).1, e, rfl, (hK hO).2⟩
  induction F with
  | any => exact nomatch (hMap (l := fun _ => false) hn).1
  | _ => exact ⟨(fun hc => by injection hc), (hMap (l := loadStays es _) hn).2⟩

/-- The table describes the new value and all old ones after an effect. -/
theorem afterEff_ok (h : TableOk vt m es ρ) {e : Eff} {s : Option LocalSlot}
    (hR : e.run vt m (tysOf es) ρ = some (m', s)) :
    TableOk vt m' (afterEff es e) (withSlot ρ s) ∧
      Grows (tysOf es) (tysOf (afterEff es e)) ∧ Grows ρ (withSlot ρ s) ∧
      ∀ {t : MirTy} {b : Bool}, e.made = some (t, b) →
        Trusted.MirSemantics.getElem? (tysOf (afterEff es e)) es.length =
          some t ∧
        Trusted.MirSemantics.getElem? (withSlot ρ s) es.length = s := by
  have hF := run_fits hR
  have hFoot := foot_ok h hR
  exact match afterFoot_ok h hFoot.1 with
  | ⟨hO, hT, hL⟩ => by
    unfold afterEff
    induction hM : e.made with
    | none =>
      rw [hM] at hF
      induction s with
      | some s => exact absurd hF id
      | none =>
        refine ⟨hO, ?_, Grows.refl _, fun hc => by injection hc⟩
        dsimp only
        rw [hT]
        exact Grows.refl _
    | some q =>
      exact match q, hM with
      | (t, b), hM => by
        rw [hM] at hF
        induction s with
        | none => induction b <;> exact absurd hF id
        | some s =>
          have hNew : (Entry.mk t b none .none none).Ok vt m'
              (tysOf (afterFoot es (footOf es e))) ρ s := by
            unfold Entry.Ok
            induction b with
            | true => exact hF
            | false =>
              exact match hF with
              | ⟨v, h1, h2⟩ => ⟨v, h1, h2, trivial, fun hc => (by injection hc),
                fun hc => by injection hc⟩
          refine ⟨hO.push hNew (fun hc => by injection hc)
            (fun p hp {n e' v} hn hOut hv hc => ?_), ?_,
            (getElem?_append _ ρ).1, fun hc => ?_⟩
          · exact match afterFoot_outside hn hOut with
            | ⟨hAny, e₀, h1, h2⟩ => by
              have hNext := hFoot.2 hAny (congrArg some hp)
              have hLt := (h.outside h1 h2 hv hc).1
              rw [hNext] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
          · dsimp only
            rw [tysOf_append, hT]
            exact (getElem?_append t (tysOf es)).1
          · injection hc with hc
            injection hc with h1 h2
            subst h1
            subst h2
            refine ⟨?_, ?_⟩
            · dsimp only
              have hLast := (getElem?_append (Entry.mk t b none .none none)
                (afterFoot es (footOf es e))).2.1
              rw [hL] at hLast
              exact tysOf_get hLast
            · unfold withSlot
              dsimp only
              rw [← h.len]
              exact (getElem?_append s ρ).2.1

end

end Anneal.EquivV2
