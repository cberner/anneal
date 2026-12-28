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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Aggregate

public section

/-!
# Frames on entry, and weaker descriptions (`Anneal.AutoV2.Entry`)

`entryState` describes the locals when a body starts. `leState` compares two
descriptions of a frame: the certificate of a block describes every frame that
arrives there.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## Entry -/

/-- Parameter types of a body. -/
@[expose] def paramTys (body : Body) : List MirTy :=
  (body.locals.drop 1).take body.argumentCount

/-- The body has a `&mut` slice among its parameters and zips iterators. It
then relies on slices that it may not write. -/
@[expose] noncomputable def zips (body : Body) : Bool :=
  (paramTys body).any (fun ty =>
    match asSliceRef ty with
    | some (.mut, _, _) => true
    | _ => false) &&
    body.basicBlocks.any (fun bb =>
      match bb.terminator with
      | .coreCall .sliceZip _ _ _ _ => true
      | _ => false)

/-- Description of an argument of a body that zips if `z` is true. -/
@[expose] noncomputable def argAV (z : Bool) (ty : MirTy) : AV :=
  match z, asSliceRef ty with
  | true, some (.shared, _, _) => .apart
  | _, _ => .any

/-- The frame may write none of the shared slices among its arguments. -/
@[expose] def ApartArgs (W : WriteSet) : List MirTy → List Val → Prop
  | ty :: tys, v :: vs =>
    (∀ w s, asSliceRef ty = some (.shared, w, s) → Apart W ty v) ∧
      ApartArgs W tys vs
  | _, _ => True

theorem ApartArgs.get {W : WriteSet} : ∀ {tys : List MirTy} {vs : List Val}
    {k : Nat} {ty : MirTy} {v : Val}, ApartArgs W tys vs →
      Trusted.MirSemantics.getElem? tys k = some ty →
      Trusted.MirSemantics.getElem? vs k = some v →
      ∀ w s, asSliceRef ty = some (.shared, w, s) → Apart W ty v
  | [], _, _, _, _, _, h, _ => by injection h
  | _ :: _, [], _, _, _, _, _, h => by injection h
  | _ :: _, _ :: _, 0, _, _, h, ht, hv => by
    injection ht with ht
    injection hv with hv
    subst ht
    subst hv
    exact h.1
  | _ :: tys, _ :: vs, k + 1, _, _, h, ht, hv =>
    ApartArgs.get (tys := tys) (vs := vs) (k := k) h.2 ht hv

/-- Descriptions of the locals from index `idx` on. -/
@[expose] noncomputable def entryLoop (body : Body) : Nat → List MirTy →
    List AS
  | _, [] => []
  | idx, ty :: rest =>
    (if Nat.beq idx 0 then liveAS ty
      else if Nat.ble idx body.argumentCount then
        .val (argAV (zips body) ty)
      else if hasStorageAnnotation body idx then .dead
      else liveAS ty) :: entryLoop body (idx + 1) rest

/-- The frame of a body on entry. -/
@[expose] noncomputable def entryState (body : Body) : List AS :=
  entryLoop body 0 body.locals

theorem initLocals_length (body : Body) (args : List Val) :
    ∀ (tys : List MirTy) (idx : Nat),
      (initLocalsLoop body args idx tys).length = tys.length
  | [], _ => rfl
  | _ :: tys, _ => congrArg Nat.succ (initLocals_length body args tys _)

section
variable {W : WriteSet} {B : MemoryState}

theorem param_value {body : Body} {args : List Val}
    (hArgs : ValsOk B W (paramTys body) args)
    (hZ : zips body = true → ApartArgs W (paramTys body) args) {g : Nat}
    {ty : MirTy} (hle : g + 1 ≤ body.argumentCount)
    (hty : Trusted.MirSemantics.getElem? body.locals (g + 1) = some ty) :
    ∃ v, Trusted.MirSemantics.getElem? args g = some v ∧
      ∀ {tys : List MirTy} {ls : List LocalSlot},
        AVOk W B tys ls ty (argAV (zips body) ty) v := by
  have hTy : Trusted.MirSemantics.getElem? (paramTys body) g = some ty := by
    unfold paramTys
    rw [getElem?_take _ _ _ hle, getElem?_drop, Nat.add_comm 1 g]
    exact hty
  exact match hArgs.get hTy with
  | ⟨v, hv, hOk⟩ => by
    refine ⟨v, hv, fun {tys ls} => ?_⟩
    unfold argAV
    induction hz : zips body with
    | false => exact hOk
    | true =>
      induction hs : asSliceRef ty with
      | none => exact hOk
      | some q =>
        exact match q, hs with
        | (.mut, _, _), _ => hOk
        | (.shared, w, s), hs => ⟨hOk, (hZ hz).get hTy hv w s hs⟩

/-- Every slot on entry has its description. -/
theorem entry_slot {body : Body} {args : List Val} {m : MemoryState}
    {ls : List LocalSlot} (hArgs : ValsOk B W (paramTys body) args)
    (hZ : zips body = true → ApartArgs W (paramTys body) args) :
    ∀ (tl : List MirTy) (idx : Nat),
      (∀ k, Trusted.MirSemantics.getElem? tl k =
        Trusted.MirSemantics.getElem? body.locals (idx + k)) →
      ∀ k ty, Trusted.MirSemantics.getElem? tl k = some ty →
        ∃ s sl, Trusted.MirSemantics.getElem? (entryLoop body idx tl) k =
            some s ∧
          Trusted.MirSemantics.getElem? (initLocalsLoop body args idx tl) k =
            some sl ∧
          SlotOk W B body.locals ls m ty s sl ∧ ∀ mp, sl ≠ .indirect mp
  | [], _, _, _, _, h => by injection h
  | t :: tl, idx, hAt, k + 1, ty, h => by
    refine entry_slot hArgs hZ tl (idx + 1) (fun j => ?_) k ty h
    have := hAt (j + 1)
    have hE : idx + (j + 1) = idx + 1 + j := by
      rw [Nat.add_comm j 1, Nat.add_assoc]
    rw [hE] at this
    exact this
  | t :: tl, idx, hAt, 0, ty, h => by
    injection h with h
    subst h
    have hLive : ∃ s sl, (some (liveAS t) : Option AS) = some s ∧
        some (liveUninitSlot t) = some sl ∧
        SlotOk W B body.locals ls m t s sl ∧ ∀ mp, sl ≠ .indirect mp :=
      ⟨_, _, rfl, rfl, liveSlot_ok t,
        fun mp hc => liveSlot_ne_indirect t mp.allocId mp.offset hc⟩
    change ∃ s sl, some (if Nat.beq idx 0 then liveAS t
        else if Nat.ble idx body.argumentCount then
          .val (argAV (zips body) t)
        else if hasStorageAnnotation body idx then .dead
        else liveAS t) = some s ∧
      some (if Nat.beq idx 0 then liveUninitSlot t
        else if Nat.ble idx body.argumentCount then
          match Trusted.MirSemantics.getElem? args (idx - 1) with
          | some v => .immediate (some v)
          | none => .dead
        else if hasStorageAnnotation body idx then .dead
        else liveUninitSlot t) = some sl ∧ _ ∧ _
    induction h0 : Nat.beq idx 0 with
    | true => exact hLive
    | false =>
      induction h1 : Nat.ble idx body.argumentCount with
      | true =>
        cases idx with
        | zero => injection h0
        | succ g =>
          have hty := hAt 0
          rw [Nat.add_zero] at hty
          exact match param_value hArgs hZ ((nat_ble_iff _ _).mp h1)
              hty.symm with
          | ⟨v, hv, hOk⟩ => by
            rw [show g + 1 - 1 = g from rfl, hv]
            exact ⟨_, _, rfl, rfl, ⟨v, rfl, hOk⟩, fun _ hc => by injection hc⟩
      | false =>
        induction hasStorageAnnotation body idx with
        | true => exact ⟨_, _, rfl, rfl, rfl, fun _ hc => by injection hc⟩
        | false => exact hLive

/-- A body starts in the frame that `entryState` describes. -/
theorem entry_frame {body : Body} {args : List Val} (hWf : MemWf B)
    (hW : ∀ aid i, W aid i → ∃ a, look B aid = some a)
    (hArgs : ValsOk B W (paramTys body) args)
    (hZ : zips body = true → ApartArgs W (paramTys body) args) :
    FrameOk W B body.locals (entryState body)
      (initLocalsLoop body args 0 body.locals) B := by
  have hSlot := fun k ty => entry_slot (m := B)
    (ls := initLocalsLoop body args 0 body.locals) hArgs hZ body.locals 0
    (fun k => by rw [Nat.zero_add]) k ty
  have hNo : ∀ k mp, Trusted.MirSemantics.getElem?
      (initLocalsLoop body args 0 body.locals) k ≠ some (.indirect mp) := by
    intro k mp hk
    have hLt : k < body.locals.length := by
      rw [← initLocals_length body args body.locals 0]
      exact lt_of_getElem? hk
    exact match getElem?_of_lt hLt with
    | ⟨ty, hty⟩ => by
      exact match hSlot k ty hty with
      | ⟨_, sl, _, hl, _, hN⟩ => by
        rw [hk] at hl
        injection hl with hl
        exact hN mp hl.symm
  refine ⟨MemExt.refl W B, hWf, hW, fun k ty hty => ?_,
    initLocals_length body args body.locals 0,
    fun k aid o hk => absurd hk (hNo k _),
    fun j k aid o o' hj _ => absurd hj (hNo j _)⟩
  exact match hSlot k ty hty with
  | ⟨s, sl, hs, hl, hOk, _⟩ => by exact ⟨s, sl, hs, hl, hOk⟩

end

/-! ## Weaker descriptions -/

/-- Structural equality. -/
@[expose] noncomputable def Rel.beq : Rel → Rel → Bool
  | .len k, .len k' | .idx k, .idx k' | .raw k, .raw k' => Nat.beq k k'
  | .below i k, .below i' k' => Nat.beq i i' && Nat.beq k k'
  | _, _ => false

theorem Rel.eq_of_beq : ∀ {r r' : Rel}, r.beq r' = true → r = r'
  | .len _, .len _, h => congrArg Rel.len (nat_eq_of_beq h)
  | .idx _, .idx _, h => congrArg Rel.idx (nat_eq_of_beq h)
  | .raw _, .raw _, h => congrArg Rel.raw (nat_eq_of_beq h)
  | .below i k, .below i' k', h => by
    rw [nat_eq_of_beq (bool_and_left h), nat_eq_of_beq (bool_and_right h)]

/-- Every value that `a` describes is described by `b`. -/
@[expose] noncomputable def leAV : AV → AV → Bool
  | a, .any => a.isFree
  | .range lo hi, .range lo' hi' => Nat.ble lo' lo && Nat.ble hi hi'
  | .apart, .apart => true
  | .table lo hi n, .table lo' hi' n' =>
    Nat.beq lo lo' && (Nat.beq hi hi' && Nat.beq n n')
  | .tag d i, .tag d' i' => Nat.beq d d' && Nat.beq i i'
  | .bool true, .bool true => true
  | .bool false, .bool false => true
  | .test k a b c d, .test k' a' b' c' d' =>
    Nat.beq k k' && (Nat.beq a a' && Nat.beq b b' &&
      (Nat.beq c c' && Nat.beq d d'))
  | .variant i, .variant j => Nat.beq i j
  | .discr k, .discr k' => Nat.beq k k'
  | .discrAt k d n, .discrAt k' d' n' =>
    Nat.beq k k' && (Nat.beq d d' && Nat.beq n n')
  | .own k, .own k' => Nat.beq k k'
  | .ownSlice k n, .ownSlice k' n' => Nat.beq k k' && Nat.beq n n'
  | .pair a b, .pair a' b' => leAV a a' && leAV b b'
  | .rel r, .rel r' => r.beq r'
  | _, _ => false

/-- `leAV` for slots. -/
@[expose] noncomputable def leAS : AS → AS → Bool
  | .dead, .dead | .raw, .raw | .junk, .junk => true
  | .dead, .junk | .raw, .junk | .val _, .junk | .val _, .raw
  | .part _ _, .junk => true
  | .part a b, .part a' b' => (!a' || a) && (!b' || b)
  | .val a, .val b => leAV a b
  | .cell a, .cell b => leAV a b && b.isSimple
  | .val a, .either b | .cell a, .either b | .either a, .either b =>
    leAV a b && b.isSimple
  | _, _ => false

/-- `leAV` for frames. -/
@[expose] noncomputable def leState : List AS → List AS → Bool
  | [], [] => true
  | s :: st, s' :: st' => leAS s s' && leState st st'
  | [], _ :: _ | _ :: _, [] => false

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem leAV_ok : ∀ {a b : AV} {ty : MirTy} {v : Val}, leAV a b = true →
    AVOk W B tys ls ty a v → AVOk W B tys ls ty b v := by
  intro a b
  induction b generalizing a with
  | any =>
    intro ty v h hv
    have hf : a.isFree = true := by induction a <;> exact h
    exact AVOk.free hf hv
  | apart =>
    intro ty v h hv
    induction a with
    | apart => exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | table lo' hi' n' =>
    intro ty v h hv
    induction a with
    | table lo hi n =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := nat_eq_of_beq (bool_and_left (bool_and_right h))
      have h3 := nat_eq_of_beq (bool_and_right (bool_and_right h))
      subst h1
      subst h2
      subst h3
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | tag d' i' =>
    intro ty v h hv
    induction a with
    | tag d i =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := nat_eq_of_beq (bool_and_right h)
      subst h1
      subst h2
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | range lo' hi' =>
    intro ty v h hv
    induction a with
    | range lo hi =>
      exact match hv with
      | ⟨w, bits, h1, h2, h3, h4, h5⟩ => by
        exact ⟨w, bits, h1, h2, h3,
          Nat.le_trans ((nat_ble_iff _ _).mp (bool_and_left h)) h4,
          Nat.le_trans h5 ((nat_ble_iff _ _).mp (bool_and_right h))⟩
    | bool b => induction b <;> injection h
    | _ => injection h
  | bool b =>
    intro ty v h hv
    induction a with
    | bool b' => induction b <;> induction b' <;> first | exact hv | injection h
    | _ => induction b <;> injection h
  | test k' a' b' c' d' =>
    intro ty v h hv
    induction a with
    | test k a b c d =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := bool_and_left (bool_and_right h)
      have h3 := bool_and_right (bool_and_right h)
      have h4 := nat_eq_of_beq (bool_and_left h2)
      have h5 := nat_eq_of_beq (bool_and_right h2)
      have h6 := nat_eq_of_beq (bool_and_left h3)
      have h7 := nat_eq_of_beq (bool_and_right h3)
      subst h1
      subst h4
      subst h5
      subst h6
      subst h7
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | variant j =>
    intro ty v h hv
    induction a with
    | variant i =>
      have h1 := nat_eq_of_beq (show Nat.beq i j = true from h)
      subst h1
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | discr k' =>
    intro ty v h hv
    induction a with
    | discr k =>
      have h1 := nat_eq_of_beq (show Nat.beq k k' = true from h)
      subst h1
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | discrAt k' d' n' =>
    intro ty v h hv
    induction a with
    | discrAt k d n =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := nat_eq_of_beq (bool_and_left (bool_and_right h))
      have h3 := nat_eq_of_beq (bool_and_right (bool_and_right h))
      subst h1
      subst h2
      subst h3
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | own k' =>
    intro ty v h hv
    induction a with
    | own k =>
      have h1 := nat_eq_of_beq (show Nat.beq k k' = true from h)
      subst h1
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | ownSlice k' n' =>
    intro ty v h hv
    induction a with
    | ownSlice k n =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := nat_eq_of_beq (bool_and_right h)
      subst h1
      subst h2
      exact hv
    | bool b => induction b <;> injection h
    | _ => injection h
  | pair a' b' iha ihb =>
    intro ty v h hv
    induction a with
    | pair a b =>
      exact match hv with
      | ⟨t1, t2, v1, v2, ht, hv, h1, h2⟩ => by
        exact ⟨t1, t2, v1, v2, ht, hv, iha (bool_and_left h) h1,
          ihb (bool_and_right h) h2⟩
    | bool b => induction b <;> injection h
    | _ => injection h
  | rel r' =>
    intro ty v h hv
    induction a with
    | rel r => rw [← Rel.eq_of_beq h]; exact hv
    | bool b => induction b <;> injection h
    | _ => injection h

theorem leAS_ok {s s' : AS} {ty : MirTy} {sl : LocalSlot}
    (h : leAS s s' = true) (hs : SlotOk W B tys ls m ty s sl) :
    SlotOk W B tys ls m ty s' sl := by
  induction s with
  | dead =>
    induction s' with
    | dead => exact hs
    | junk => intro mp hc; rw [show sl = _ from hs] at hc; injection hc
    | _ => injection h
  | raw =>
    induction s' with
    | raw => exact hs
    | junk =>
      exact match hs with
      | ⟨o, ho⟩ => fun mp hc => by rw [ho] at hc; injection hc
    | _ => injection h
  | junk =>
    induction s' with
    | junk => exact hs
    | _ => injection h
  | part a b =>
    exact match hs with
    | ⟨t1, t2, o1, o2, h1, h2, h3, h4⟩ => by
      induction s' with
      | junk => intro mp hc; rw [h2] at hc; injection hc
      | part a' b' =>
        have hP : ∀ {t : MirTy} {l l' : Bool} {o : Option Val},
            (!l' || l) = true → PartOk W B t l o → PartOk W B t l' o := by
          intro t l l' o hl h hl'
          rw [hl'] at hl
          exact h hl
        exact ⟨t1, t2, o1, o2, h1, h2, hP (bool_and_left h) h3,
          hP (bool_and_right h) h4⟩
      | _ => injection h
  | val a =>
    exact match hs with
    | ⟨v, hv, hAV⟩ => by
      induction s' with
      | junk => intro mp hc; rw [hv] at hc; injection hc
      | raw => exact ⟨some v, hv⟩
      | val b => exact ⟨v, hv, leAV_ok h hAV⟩
      | either b =>
        exact ⟨bool_and_right h, .inl ⟨v, hv,
          leAV_ok (bool_and_left h) hAV⟩⟩
      | _ => injection h
  | either a =>
    induction s' with
    | either b =>
      exact match hs with
      | ⟨_, .inl ⟨v, hv, hAV⟩⟩ => by
        exact ⟨bool_and_right h, .inl ⟨v, hv,
          leAV_ok (bool_and_left h) hAV⟩⟩
      | ⟨_, .inr ⟨aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩ => by
        exact ⟨bool_and_right h, .inr ⟨aid, al, lay, v, h1, h2, h3, h4, h5, h6,
          h7, h8, leAV_ok (bool_and_left h) h9⟩⟩
    | _ => injection h
  | cell a =>
    induction s' with
    | either b =>
      exact match hs with
      | ⟨_, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
        exact ⟨bool_and_right h, .inr ⟨aid, al, lay, v, h1, h2, h3, h4, h5, h6,
          h7, h8, leAV_ok (bool_and_left h) h9⟩⟩
    | cell b =>
      exact match hs with
      | ⟨_, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
        exact ⟨bool_and_right h, aid, al, lay, v, h1, h2, h3, h4, h5, h6, h7,
          h8, leAV_ok (bool_and_left h) h9⟩
    | _ => injection h

theorem leState_get : ∀ {st st' : List AS} {k : Nat} {s : AS},
    leState st st' = true → Trusted.MirSemantics.getElem? st k = some s →
    ∃ s', Trusted.MirSemantics.getElem? st' k = some s' ∧ leAS s s' = true
  | [], _, _, _, _, h => by injection h
  | _ :: _, [], _, _, h, _ => by injection h
  | s :: st, s' :: st', 0, _, h, hk => by
    injection hk with hk
    subst hk
    exact ⟨s', rfl, bool_and_left h⟩
  | s :: st, s' :: st', k + 1, _, h, hk =>
    leState_get (st := st) (st' := st') (k := k) (bool_and_right h) hk

/-- A frame has every weaker description. -/
theorem FrameOk.weaken (h : FrameOk W B tys st ls m) {st' : List AS}
    (hle : leState st st' = true) : FrameOk W B tys st' ls m := by
  refine ⟨h.ext, h.wf, h.wdom, fun k ty hty => ?_, h.len, h.fresh, h.apart⟩
  exact match h.slots k ty hty with
  | ⟨s, sl, hs, hl, hOk⟩ => by
    exact match leState_get hle hs with
    | ⟨s', hs', hLe⟩ => by exact ⟨s', sl, hs', hl, leAS_ok hLe hOk⟩

end

end Anneal.AutoV2
