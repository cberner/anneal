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
public import Anneal.AutoV2.Write
public import Anneal.AutoV2.StepCall
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Enter
public import Anneal.EquivV2.Direct.Gen

public section

/-!
# The bodies of both programs (`Anneal.EquivV2.Direct.Body`)

What `genProg` puts where, what `okProg` says, and that a call starts two
related frames.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-! ## Blocks -/

section
variable {T : List Part} {cs : List Cls} {n z : Nat} {b : Body}
  {bb : BasicBlock}

theorem genBlocks_length : ∀ {i : Nat} (bbs : List BasicBlock),
    (genBlocks T cs n i bbs).length = bbs.length
  | _, [] => rfl
  | _, _ :: bbs => congrArg Nat.succ (genBlocks_length bbs)

theorem genBlocks_get : ∀ {i k : Nat} {bbs : List BasicBlock},
    Trusted.MirSemantics.getElem? bbs k = some bb →
      Trusted.MirSemantics.getElem? (genBlocks T cs n i bbs) k =
        some (genBlock T cs n (i + k) bb)
  | _, _, [], h => by injection h
  | i, 0, x :: _, h => by injection h with h; subst h; rfl
  | i, k + 1, _ :: bbs, h => by
    have ih := genBlocks_get (i := i + 1) (k := k) (bbs := bbs) h
    rw [show i + 1 + k = i + (k + 1) from by
      rw [Nat.add_assoc, Nat.add_comm 1 k]] at ih
    exact ih

theorem newBlocks_length (i : Nat) : (newBlocks cs n z i bb).length = 3 := by
  unfold newBlocks
  induction siteOf cs bb.terminator with
  | none => rfl
  | some x => induction x <;> rfl

theorem allNew_get {r : Nat} (hr : r < 3) : ∀ {i k : Nat}
    {bbs : List BasicBlock}, Trusted.MirSemantics.getElem? bbs k = some bb →
      Trusted.MirSemantics.getElem? (allNew cs n z i bbs) (3 * k + r) =
        Trusted.MirSemantics.getElem? (newBlocks cs n z (i + k) bb) r
  | _, _, [], h => by injection h
  | i, 0, x :: _, h => by
    injection h with h
    subst h
    rw [show 3 * 0 + r = r from Nat.zero_add r]
    exact getElem?_append_lt _ _ _ (by rw [newBlocks_length]; exact hr)
  | i, k + 1, x :: bbs, h => by
    have ih := allNew_get hr (i := i + 1) (k := k) (bbs := bbs) h
    rw [show i + 1 + k = i + (k + 1) from by
      rw [Nat.add_assoc, Nat.add_comm 1 k]] at ih
    rw [← ih, show 3 * (k + 1) + r =
      (newBlocks cs n z i x).length + (3 * k + r) from by
        rw [newBlocks_length, Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * k) 3,
          Nat.add_assoc]]
    exact getElem?_append_add _ _ _

/-- Block `k` of the other body. -/
theorem genBody_block {i k : Nat}
    (h : Trusted.MirSemantics.getElem? b.basicBlocks k = some bb) :
    Trusted.MirSemantics.getElem? (genBody T i cs b).basicBlocks k =
      some (genBlock T cs b.basicBlocks.length k bb) := by
  have hL := genBlocks_get (T := T) (cs := cs) (n := b.basicBlocks.length)
    (i := 0) h
  rw [Nat.zero_add] at hL
  rw [← hL]
  exact getElem?_append_lt _ _ _ (by
    rw [genBlocks_length]
    exact lt_of_getElem? h)

/-- The new blocks for block `k`. -/
theorem genBody_new {i k r : Nat} {x : Site}
    (h : Trusted.MirSemantics.getElem? b.basicBlocks k = some bb)
    (hS : siteOf cs bb.terminator = some x) (hr : r < 3) :
    hasSite cs b = true ∧
      Trusted.MirSemantics.getElem? (genBody T i cs b).basicBlocks
          (b.basicBlocks.length + 3 * k + r) =
        Trusted.MirSemantics.getElem?
          (newBlocks cs b.basicBlocks.length b.locals.length k bb) r := by
  have hR : hasSite cs b = true := by
    have hAny : ∀ {bbs : List BasicBlock} {k : Nat},
        Trusted.MirSemantics.getElem? bbs k = some bb →
          bbs.any (fun bb => (siteOf cs bb.terminator).isSome) = true := by
      intro bbs
      induction bbs with
      | nil => intro k h; injection h
      | cons y ys ih =>
        intro k h
        change ((siteOf cs y.terminator).isSome || ys.any _) = true
        cases k with
        | zero => injection h with h; subst h; rw [hS]; rfl
        | succ k => rw [ih (k := k) h]; exact Bool.or_true _
    exact hAny h
  refine ⟨hR, ?_⟩
  have hN := allNew_get (cs := cs) (n := b.basicBlocks.length)
    (z := b.locals.length) hr (i := 0) h
  rw [Nat.zero_add] at hN
  rw [← hN]
  have hE : (genBody T i cs b).basicBlocks =
      genBlocks T cs b.basicBlocks.length 0 b.basicBlocks ++
        allNew cs b.basicBlocks.length b.locals.length 0 b.basicBlocks := by
    unfold genBody
    dsimp only
    rw [hR]
  rw [hE, Nat.add_assoc]
  have hA := getElem?_append_add
    (genBlocks T cs b.basicBlocks.length 0 b.basicBlocks)
    (allNew cs b.basicBlocks.length b.locals.length 0 b.basicBlocks)
    (3 * k + r)
  rw [genBlocks_length] at hA
  exact hA

/-! ## Storage -/

theorem genStmt_storage (k : LocalId) (stmt : StatementKind) :
    stmtHasStorageMarker k (genStmt cs stmt) = stmtHasStorageMarker k stmt := by
  induction stmt with
  | assign dst rv =>
    have hE : genStmt cs (.assign dst rv) = .nop ∨
        ∃ rv', genStmt cs (.assign dst rv) = .assign dst rv' := by
      unfold genStmt
      dsimp only
      cases dst.projection with
      | cons p ps => exact .inr ⟨_, rfl⟩
      | nil =>
        dsimp only
        induction nth cs dst.localId with
        | none => exact .inr ⟨_, rfl⟩
        | some c =>
          induction c with
          | ref j => exact .inl rfl
          | _ => exact .inr ⟨_, rfl⟩
    exact match hE with
    | .inl hE => by rw [hE]; rfl
    | .inr ⟨_, hE⟩ => by rw [hE]; rfl
  | _ => rfl

theorem any_append {α : Type} (f : α → Bool) : ∀ xs ys : List α,
    (xs ++ ys).any f = (xs.any f || ys.any f)
  | [], _ => rfl
  | x :: xs, ys => by
    change (f x || (xs ++ ys).any f) = ((f x || xs.any f) || ys.any f)
    rw [any_append f xs ys]
    induction f x <;> rfl

theorem genBlocks_storage (k : LocalId) : ∀ {i : Nat} (bbs : List BasicBlock),
    (genBlocks T cs n i bbs).any (fun bb =>
      bb.statements.any (stmtHasStorageMarker k)) =
        bbs.any (fun bb => bb.statements.any (stmtHasStorageMarker k))
  | _, [] => rfl
  | i, bb :: bbs => by
    have hS : ∀ xs : List StatementKind, (xs.map (genStmt cs)).any
        (stmtHasStorageMarker k) = xs.any (stmtHasStorageMarker k) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change (stmtHasStorageMarker k (genStmt cs x) || _) =
          (stmtHasStorageMarker k x || _)
        rw [genStmt_storage, ih]
    change ((bb.statements.map (genStmt cs)).any _ || _) =
      (bb.statements.any _ || _)
    rw [hS, genBlocks_storage k bbs]

theorem allNew_storage (k : LocalId) : ∀ {i : Nat} (bbs : List BasicBlock),
    (allNew cs n z i bbs).any (fun bb =>
      bb.statements.any (stmtHasStorageMarker k)) = false
  | _, [] => rfl
  | i, bb :: bbs => by
    change (newBlocks cs n z i bb ++ allNew cs n z (i + 1) bbs).any _ = false
    rw [any_append, allNew_storage k bbs]
    unfold newBlocks
    induction siteOf cs bb.terminator with
    | none => rfl
    | some x => induction x <;> rfl

/-- The storage of the same locals is marked. -/
theorem genBody_storage {i : Nat} (k : LocalId) :
    hasStorageAnnotation (genBody T i cs b) k = hasStorageAnnotation b k := by
  unfold hasStorageAnnotation genBody
  dsimp only
  rw [any_append, genBlocks_storage]
  induction hasSite cs b with
  | false => exact Bool.or_false _
  | true => dsimp only; rw [allNew_storage]; exact Bool.or_false _

/-! ## Locals -/

theorem genTys_get : ∀ {cs : List Cls} {ts : List MirTy} {k : Nat} {c : Cls}
    {t : MirTy}, Trusted.MirSemantics.getElem? cs k = some c →
      Trusted.MirSemantics.getElem? ts k = some t →
        Trusted.MirSemantics.getElem? (genTys cs ts) k = some (genTy c t)
  | [], _, _, _, _, h, _ => by injection h
  | _ :: _, [], _, _, _, _, h => by injection h
  | _ :: _, _ :: _, 0, _, _, h, h' => by
    injection h with h
    injection h' with h'
    subst h
    subst h'
    rfl
  | _ :: cs, _ :: ts, k + 1, _, _, h, h' =>
    genTys_get (cs := cs) (ts := ts) (k := k) h h'

theorem genTys_length : ∀ {cs : List Cls} {ts : List MirTy},
    cs.length = ts.length → (genTys cs ts).length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | _ :: _, _ :: _, h =>
    congrArg Nat.succ (genTys_length (Nat.succ.inj h))

theorem okClasses_get {cs : List Cls} {tys : List MirTy} {argc : Nat} :
    ∀ {k₀ : Nat} {cs' : List Cls} {ts : List MirTy},
      okClasses cs tys argc k₀ cs' ts = true → cs'.length = ts.length ∧
        ∀ {k : Nat} {c : Cls} {t : MirTy},
          Trusted.MirSemantics.getElem? cs' k = some c →
          Trusted.MirSemantics.getElem? ts k = some t →
            okCls cs tys argc (k₀ + k) c t = true
  | _, [], [], _ => ⟨rfl, fun h => by injection h⟩
  | _, [], _ :: _, h => by injection h
  | _, _ :: _, [], h => by injection h
  | k₀, c :: cs', t :: ts, h => by
    have h : (okCls cs tys argc k₀ c t &&
      okClasses cs tys argc (k₀ + 1) cs' ts) = true := h
    have ih := okClasses_get (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, fun {k c' t'} hc ht => ?_⟩
    cases k with
    | zero =>
      injection hc with hc
      injection ht with ht
      subst hc
      subst ht
      exact bool_and_left h
    | succ k =>
      have hE := ih.2 (k := k) hc ht
      rw [show k₀ + 1 + k = k₀ + (k + 1) from by
        rw [Nat.add_assoc, Nat.add_comm 1 k]] at hE
      exact hE

/-- What `okBody` says about the classes. -/
structure Classed (cs : List Cls) (b : Body) : Prop where
  len : cs.length = b.locals.length
  get : ∀ {k : Nat} {c : Cls} {t : MirTy},
    Trusted.MirSemantics.getElem? cs k = some c →
    Trusted.MirSemantics.getElem? b.locals k = some t →
      okCls cs b.locals b.argumentCount k c t = true

theorem Classed.ok {cs : List Cls} {b : Body} (h : Classed cs b) :
    ClsOk cs b.locals where
  own {k t} hc ht := by
    have hO := h.get hc ht
    have hO : ((Nat.blt 0 k && (isCellTy t && startsEmpty t)) &&
      match layoutOfTyV2 t with
      | some lay => Nat.blt 0 lay.size
      | none => true) = true := hO
    refine ⟨bool_and_left (bool_and_right (bool_and_left hO)),
      fun lay hL => ?_⟩
    have hS := bool_and_right hO
    rw [hL] at hS
    exact Nat.le_of_ble_eq_true hS
  ref {r k} hc := by
    have hLt := lt_of_getElem? hc
    rw [h.len] at hLt
    exact match getElem?_of_lt hLt with
    | ⟨t, ht⟩ => by
      have hO := bool_and_right (h.get hc ht)
      rw [nth_eq, nth_eq] at hO
      induction hp : pointee t with
      | none => rw [hp] at hO; injection hO
      | some u =>
        induction hu : Trusted.MirSemantics.getElem? b.locals k with
        | none => rw [hp, hu] at hO; injection hO
        | some u' =>
          induction hk : Trusted.MirSemantics.getElem? cs k with
          | none => rw [hp, hu, hk] at hO; injection hO
          | some c =>
            rw [hp, hu, hk] at hO
            induction c with
            | own =>
              have hE := mirTy_beq_sound _ _ hO
              subst hE
              exact match pointee_inv hp with
              | ⟨mu, hE⟩ => ⟨mu, u, hE ▸ ht, rfl, rfl⟩
            | _ => injection hO
  val {r mu t} hc ht := bool_and_right (h.get hc ht)
  con {r u} hc := by
    have hLt := lt_of_getElem? hc
    rw [h.len] at hLt
    exact match getElem?_of_lt hLt with
    | ⟨t, ht⟩ => by
      have hO := h.get hc ht
      have hO : ((Nat.blt b.argumentCount r && isCellTy u) &&
        (pointee t).isSome) = true := hO
      refine ⟨bool_and_right (bool_and_left hO), ?_⟩
      have hO := bool_and_right hO
      induction hp : pointee t with
      | none => rw [hp] at hO; injection hO
      | some pt =>
        exact match pointee_inv hp with
        | ⟨mu, hE⟩ => ⟨mu, pt, hE ▸ ht⟩

/-! ## The start of a call -/

/-- The slot of local `k` of type `t` on entry. -/
@[expose] noncomputable def startSlot (b : Body) (args : List Val) (k : Nat)
    (t : MirTy) : LocalSlot :=
  if Nat.beq k 0 then liveUninitSlot t
  else if Nat.ble k b.argumentCount then
    match Trusted.MirSemantics.getElem? args (k - 1) with
    | some v => .immediate (some v)
    | none => .dead
  else if hasStorageAnnotation b k then .dead
  else liveUninitSlot t

theorem init_get {b : Body} {args : List Val} : ∀ {ts : List MirTy}
    {i k : Nat} {t : MirTy}, Trusted.MirSemantics.getElem? ts k = some t →
      Trusted.MirSemantics.getElem? (initLocalsLoop b args i ts) k =
        some (startSlot b args (i + k) t)
  | [], _, _, _, h => by injection h
  | _ :: _, _, 0, _, h => by injection h with h; subst h; rfl
  | _ :: ts, i, k + 1, _, h => by
    have ih := init_get (b := b) (args := args) (ts := ts) (i := i + 1)
      (k := k) h
    rw [show i + 1 + k = i + (k + 1) from by
      rw [Nat.add_assoc, Nat.add_comm 1 k]] at ih
    exact ih

theorem startSlot_open {b : Body} {args : List Val} {k : Nat} {t : MirTy}
    (p : MemPlace) : startSlot b args k t ≠ .indirect p := by
  unfold startSlot
  induction Nat.beq k 0 with
  | true => exact live_open t p
  | false =>
    induction Nat.ble k b.argumentCount with
    | true =>
      induction Trusted.MirSemantics.getElem? args (k - 1) with
      | none => exact fun h => by injection h
      | some v => exact fun h => by injection h
    | false =>
      induction hasStorageAnnotation b k with
      | true => exact fun h => by injection h
      | false => exact live_open t p

/-- No local is in memory on entry. -/
theorem init_open {b : Body} {args : List Val} {k : Nat} (p : MemPlace) :
    Trusted.MirSemantics.getElem? (initLocalsLoop b args 0 b.locals) k ≠
      some (.indirect p) := by
  intro h
  have hLt := lt_of_getElem? h
  rw [initLocals_length] at hLt
  exact match getElem?_of_lt hLt with
  | ⟨t, ht⟩ => by
    rw [init_get ht] at h
    injection h with h
    exact startSlot_open p h

theorem argValues_get : ∀ {args : List (MirTy × Val)} {i : Nat}
    {x : MirTy × Val}, Trusted.MirSemantics.getElem? args i = some x →
      Trusted.MirSemantics.getElem? (argValues args) i = some x.2
  | [], _, _, h => by injection h
  | (_, _) :: _, 0, _, h => by injection h with h; subst h; rfl
  | (_, _) :: args, i + 1, _, h => argValues_get (args := args) (i := i) h

theorem typed_get : ∀ {args : List (MirTy × Val)} {tys : List MirTy} {i : Nat}
    {x : MirTy × Val} {t : MirTy}, typedArgsMatchV2 args tys = true →
      Trusted.MirSemantics.getElem? args i = some x →
      Trusted.MirSemantics.getElem? tys i = some t → x.1 = t
  | [], _, _, _, _, _, h, _ => by injection h
  | _ :: _, [], _, _, _, _, _, h => by injection h
  | (ty, _) :: _, t :: ts, 0, _, _, hT, h, h' => by
    injection h with h
    injection h' with h'
    subst h
    subst h'
    exact mirTy_beq_sound _ _ (bool_and_left (b := typedArgsMatchV2 _ ts) hT)
  | (ty, _) :: args, t :: ts, i + 1, _, _, hT, h, h' =>
    typed_get (args := args) (tys := ts) (i := i)
      (bool_and_right (a := MirTy.beq ty t) hT) h h'

theorem argsRel_get {m m' : MemoryState} : ∀ {pcs : List Cls}
    {xs ys : List (MirTy × Val)} {i : Nat} {c : Cls}, ArgsRel m m' pcs xs ys →
      Trusted.MirSemantics.getElem? pcs i = some c → ∃ x y,
        Trusted.MirSemantics.getElem? xs i = some x ∧
        Trusted.MirSemantics.getElem? ys i = some y ∧ ArgRel m m' c x y
  | [], _, _, _, _, _, h => by injection h
  | _ :: _, [], _, _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | c :: _, x :: _, y :: _, 0, _, h, hc => by
    injection hc with hc
    subst hc
    exact ⟨x, y, rfl, rfl, h.1⟩
  | _ :: pcs, _ :: xs, _ :: ys, i + 1, _, h, hc =>
    argsRel_get (pcs := pcs) (xs := xs) (ys := ys) (i := i) h.2 hc

theorem refsValid_get {m : MemoryState} : ∀ {tys : List MirTy}
    {vals : List Val} {i : Nat} {t : MirTy} {v : Val},
    refsValidInMemList m tys vals = true →
      Trusted.MirSemantics.getElem? tys i = some t →
      Trusted.MirSemantics.getElem? vals i = some v →
        refsValidInMem m t v = true
  | [], _, _, _, _, _, h, _ => by injection h
  | _ :: _, [], _, _, _, _, _, h => by injection h
  | t :: ts, v :: vs, 0, _, _, hV, h, h' => by
    injection h with h
    injection h' with h'
    subst h
    subst h'
    unfold refsValidInMemList at hV
    exact bool_and_left hV
  | _ :: ts, _ :: vs, i + 1, _, _, hV, h, h' => by
    unfold refsValidInMemList at hV
    exact refsValid_get (tys := ts) (vals := vs) (i := i) (bool_and_right hV)
      h h'

/-- A valid reference to a local is not to freed memory. -/
theorem refValid_live {m : MemoryState} {mu : Mutability} {t : MirTy}
    {a : AllocId} (hc : isCellTy t = true)
    (h : refValidInMem m mu t (refTo a) = .ok ()) : ¬ Freed m a := by
  intro hF
  exact match hF with
  | ⟨al, hA, hD⟩ => by
    have hA : findAllocation a m.allocations = some al := hA
    have hx : refHolderValidV2 m mu t ⟨some a, 0, .isize⟩ ≠ .ok () := fun h =>
      match holder_live h rfl with
      | ⟨_, h1, h2⟩ => by
        rw [hA] at h1
        injection h1 with h1
        subst h1
        rw [hD] at h2
        injection h2
    have hS : isThinShape t = true := by
      cases t <;> first | rfl | injection hc
    unfold refTo at h
    rw [refValid_ptr hS, hA] at h
    refine either_error hx (fun h => ?_) h
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      dsimp only at h
      rw [hD] at h
      injection h

/-- The type of local `k` of the other body. -/
theorem genLocals_get {cs : List Cls} {b : Body} {k : Nat} {c : Cls} {t : MirTy}
    (hC : Classed cs b) (hc : Trusted.MirSemantics.getElem? cs k = some c)
    (ht : Trusted.MirSemantics.getElem? b.locals k = some t) :
    Trusted.MirSemantics.getElem? (genLocals cs b) k = some (genTy c t) := by
  unfold genLocals
  rw [getElem?_append_lt _ _ _ (by
    rw [genTys_length hC.len]
    exact lt_of_getElem? ht)]
  exact genTys_get hc ht

/-- A call starts two related frames. -/
theorem enter_sim {Rest : AllocId → Prop} {m m' : MemoryState} {T : List Part}
    {cs : List Cls} {b : Body} {i : Nat} (hC : Classed cs b)
    {args args' : List (MirTy × Val)}
    (hA : ArgsRel m m' ((cs.drop 1).take b.argumentCount) args args')
    (hT : typedArgsMatchV2 args (paramTys b) = true)
    (hV : checkArgsMatchV2 (argValues args) (paramTys b) = true)
    (hRef : refsValidInMemList m (paramTys b) (argValues args) = true)
    (hRest : ∀ {a : AllocId} {al : Allocation}, look m a = some al →
      al.live = true → al.mutability = .mut → m'.nextAllocId ≤ a → Rest a) :
    Slots Rest m m' cs b.locals (genBody T i cs b).locals
      (initLocalsLoop b (argValues args) 0 b.locals)
      (initLocalsLoop (genBody T i cs b) (argValues args') 0
        (genBody T i cs b).locals) where
  slot := fun {k c} hc => by
    have hLt := lt_of_getElem? hc
    rw [hC.len] at hLt
    exact match getElem?_of_lt hLt with
    | ⟨t, ht⟩ => by
      have ht' : Trusted.MirSemantics.getElem? (genBody T i cs b).locals k =
        some (genTy c t) := genLocals_get hC hc ht
      have h1 := init_get (b := b) (args := argValues args) (i := 0) ht
      have h2 := init_get (b := genBody T i cs b) (args := argValues args')
        (i := 0) ht'
      rw [Nat.zero_add] at h1 h2
      refine ⟨t, genTy c t, _, _, ht, ht', h1, h2, ?_⟩
      have hO := hC.get hc ht
      -- A local that is not a parameter.
      have hOther : ∀ {s s' : LocalSlot}, c ≠ .val →
          (s = liveUninitSlot t ∨ s = .dead) →
          (c = .same ∨ c = .own → s' = s) →
          SlotRel Rest m m' (initLocalsLoop b (argValues args) 0 b.locals) c t
            (genTy c t) s s' := by
        intro s s' hv hs hE
        have hI : ∀ p, s ≠ .indirect p := by
          intro p hp
          induction hs with
          | inl hs => exact live_open t p (hs.symm.trans hp)
          | inr hs => rw [hs] at hp; injection hp
        have hNo : startsEmpty t = true → ∀ v, s ≠ .immediate (some v) := by
          intro hS v hp
          induction hs with
          | inl hs => rw [hs, startsEmpty_ok hS] at hp; cases hp
          | inr hs => rw [hs] at hp; injection hp
        induction c with
        | val => exact absurd rfl hv
        | same => exact ⟨rfl, hE (.inl rfl)⟩
        | own =>
          have hS := bool_and_right (bool_and_right (bool_and_left hO))
          exact ⟨rfl, .inl ⟨hE (.inr rfl), hI, fun v hp => absurd hp
            (hNo hS v)⟩⟩
        | ref j =>
          refine ⟨hI, fun v hp => absurd hp (hNo ?_ v)⟩
          exact match hC.ok.ref hc with
          | ⟨mu, u, g1, _⟩ => by
            have hE := getElem_inj ht g1
            subst hE
            rfl
        | con u =>
          refine ⟨rfl, hI, fun v hp => absurd hp (hNo ?_ v)⟩
          exact match (hC.ok.con hc).2 with
          | ⟨mu, pt, g1⟩ => by
            have hE := getElem_inj ht g1
            subst hE
            rfl
      unfold startSlot
      induction h0 : Nat.beq k 0 with
      | true =>
        have hk := nat_eq_of_beq h0
        subst hk
        refine hOther ?_ (.inl rfl) (fun hE => ?_)
        · intro hE
          subst hE
          have hO : false = true := hO
          injection hO
        · induction hE with
          | inl hE => subst hE; rfl
          | inr hE => subst hE; rfl
      | false =>
        induction hP : Nat.ble k b.argumentCount with
        | false =>
          have hv : c ≠ .val := by
            intro hE
            subst hE
            have h1 := bool_and_right (bool_and_left hO)
            rw [hP] at h1
            injection h1
          have hArgc : Nat.ble k (genBody T i cs b).argumentCount = false := hP
          rw [hArgc, genBody_storage]
          induction hasStorageAnnotation b k with
          | true => exact hOther hv (.inr rfl) (fun _ => rfl)
          | false =>
            refine hOther hv (.inl rfl) (fun hE => ?_)
            induction hE with
            | inl hE => subst hE; rfl
            | inr hE => subst hE; rfl
        | true =>
          have hArgc : Nat.ble k (genBody T i cs b).argumentCount = true := hP
          rw [hArgc]
          -- Parameter number `j`.
          cases k with
          | zero => injection h0
          | succ j =>
            have hj : j + 1 ≤ b.argumentCount := Nat.le_of_ble_eq_true hP
            have hPc : Trusted.MirSemantics.getElem?
                ((cs.drop 1).take b.argumentCount) j = some c := by
              rw [getElem?_take _ _ _ hj, getElem?_drop, Nat.add_comm 1 j]
              exact hc
            have hPt := param_ty ht hj
            exact match argsRel_get hA hPc, (check_get hV).2 hPt with
            | ⟨x, y, g1, g2, g3⟩, ⟨v, g4, g5⟩ => by
              have hTy := typed_get hT g1 hPt
              have hx := argValues_get g1
              have hy := argValues_get g2
              have hE := getElem_inj g4 hx
              subst hE
              change SlotRel Rest m m' _ c t (genTy c t)
                (match Trusted.MirSemantics.getElem? (argValues args) j with
                  | some v => LocalSlot.immediate (some v)
                  | none => .dead)
                (match Trusted.MirSemantics.getElem? (argValues args') j with
                  | some v => LocalSlot.immediate (some v)
                  | none => .dead)
              rw [hx, hy]
              induction c with
              | same =>
                have g3 : y = x := g3
                subst g3
                exact ⟨rfl, rfl⟩
              | own =>
                have g3 : y = x := g3
                subst g3
                refine ⟨rfl, .inl ⟨rfl, fun _ hE => (by injection hE),
                  fun w hw => ?_⟩⟩
                injection hw with hw
                injection hw with hw
                subst hw
                exact g5
              | ref r =>
                have h1 : Nat.blt b.argumentCount (j + 1) = true :=
                  bool_and_left hO
                exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true h1) hj)
                  (Nat.not_succ_le_self _)
              | con u =>
                have h1 : Nat.blt b.argumentCount (j + 1) = true :=
                  bool_and_left (bool_and_left hO)
                exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true h1) hj)
                  (Nat.not_succ_le_self _)
              | val =>
                exact match g3 with
                | ⟨mu, a, k1, k2, k3, k4⟩ => by
                  subst k1
                  have hTy : MirTy.ref mu y.1 = t := hTy
                  subst hTy
                  refine ⟨⟨mu, rfl⟩, fun _ hE => (by injection hE),
                    fun w hw => ?_⟩
                  injection hw with hw
                  injection hw with hw
                  subst hw
                  exact match k4 with
                  | .inr ⟨j1, j2⟩ => ⟨a, y.2, rfl, rfl, by
                      exact match j2 with
                      | ⟨al, _, i1, i2, _⟩ => hRest i1 i2.1 i2.2 k2, k2, j1,
                        j2⟩
                  | .inl hF => by
                    have hR := refsValid_get hRef hPt hx
                    have hR : (match refValidInMem m mu y.1 (refTo a) with
                      | .ok () => true
                      | .error _ => false) = true := hR
                    induction hRV : refValidInMem m mu y.1 (refTo a) with
                    | error e => rw [hRV] at hR; injection hR
                    | ok u => exact absurd hF (refValid_live k3 hRV)
  cls := fun {k s} hs => by
    have hLt := lt_of_getElem? hs
    rw [initLocals_length, ← hC.len] at hLt
    exact getElem?_of_lt hLt
  noMem := fun _ p => init_open p
  inj := fun h _ _ => absurd h (init_open _)
  apart := fun h => absurd h (init_open _)

end

end Anneal.EquivV2.Direct
