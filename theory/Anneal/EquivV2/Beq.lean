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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Ints

public section

/-!
# Equality of code (`Anneal.EquivV2.Beq`)

Boolean tests that two pieces of MIR are the same. A test may say `false` for
equal code of a form that it does not know.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Compare lists with a test for their elements. -/
@[expose] def listEq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && listEq f xs ys
  | [], _ :: _ | _ :: _, [] => false

theorem listEq_sound {α : Type} {f : α → α → Bool}
    (hf : ∀ {x y : α}, f x y = true → x = y) :
    ∀ {xs ys : List α}, listEq f xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | x :: xs, y :: ys, h => by
    rw [hf (bool_and_left h), listEq_sound hf (bool_and_right h)]

theorem mutEq_sound : ∀ {a b : Mutability}, Mutability.beq a b = true → a = b
  | .shared, .shared, _ => rfl
  | .mut, .mut, _ => rfl
  | .shared, .mut, h => by injection h
  | .mut, .shared, h => by injection h

/-- Compare booleans. -/
@[expose] def boolEq : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

theorem boolEq_sound : ∀ {a b : Bool}, boolEq a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by injection h
  | false, true, h => by injection h

/-- Element `i` of a list, or `d`. -/
@[expose] def nthOr {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthOr d xs i

/-- What a projection step consists of: a number for its form, its numbers and
its type. -/
structure ProjParts where
  form : Nat
  nums : List Nat
  ty : MirTy

@[expose] def boolCode : Bool → Nat
  | false => 0
  | true => 1

@[expose] def projParts : ProjectionElem → ProjParts
  | .deref => ⟨0, [], .unit⟩
  | .field i t => ⟨1, [i], t⟩
  | .constantIndex a b c => ⟨2, [a, b, boolCode c], .unit⟩
  | .subslice a b c => ⟨3, [a, b, boolCode c], .unit⟩
  | .downcast i => ⟨4, [i], .unit⟩
  | .index i => ⟨5, [i], .unit⟩
  | .unsupported => ⟨6, [], .unit⟩

/-- The projection step with the given parts. -/
@[expose] def projOf (p : ProjParts) : ProjectionElem :=
  let n := nthOr 0 p.nums
  match p.form with
  | 0 => .deref
  | 1 => .field (n 0) p.ty
  | 2 => .constantIndex (n 0) (n 1) (Nat.beq (n 2) 1)
  | 3 => .subslice (n 0) (n 1) (Nat.beq (n 2) 1)
  | 4 => .downcast (n 0)
  | 5 => .index (n 0)
  | _ => .unsupported

theorem projOf_parts (p : ProjectionElem) : projOf (projParts p) = p := by
  cases p with
  | constantIndex a b c => cases c <;> rfl
  | subslice a b c => cases c <;> rfl
  | _ => rfl

theorem natsEq_sound {ns ks : List Nat} (h : listEq Nat.beq ns ks = true) :
    ns = ks :=
  listEq_sound nat_eq_of_beq h

/-- Compare projection steps. -/
@[expose] noncomputable def projEq (p q : ProjectionElem) : Bool :=
  Nat.beq (projParts p).form (projParts q).form &&
    (listEq Nat.beq (projParts p).nums (projParts q).nums &&
      MirTy.beq (projParts p).ty (projParts q).ty)

theorem projEq_sound {p q : ProjectionElem} (h : projEq p q = true) :
    p = q := by
  have h1 := nat_eq_of_beq (bool_and_left h)
  have h2 := natsEq_sound (bool_and_left (bool_and_right h))
  have h3 := AutoV2.mirTy_beq_sound _ _ (bool_and_right (bool_and_right h))
  rw [← projOf_parts p, ← projOf_parts q]
  unfold projOf
  rw [h1, h2, h3]

/-- Compare places. -/
@[expose] noncomputable def placeEq (p q : Place) : Bool :=
  Nat.beq p.localId q.localId && listEq projEq p.projection q.projection

theorem placeEq_sound {p q : Place} (h : placeEq p q = true) : p = q := by
  exact match p, q, h with
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    have h1 := nat_eq_of_beq (bool_and_left h)
    have h2 := listEq_sound projEq_sound (bool_and_right h)
    dsimp only at h1 h2
    rw [h1, h2]

/-- Compare bytes of constants. -/
@[expose] def rodataEq : RodataByte → RodataByte → Bool
  | .uninit, .uninit => true
  | .init a, .init b => Nat.beq a.toNat b.toNat
  | .uninit, .init _ | .init _, .uninit => false

theorem uint8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  exact match a, b, h with
  | ⟨⟨⟨x, hx⟩⟩⟩, ⟨⟨⟨y, hy⟩⟩⟩, h => by
    have h' : x = y := h
    subst h'
    rfl

theorem rodataEq_sound {a b : RodataByte} (h : rodataEq a b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact congrArg RodataByte.init (uint8_eq (nat_eq_of_beq h))
    | injection h

/-- Compare optional numbers. -/
@[expose] def optNatEq : Option Nat → Option Nat → Bool
  | none, none => true
  | some n, some k => Nat.beq n k
  | none, some _ | some _, none => false

/-- Compare constants. -/
@[expose] noncomputable def litEq : ConstLit → ConstLit → Bool
  | .scalar a, b =>
    match b with
    | .scalar b => Nat.beq a.toNat b.toNat
    | .zeroSized | .rodataBytes _ | .rodataRef _ _ _ _ | .fnPtr _ => false
  | .zeroSized, b =>
    match b with
    | .zeroSized => true
    | .scalar _ | .rodataBytes _ | .rodataRef _ _ _ _ | .fnPtr _ => false
  | .rodataBytes a, b =>
    match b with
    | .rodataBytes b => listEq rodataEq a b
    | .scalar _ | .zeroSized | .rodataRef _ _ _ _ | .fnPtr _ => false
  | .rodataRef a i j k, b =>
    match b with
    | .rodataRef a' i' j' k' =>
      Nat.beq i i' && (Nat.beq j j' && (listEq rodataEq a a' && optNatEq k k'))
    | .scalar _ | .zeroSized | .rodataBytes _ | .fnPtr _ => false
  | .fnPtr _, _ => false

theorem litEq_sound {a b : ConstLit} (h : litEq a b = true) : a = b := by
  cases a with
  | scalar x =>
    cases b with
    | scalar y =>
      have h1 := nat_eq_of_beq h
      rw [← AutoV2.bitVec128_ofNat_toNat x, ← AutoV2.bitVec128_ofNat_toNat y, h1]
    | _ => injection h
  | zeroSized => cases b <;> first | rfl | injection h
  | rodataBytes x =>
    cases b with
    | rodataBytes y => rw [listEq_sound rodataEq_sound h]
    | _ => injection h
  | rodataRef a i j k =>
    cases b with
    | rodataRef a' i' j' k' =>
      have h1 := nat_eq_of_beq (bool_and_left h)
      have h2 := nat_eq_of_beq (bool_and_left (bool_and_right h))
      have h3 := bool_and_right (bool_and_right h)
      have h4 := listEq_sound rodataEq_sound (bool_and_left h3)
      have h5 := bool_and_right h3
      rw [h1, h2, h4]
      cases k <;> cases k' <;>
        first
        | rfl
        | rw [nat_eq_of_beq h5]
        | injection h5
    | _ => injection h
  | fnPtr x => injection h

/-- Compare operands. -/
@[expose] noncomputable def operandEq : Operand → Operand → Bool
  | .copy p, .copy q => placeEq p q
  | .move p, .move q => placeEq p q
  | .constant c, .constant c' => MirTy.beq c.ty c'.ty && litEq c.lit c'.lit
  | .copy _, .move _ | .copy _, .constant _ | .move _, .copy _
  | .move _, .constant _ | .constant _, .copy _ | .constant _, .move _ => false

theorem operandEq_sound {a b : Operand} (h : operandEq a b = true) : a = b := by
  cases a with
  | copy p =>
    cases b with
    | copy q => rw [placeEq_sound h]
    | _ => injection h
  | move p =>
    cases b with
    | move q => rw [placeEq_sound h]
    | _ => injection h
  | constant c =>
    cases b with
    | constant c' =>
      exact match c, c', h with
      | ⟨_, _⟩, ⟨_, _⟩, h => by
        have h1 := AutoV2.mirTy_beq_sound _ _ (bool_and_left h)
        have h2 := litEq_sound (bool_and_right h)
        dsimp only at h1 h2
        rw [h1, h2]
    | _ => injection h

/-- A number for each binary operator. -/
@[expose] def binOpCode : BinOp → Nat
  | .add => 0 | .addUnchecked => 1 | .addWithOverflow => 2
  | .sub => 3 | .subUnchecked => 4 | .subWithOverflow => 5
  | .mul => 6 | .mulUnchecked => 7 | .mulWithOverflow => 8
  | .div => 9 | .rem => 10
  | .bitXor => 11 | .bitAnd => 12 | .bitOr => 13
  | .shl => 14 | .shlUnchecked => 15 | .shr => 16 | .shrUnchecked => 17
  | .eq => 18 | .lt => 19 | .le => 20 | .ne => 21 | .ge => 22 | .gt => 23
  | .cmp => 24 | .offset => 25

/-- The binary operator with number `n`. -/
@[expose] def binOpOf : Nat → BinOp
  | 0 => .add | 1 => .addUnchecked | 2 => .addWithOverflow
  | 3 => .sub | 4 => .subUnchecked | 5 => .subWithOverflow
  | 6 => .mul | 7 => .mulUnchecked | 8 => .mulWithOverflow
  | 9 => .div | 10 => .rem
  | 11 => .bitXor | 12 => .bitAnd | 13 => .bitOr
  | 14 => .shl | 15 => .shlUnchecked | 16 => .shr | 17 => .shrUnchecked
  | 18 => .eq | 19 => .lt | 20 => .le | 21 => .ne | 22 => .ge | 23 => .gt
  | 24 => .cmp | _ => .offset

theorem binOpOf_code (op : BinOp) : binOpOf (binOpCode op) = op := by
  cases op <;> rfl

@[expose] def unOpCode : UnOp → Nat
  | .not => 0 | .neg => 1 | .ptrMetadata => 2

@[expose] def unOpOf : Nat → UnOp
  | 0 => .not | 1 => .neg | _ => .ptrMetadata

theorem unOpOf_code (op : UnOp) : unOpOf (unOpCode op) = op := by
  cases op <;> rfl

@[expose] def mutCode : Mutability → Nat
  | .shared => 0 | .mut => 1

@[expose] def mutOf : Nat → Mutability
  | 0 => .shared | _ => .mut

theorem mutOf_code (mu : Mutability) : mutOf (mutCode mu) = mu := by
  cases mu <;> rfl

/-- What a right-hand side consists of: a number for its form, and its numbers,
types, operands and places. -/
structure Parts where
  form : Nat
  nums : List Nat
  tys : List MirTy
  ops : List Operand
  places : List Place

/-- The parts of a right-hand side of a form that the comparison supports. -/
@[expose] def partsOf : Rvalue → Option Parts
  | .use a => some ⟨0, [], [], [a], []⟩
  | .useRetag a => some ⟨1, [], [], [a], []⟩
  | .binaryOp o a b => some ⟨2, [binOpCode o], [], [a, b], []⟩
  | .unaryOp o a => some ⟨3, [unOpCode o], [], [a], []⟩
  | .cast k a t =>
    match k with
    | .intToInt => some ⟨4, [], [t], [a], []⟩
    | .ptrToPtr => some ⟨5, [], [t], [a], []⟩
    | .unsize => some ⟨6, [], [t], [a], []⟩
    | .intToPtr | .ptrToInt | .boxAsRef | .transmute | .unsafeFnPointer
    | .unsupported => none
  | .discriminant p => some ⟨7, [], [], [], [p]⟩
  | .ref mu p => some ⟨8, [mutCode mu], [], [], [p]⟩
  | .fakeAddressOf p => some ⟨9, [], [], [], [p]⟩
  | .aggregateTuple as => some ⟨10, [], [], as, []⟩
  | .aggregateArray t as => some ⟨11, [], [t], as, []⟩
  | .repeat_ a t n => some ⟨12, [n], [t], [a], []⟩
  | .aggregateRangeTo t a => some ⟨13, [], [t], [a], []⟩
  | .aggregateRangeFrom t a => some ⟨14, [], [t], [a], []⟩
  | .aggregateRange t a b => some ⟨15, [], [t], [a, b], []⟩
  | .aggregateOption i t none => some ⟨16, [i], [t], [], []⟩
  | .aggregateOption i t (some a) => some ⟨17, [i], [t], [a], []⟩
  | .aggregateStruct t as => some ⟨18, [], [t], as, []⟩
  | .aggregateAdtEnum t i as => some ⟨19, [i], [t], as, []⟩
  | .aggregateOrdering i => some ⟨20, [i], [], [], []⟩
  | .addressOf _ _ | .aggregateUnion _ _ _ | .aggregateRawPtr _ _ _ _
  | .reifyFnPtr _ _ _ | .unsupported => none

/-- The right-hand side with the given parts. -/
@[expose] def ofParts (p : Parts) : Rvalue :=
  let n := nthOr 0 p.nums 0
  let t := nthOr .unit p.tys 0
  let op := nthOr (.copy ⟨0, []⟩) p.ops
  let q := nthOr ⟨0, []⟩ p.places 0
  match p.form with
  | 0 => .use (op 0)
  | 1 => .useRetag (op 0)
  | 2 => .binaryOp (binOpOf n) (op 0) (op 1)
  | 3 => .unaryOp (unOpOf n) (op 0)
  | 4 => .cast .intToInt (op 0) t
  | 5 => .cast .ptrToPtr (op 0) t
  | 6 => .cast .unsize (op 0) t
  | 7 => .discriminant q
  | 8 => .ref (mutOf n) q
  | 9 => .fakeAddressOf q
  | 10 => .aggregateTuple p.ops
  | 11 => .aggregateArray t p.ops
  | 12 => .repeat_ (op 0) t n
  | 13 => .aggregateRangeTo t (op 0)
  | 14 => .aggregateRangeFrom t (op 0)
  | 15 => .aggregateRange t (op 0) (op 1)
  | 16 => .aggregateOption n t none
  | 17 => .aggregateOption n t (some (op 0))
  | 18 => .aggregateStruct t p.ops
  | 19 => .aggregateAdtEnum t n p.ops
  | 20 => .aggregateOrdering n
  | _ => .unsupported

theorem ofParts_ok {rv : Rvalue} {p : Parts} (h : partsOf rv = some p) :
    ofParts p = rv := by
  cases rv with
  | binaryOp o a b =>
    injection h with h
    subst h
    exact congrArg (fun o => Rvalue.binaryOp o a b) (binOpOf_code o)
  | unaryOp o a =>
    injection h with h
    subst h
    exact congrArg (fun o => Rvalue.unaryOp o a) (unOpOf_code o)
  | ref mu q =>
    injection h with h
    subst h
    exact congrArg (fun mu => Rvalue.ref mu q) (mutOf_code mu)
  | cast k a t => cases k <;> cases h <;> rfl
  | aggregateOption i t a => cases a <;> cases h <;> rfl
  | _ => cases h <;> rfl

@[expose] noncomputable def partsEq (p q : Parts) : Bool :=
  Nat.beq p.form q.form && (listEq operandEq p.ops q.ops &&
    (listEq placeEq p.places q.places && (listEq Nat.beq p.nums q.nums &&
      listEq MirTy.beq p.tys q.tys)))

theorem partsEq_sound {p q : Parts} (h : partsEq p q = true) : p = q := by
  have h1 := nat_eq_of_beq (bool_and_left h)
  have h := bool_and_right h
  have h2 := listEq_sound operandEq_sound (bool_and_left h)
  have h := bool_and_right h
  have h3 := listEq_sound placeEq_sound (bool_and_left h)
  have h := bool_and_right h
  have h4 := natsEq_sound (bool_and_left h)
  have h5 := listEq_sound (fun h => AutoV2.mirTy_beq_sound _ _ h)
    (bool_and_right h)
  exact match p, q, h1, h2, h3, h4, h5 with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, h1, h2, h3, h4, h5 => by
    dsimp only at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]

/-- Compare right-hand sides of the forms that the comparison supports. -/
@[expose] noncomputable def rvalueEq (a b : Rvalue) : Bool :=
  match partsOf a with
  | some p =>
    match partsOf b with
    | some q => partsEq p q
    | none => false
  | none => false

theorem rvalueEq_sound {a b : Rvalue} (h : rvalueEq a b = true) : a = b := by
  unfold rvalueEq at h
  cases ha : partsOf a with
  | none => rw [ha] at h; injection h
  | some p =>
    cases hb : partsOf b with
    | none => rw [ha, hb] at h; injection h
    | some q =>
      rw [ha, hb] at h
      have hE := partsEq_sound h
      subst hE
      exact (ofParts_ok ha).symm.trans (ofParts_ok hb)

end Anneal.EquivV2
