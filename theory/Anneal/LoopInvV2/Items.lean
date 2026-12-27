-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Data.Nat.Div.Basic
public import Anneal.InitLemmas
public import Anneal.LoopInvV2.Slice
public import Anneal.MirWp.Reflection
public import Anneal.MirWp.V2StepShield

public section

/-!
# Loops over iterators in Profile v2

A loop over an iterator ends because each call that takes an item leaves fewer
items behind. The rules here use the number that `Iterator::size_hint` returns
(`iteratorItemsLeft`) as the measure. So they hold for items of every type, and
for every operation that takes one item (`Op`): `Iterator::next` of a slice
iterator, an `array::IntoIter`, a `vec::IntoIter`, and a `vec::Drain`, and
`DoubleEndedIterator::next_back` of a slice iterator, which `Rev` calls.

Use `Site.terminates` for a loop with one such call. The proof author supplies
an invariant and, for each call, the memory facts that the call needs
(`Ready`), and shows that the code after it ends or comes back to the call with
the iterator that it stored. The rule executes the call and bounds the number of
rounds. `take_next` and `take_nextBack` derive from a valid slice that the call
succeeds.

An iterator adapter may have several calls. `Chain` takes items from one
iterator and then from another. For these, use `runs_of_fewer` with the sum of
the items left as the measure, and `Site.step` and `Op.Typed.fewer` at each
call. `Skip` also calls `Iterator::nth`, which `nth_fewer` covers.
-/

namespace Anneal.LoopInvV2.Items

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas

/-- An operation that takes one item from an iterator with private state: `next`
or `nextBack` of a slice iterator, the latter over elements of type `elem`,
`next` of an `array::IntoIter`, or `next` of a `vec::IntoIter` or `vec::Drain`
over items of type `item`. -/
inductive Op where
  | next
  | nextBack (elem : MirTy)
  | arrayNext
  | vecNext (item : MirTy)
  | drainNext (item : MirTy)

namespace Op

@[expose] def call : Op → CoreCallOp
  | next => .sliceNext
  | nextBack _ => .iterator .sliceNextBack
  | arrayNext => .iterator .arrayNext
  | vecNext _ => .iterator .vecNext
  | drainNext _ => .iterator .drainNext

/-- What the call does with the iterator `v` of type `ty` behind `ptr`. The
result is the `Option` of the item and the iterator afterwards. -/
@[expose] noncomputable def take (op : Op) (m : MemoryState) (ty : MirTy)
    (ptr : PtrVal) (v : Val) : Except FaultKind (Val × Val) :=
  match op with
  | next => sliceNextValue m ty ptr v
  | nextBack elem =>
    if sliceCursorValid m ty ptr v then sliceNextBackValue m elem v
    else .error .unsupported
  | arrayNext => arrayIterNextValue v
  | vecNext item => vecIterNextValue m item v
  | drainNext item => drainNextValue m item v

/-- `ty` is the state of an iterator over items of type `item` that `op` takes
from. The conditions hold by `rfl` for the type of a captured iterator. -/
inductive Typed : Op → MirTy → MirTy → Prop where
  | iter {l : StructLayout} {mu : Mutability} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true)
      (plain : isBufferCursorV2
        (.struct_ l [.ref mu (.slice elem)]) = false) :
    Typed next (.struct_ l [.ref mu (.slice elem)]) (.ref mu elem)
  | enumerate {l : StructLayout} {mu : Mutability} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true)
      (plain : isBufferCursorV2
        (.struct_ l [.ref mu (.slice elem), .int .isize false]) = false) :
    Typed next (.struct_ l [.ref mu (.slice elem), .int .isize false])
      (.tuple [.int .isize false, .ref mu elem])
  | zip {l : StructLayout} {mu nu : Mutability} {a b : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed next (.struct_ l [.ref mu (.slice a), .ref nu (.slice b)])
      (.tuple [.ref mu a, .ref nu b])
  | zip3 {l : StructLayout} {mu nu xi : Mutability} {a b c : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed next
      (.struct_ l [.ref mu (.slice a), .ref nu (.slice b), .ref xi (.slice c)])
      (.tuple [.tuple [.ref mu a, .ref nu b], .ref xi c])
  | chunks {l : StructLayout} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed next (.struct_ l [.ref .shared (.slice elem), .int .isize false, .unit])
      (.ref .shared (.slice elem))
  | enumerateChunks {l : StructLayout} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed next
      (.struct_ l [.ref .shared (.slice elem), .int .isize false, .int .isize false])
      (.tuple [.int .isize false, .ref .shared (.slice elem)])
  | nextBack {l : StructLayout} {mu : Mutability} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true)
      (plain : isBufferCursorV2
        (.struct_ l [.ref mu (.slice elem)]) = false) :
    Typed (nextBack elem) (.struct_ l [.ref mu (.slice elem)]) (.ref mu elem)
  | arrayNext {l : StructLayout} {elem : MirTy} {n : Nat}
      (state : StructIdRangeV2.iteratorState.has l.id = true)
      (data : isSupportedV2DataTy elem = true) :
    Typed arrayNext
      (.struct_ l [.int .isize false, .int .isize false, .array elem n]) elem
  | vecNext {l pad : StructLayout} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed (vecNext elem)
      (.struct_ l [.vec (.struct_ pad []), .int .isize false, .array elem 0]) elem
  | drainNext {l : StructLayout} {elem : MirTy}
      (state : StructIdRangeV2.iteratorState.has l.id = true) :
    Typed (drainNext elem)
      (.struct_ l [.ref .mut (.vec elem), .int .isize false, .int .isize false,
        .int .isize false]) elem

/-- An `Option` that the model represents as a payload enum. -/
@[expose] def enumOption : Option Val → Val
  | none => .adtVal 0 (.tuple [])
  | some x => .adtVal 1 (.tuple [x])

/-- The call returns an item, or none, as the value `out` of type `dst`. A slice
iterator yields references, whose `Option` is a type of its own. That of an item
from an array or a `Vec` may be a payload enum. -/
inductive Returns : Op → MirTy → MirTy → (Option Val → Val) → Prop where
  | option {op : Op} {item : MirTy} : Returns op item (.option item) .optionVal
  | arrayNext {item : MirTy} {l : AdtEnumLayout} {none_ some_ : StructLayout}
      (enum : optionTyIsNativeV2 item = false) :
    Returns arrayNext item
      (.adtEnum l [.struct_ none_ [], .struct_ some_ [item]]) enumOption
  | vecNext {item : MirTy} {l : AdtEnumLayout} {none_ some_ : StructLayout}
      (enum : optionTyIsNativeV2 item = false) :
    Returns (vecNext item) item
      (.adtEnum l [.struct_ none_ [], .struct_ some_ [item]]) enumOption
  | drainNext {item : MirTy} {l : AdtEnumLayout} {none_ some_ : StructLayout}
      (enum : optionTyIsNativeV2 item = false) :
    Returns (drainNext item) item
      (.adtEnum l [.struct_ none_ [], .struct_ some_ [item]]) enumOption

end Op

/-- The call reads the iterator `v` at `place` through its receiver `ptr`. -/
structure Ready (ty : MirTy) (m : MemoryState) (ptr : PtrVal)
    (place : MemPlace) (v : Val) : Prop where
  valid : refValidInMem m .mut ty (.ptr ptr) = .ok ()
  load : ∃ lay, layoutOfTyV2 ty = some lay ∧
    loadMutSwapEndpointV2 m ty lay ptr = .ok (some place, v)

private theorem optionItem {elem : MirTy} (x : Option Val) :
    optionItemV2 (.option elem) elem (.optionVal x) = .ok (.optionVal x) := by
  unfold optionItemV2
  dsimp only
  rw [mirTy_beq_refl]
  rfl

private theorem enumItem {elem : MirTy} {l : AdtEnumLayout} {a b : StructLayout}
    (enum : optionTyIsNativeV2 elem = false) (x : Option Val) :
    optionItemV2 (.adtEnum l [.struct_ a [], .struct_ b [elem]]) elem
      (.optionVal x) = .ok (Op.enumOption x) := by
  unfold optionItemV2
  dsimp only
  rw [enum, show adtOptionShapeV2 elem [.struct_ a [], .struct_ b [elem]] = true
    from mirTy_beq_refl elem]
  cases x <;> rfl

private theorem returned {op : Op} {item dst : MirTy} {out : Option Val → Val}
    (returns : op.Returns item dst out) (x : Option Val) :
    optionItemV2 dst item (.optionVal x) = .ok (out x) := by
  cases returns with
  | option => exact optionItem x
  | arrayNext enum | vecNext enum | drainNext enum => exact enumItem enum x

-- A borrowed buffer can use the same fields for a Take budget that
-- Enumerate uses for its index. Only the latter returns an indexed item.
private theorem Op.Typed.plain {op : Op} {ty item : MirTy}
    (typed : op.Typed ty item) : isBufferCursorV2 ty = false := by
  unfold isBufferCursorV2
  induction ty using isBufferCursorWith.fun_cases with
  | case1 id e =>
    cases typed with
    | iter _ h | nextBack _ h => exact h
  | case2 id e =>
    cases typed with
    | enumerate _ h => exact h
  | case3 id e _ | case4 id e _ => cases typed
  | case5 t a b c d => exact isBufferCursorWith.eq_5 isBytePairV2 t a b c d

private theorem nextDispatch {ty item : MirTy}
    {m m' : MemoryState} {ptr : PtrVal} {out : Option Val}
    (h : execIteratorNext m ty ptr (sliceNextValue m ty ptr)
      (storeIndirectV2 m ty) = .ok (.optionVal out, m'))
    (get : sliceIteratorItem ty = some item)
    (state : isSliceIteratorState ty = true)
    (plain : isBufferCursorV2 ty = false) :
    execCoreCallOpWithMemOutcome m .sliceNext [(.ref .mut ty, .ptr ptr)]
      (.option item) = .ok (.optionVal out) m' := by
  change execSliceIterator m .sliceNext [(.ref .mut ty, .ptr ptr)] _ = _
  unfold execSliceIterator
  dsimp only
  unfold cursorItemWith
  rw [ite_bool_false plain, get]
  dsimp only
  rw [state, mirTy_beq_refl]
  change CoreCallOutcome.ofExcept (execIteratorNext m ty ptr
    (sliceNextValue m ty ptr) (storeIndirectV2 m ty)) = _
  rw [h]
  rfl

/-- The call is a poll of the iterator that its receiver points to. -/
theorem Op.Typed.dispatch {op : Op} {ty item dst : MirTy}
    {out : Option Val → Val} (typed : op.Typed ty item)
    (returns : op.Returns item dst out) {m m' : MemoryState} {ptr : PtrVal}
    {x : Option Val}
    (h : execIteratorNext m ty ptr (op.take m ty ptr) (storeIndirectV2 m ty) =
      .ok (.optionVal x, m')) :
    execCoreCallOpWithMemOutcome m op.call [(.ref .mut ty, .ptr ptr)] dst =
      .ok (out x) m' := by
  have plain := typed.plain
  cases typed with
  | iter state _ => cases returns with | option => exact nextDispatch h rfl state plain
  | enumerate state _ =>
    cases returns with | option => exact nextDispatch h rfl state plain
  | zip state => cases returns with | option => exact nextDispatch h rfl state plain
  | zip3 state => cases returns with | option => exact nextDispatch h rfl state plain
  | chunks state =>
    cases returns with | option => exact nextDispatch h rfl state plain
  | enumerateChunks state =>
    cases returns with | option => exact nextDispatch h rfl state plain
  | @nextBack l mu elem state _ =>
    cases returns
    change execIteratorOp m .sliceNextBack
      [(.ref .mut (.struct_ l [.ref mu (.slice elem)]), .ptr ptr)] _ = _
    unfold execIteratorOp
    dsimp only
    rw [show isSliceIteratorState (.struct_ l [.ref mu (.slice elem)]) = true from
      state, mirTy_beq_refl, ite_bool_false (rfl : (!true || !true) = false)]
    refine (congrArg CoreCallOutcome.ofExcept ?_).trans
      (rfl : CoreCallOutcome.ofExcept (.ok (.optionVal x, m')) = _)
    exact h
  | @arrayNext l _ n state data =>
    have item_ := returned returns x
    have get : arrayIterItemsV2 (.struct_ l [.int .isize false, .int .isize false,
        .array item n]) = some (item, n) := by
      change (if (StructIdRangeV2.iteratorState.has l.id && isSupportedV2DataTy item) = true then
        some (item, n) else none) = _
      rw [state, data]; rfl
    change execIteratorOp m .arrayNext [(.ref .mut (.struct_ l [.int .isize false,
      .int .isize false, .array item n]), .ptr ptr)] _ = _
    unfold execIteratorOp
    dsimp only
    rw [get]
    dsimp only
    rw [show execIteratorNext m _ ptr arrayIterNextValue _ = _ from h]
    dsimp only
    rw [item_]
  | @vecNext l pad _ state =>
    have item_ := returned returns x
    have get : vecIterItemV2 (.struct_ l
        [.vec (.struct_ pad []), .int .isize false, .array item 0]) = some item := by
      change (if StructIdRangeV2.iteratorState.has l.id = true then some item else none) = _
      rw [state]; rfl
    change execIteratorOp m .vecNext [(.ref .mut (.struct_ l
      [.vec (.struct_ pad []), .int .isize false, .array item 0]), .ptr ptr)] _ = _
    unfold execIteratorOp
    dsimp only
    rw [get]
    dsimp only
    rw [show execIteratorNext m _ ptr (vecIterNextValue m item) _ = _ from h]
    dsimp only
    rw [item_]
  | @drainNext l _ state =>
    have item_ := returned returns x
    have get : drainItemV2 (.struct_ l [.ref .mut (.vec item), .int .isize false,
        .int .isize false, .int .isize false]) = some item := by
      change (if StructIdRangeV2.iteratorState.has l.id = true then some item else none) = _
      rw [state]; rfl
    change execIteratorOp m .drainNext [(.ref .mut (.struct_ l [.ref .mut (.vec item),
      .int .isize false, .int .isize false, .int .isize false]), .ptr ptr)] _ = _
    unfold execIteratorOp
    dsimp only
    rw [get]
    dsimp only
    rw [show execIteratorNext m _ ptr (drainNextValue m item) _ = _ from h]
    dsimp only
    rw [item_]

/-- Taking an item from `n` elements leaves fewer. -/
private theorem shorter {m : MemoryState} {elem : MirTy} {s x tail : Val}
    {width : Nat} {chunks : Bool}
    (h : sliceIteratorTake m elem s width chunks = .ok (some (x, tail))) :
    ∃ p q n k, s = .slicePtr p n ∧ tail = .slicePtr q k ∧ 0 < width ∧
      width ≤ n.toNat ∧ k.toNat = n.toNat - width := by
  unfold sliceIteratorTake at h
  cases s with
  | slicePtr p n =>
    dsimp only at h
    cases layout : layoutOfTyV2 elem with
    | none => rw [layout] at h; cases h
    | some lay =>
      rw [layout] at h
      dsimp only at h
      unfold sliceIteratorStep at h
      cases enough : Nat.blt 0 width && Nat.ble width n.toNat with
      | false => rw [enough] at h; cases h
      | true =>
        rw [enough] at h
        let ⟨pos, le⟩ := (bool_and_iff _ _).mp enough
        cases add : ptrAddInMem m lay.size p width with
        | error _ => rw [add] at h; cases h
        | ok q =>
          rw [add] at h
          cases h
          refine ⟨p, q, n, _, rfl, rfl, (nat_blt_iff _ _).mp pos,
            (nat_ble_iff _ _).mp le, ?_⟩
          exact u64_toNat_ofNat_of_lt
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64_toNat_lt n))
  | _ => cases h

private theorem unguarded {α : Type} {c : Bool} {k : FaultKind}
    {x : Except FaultKind α} {r : α}
    (h : (if c then Except.error k else x) = .ok r) : x = .ok r := by
  cases c with
  | true => cases h
  | false => exact h

private theorem minLt {a b c d : Nat} (h : a < c) (h' : b < d) :
    Nat.min a b < Nat.min c d := by
  have below : Nat.min a b ≤ a ∧ Nat.min a b ≤ b := by
    change (if a ≤ b then a else b) ≤ a ∧ (if a ≤ b then a else b) ≤ b
    cases Nat.decLe a b with
    | isTrue le => rw [ite_eq_left le]; exact ⟨Nat.le_refl _, le⟩
    | isFalse gt => rw [ite_eq_right gt]; exact ⟨Nat.le_of_not_le gt, Nat.le_refl _⟩
  change Nat.min a b < if c ≤ d then c else d
  cases Nat.decLe c d with
  | isTrue le => rw [ite_eq_left le]; exact Nat.lt_of_le_of_lt below.1 h
  | isFalse gt => rw [ite_eq_right gt]; exact Nat.lt_of_le_of_lt below.2 h'

/-- One item. -/
private theorem one {m : MemoryState} {elem : MirTy} {s x tail : Val}
    (h : sliceIteratorTake m elem s 1 false = .ok (some (x, tail))) :
    ∃ p q n k, s = .slicePtr p n ∧ tail = .slicePtr q k ∧ k.toNat < n.toNat := by
  let ⟨p, q, n, k, hs, ht, pos, le, eq⟩ := shorter h
  exact ⟨p, q, n, k, hs, ht, by rw [eq]; exact Nat.sub_lt (Nat.lt_of_lt_of_le pos le) pos⟩

/-- One chunk of `width` elements. -/
private theorem oneChunk {m : MemoryState} {elem : MirTy} {s x tail : Val}
    {width : Nat} (h : sliceIteratorTake m elem s width true = .ok (some (x, tail))) :
    ∃ p q n k, s = .slicePtr p n ∧ tail = .slicePtr q k ∧
      Nat.beq width 0 = false ∧ Nat.div k.toNat width < Nat.div n.toNat width := by
  let ⟨p, q, n, k, hs, ht, pos, le, eq⟩ := shorter h
  refine ⟨p, q, n, k, hs, ht, ?_, ?_⟩
  · cases z : width with
    | zero => rw [z] at pos; exact False.elim (Nat.lt_irrefl _ pos)
    | succ _ => rfl
  · rw [eq]
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.div_eq_sub_div pos le).symm

private theorem oneBack {m : MemoryState} {elem : MirTy} {s x front : Val}
    (h : sliceIteratorTakeBack m elem s = .ok (some (x, front))) :
    ∃ p n k, s = .slicePtr p n ∧ front = .slicePtr p k ∧ k.toNat < n.toNat := by
  unfold sliceIteratorTakeBack at h
  cases s with
  | slicePtr p n =>
    cases layout : layoutOfTyV2 elem with
    | none => rw [layout] at h; cases h
    | some lay =>
      rw [layout] at h
      dsimp only at h
      unfold sliceIteratorStep at h
      cases enough : Nat.blt 0 1 && Nat.ble 1 n.toNat with
      | false => rw [enough] at h; cases h
      | true =>
        rw [enough] at h
        have le := (nat_ble_iff _ _).mp ((bool_and_iff _ _).mp enough).2
        have h := show (match ptrAddInMem m lay.size p (n.toNat - 1) with
          | .error k => Except.error k
          | .ok last => .ok (some (Val.ptr last, Val.slicePtr p
            (UInt64.ofNat (n.toNat - 1))))) = _ from h
        cases add : ptrAddInMem m lay.size p (n.toNat - 1) with
        | error _ => rw [add] at h; cases h
        | ok q =>
          rw [add] at h
          cases h
          refine ⟨p, n, _, rfl, rfl, ?_⟩
          have lt := Nat.sub_lt le Nat.one_pos
          rw [u64_toNat_ofNat_of_lt (Nat.lt_trans lt (u64_toNat_lt n))]
          exact lt
  | _ => cases h

private theorem vecState {m : MemoryState} {elem : MirTy} {v : Val}
    {r : Val × Val} (h : vecIterNextValue m elem v = .ok r) :
    ∃ p cap stop i lay, v = .tuple [.vec p cap stop, .scalar i, .array []] ∧
      layoutOfTyV2 elem = some lay := by
  unfold vecIterNextValue at h
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases h
    | cons a rest =>
      cases rest with
      | nil => cases a <;> cases h
      | cons b rest =>
        cases rest with
        | nil => cases a <;> cases b <;> cases h
        | cons c rest =>
          cases a with
          | vec p cap stop =>
            cases b with
            | scalar i =>
              cases c with
              | array l =>
                cases l with
                | cons _ _ => cases rest <;> cases h
                | nil =>
                  cases rest with
                  | cons _ _ => cases h
                  | nil =>
                    cases layout : layoutOfTyV2 elem with
                    | none => rw [layout] at h; cases h
                    | some lay => exact ⟨p, cap, stop, i, lay, rfl, rfl⟩
              | _ => cases rest <;> cases h
            | _ => cases h
          | _ => cases h
  | _ => cases h

/-- The index after `i` is closer to the end `stop` of the items. -/
private theorem onward {i stop : Nat} (more : i < stop)
    (small : stop < Nat.pow 2 128) :
    stop - (BitVec.ofNat 128 (i + 1)).toNat < stop - i := by
  have same : Nat.mod (i + 1) (Nat.pow 2 128) = i + 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt more small)
  change stop - Nat.mod (i + 1) (Nat.pow 2 128) < _
  rw [same]
  exact Nat.sub_lt_sub_left more (Nat.lt_succ_self i)

private theorem arrayState {v : Val} {r : Val × Val}
    (h : arrayIterNextValue v = .ok r) :
    ∃ i stop items, v = .tuple [.scalar i, .scalar stop, .array items] := by
  unfold arrayIterNextValue at h
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases h
    | cons a vs =>
      cases a with
      | scalar i =>
        cases vs with
        | nil => cases h
        | cons b vs =>
          cases b with
          | scalar stop =>
            cases vs with
            | nil => cases h
            | cons c vs =>
              cases c with
              | array items =>
                cases vs with
                | cons _ _ => cases h
                | nil => exact ⟨i, stop, items, rfl⟩
              | _ => cases h
          | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem drainState {m : MemoryState} {elem : MirTy} {v : Val}
    {r : Val × Val} (h : drainNextValue m elem v = .ok r) :
    ∃ self i stop rest lay,
      v = .tuple [.ptr self, .scalar i, .scalar stop, .scalar rest] ∧
      layoutOfTyV2 elem = some lay := by
  unfold drainNextValue at h
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases h
    | cons a vs =>
      cases a with
      | ptr self =>
        cases vs with
        | nil => cases h
        | cons b vs =>
          cases b with
          | scalar i =>
            cases vs with
            | nil => cases h
            | cons c vs =>
              cases c with
              | scalar stop =>
                cases vs with
                | nil => cases h
                | cons d vs =>
                  cases d with
                  | scalar rest =>
                    cases vs with
                    | cons _ _ => cases h
                    | nil =>
                      cases layout : layoutOfTyV2 elem with
                      | none => rw [layout] at h; cases h
                      | some lay => exact ⟨self, i, stop, rest, lay, rfl, rfl⟩
                  | _ => cases h
              | _ => cases h
          | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem failed {j k : FaultKind} {u : Unit} (c : Bool)
    (h : (if c then Except.error j else Except.error k) = .ok u) : False := by
  cases c <;> cases h

/-- The elements of a valid slice of any type lie in memory. -/
private theorem sliceChecked {m : MemoryState} {mu : Mutability} {elem : MirTy}
    {p : PtrVal} {n : UInt64}
    (valid : refsValidInMem m (.ref mu (.slice elem)) (.slicePtr p n) = true) :
    ∃ lay a, layoutOfTyV2 elem = some lay ∧
      sliceRefRawCheck m (Mutability.beq mu .mut) lay.size lay.alignLog2 p n =
        .ok a := by
  unfold refsValidInMem at valid
  cases h : refValidInMem m mu (.slice elem) (.slicePtr p n) with
  | error _ => rw [h] at valid; cases valid
  | ok _ =>
    unfold refValidInMem at h
    dsimp only at h
    cases ok : !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem with
    | true =>
      rw [ok, ite_bool_true rfl] at h
      unfold sharedBufferValidV2 at h
      dsimp only at h
      cases mu with
      | «mut» => cases h
      | shared =>
        have h := unguarded h
        cases layout : layoutOfTyV2 elem with
        | none => rw [layout] at h; cases h
        | some lay =>
          rw [layout] at h
          dsimp only at h
          cases raw : sliceRefRawCheck (entryMemoryWithCaller ⟨m.allocations⟩)
              false lay.size lay.alignLog2 p n with
          | ok a => exact ⟨lay, a, rfl, raw⟩
          | error k => rw [raw] at h; cases h
    | false =>
      rw [ok] at h
      cases layout : layoutOfTyV2 elem with
      | none => rw [layout] at h; cases h
      | some lay =>
        rw [layout] at h
        cases raw : sliceRefRawCheck m (Mutability.beq mu .mut) lay.size
            lay.alignLog2 p n with
        | ok a => exact ⟨lay, a, rfl, raw⟩
        | error k =>
          cases elem with
          | int _ _ =>
            change (match sliceFromRawPartsCheck m (Mutability.beq mu .mut) lay.size
              lay.alignLog2 p n with
              | .error k => Except.error k
              | .ok _ => .ok ()) = _ at h
            unfold sliceFromRawPartsCheck at h
            rw [raw] at h
            cases h
          | _ =>
            dsimp only at h
            rw [raw] at h
            exact False.elim (failed _ h)

/-- An iterator from which a call takes an item has fewer items left. This holds
in every memory, so the body of a loop may write to the items. -/
theorem Op.Typed.fewer {op : Op} {ty item : MirTy} (typed : op.Typed ty item)
    {m : MemoryState} {ptr : PtrVal} {v x tail : Val} {n : Nat}
    (h : op.take m ty ptr v = .ok (.optionVal (some x), tail))
    (left : iteratorItemsLeft v = some n) :
    ∃ k, iteratorItemsLeft tail = some k ∧ k < n := by
  have plain := typed.plain
  cases typed with
  | @iter l mu elem _ _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    cases v with
    | tuple vs =>
      cases vs with
      | nil => cases h
      | cons s rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          cases t : sliceIteratorTake m elem s 1 false with
          | error _ => rw [t] at h; cases h
          | ok r =>
            rw [t] at h
            cases r with
            | none => cases h
            | some r =>
              let ⟨_, _⟩ := r
              cases h
              let ⟨_, _, _, _, hs, ht, lt⟩ := one t
              cases hs; cases ht; cases left
              exact ⟨_, rfl, lt⟩
    | _ => cases h
  | @enumerate l mu elem _ _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    let ⟨s, i, eq⟩ : ∃ s i, v = .tuple [s, .scalar i] := by
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | nil => cases h
          | cons i rest =>
            cases rest with
            | cons _ _ => cases i <;> cases h
            | nil =>
              cases i with
              | scalar i => exact ⟨s, i, rfl⟩
              | _ => cases h
      | _ => cases h
    cases eq
    dsimp only at h
    cases t : sliceIteratorTake m elem s 1 false with
    | error _ => rw [t] at h; cases h
    | ok r =>
      rw [t] at h
      cases r with
      | none => cases h
      | some r =>
        let ⟨_, _⟩ := r
        cases h
        let ⟨_, _, _, _, hs, ht, lt⟩ := one t
        cases hs; cases ht; cases left
        exact ⟨_, rfl, lt⟩
  | @zip l mu nu a b _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    let ⟨s, t, eq⟩ : ∃ s t, v = .tuple [s, t] := by
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | nil => cases h
          | cons t rest =>
            cases rest with
            | cons _ _ => cases h
            | nil => exact ⟨s, t, rfl⟩
      | _ => cases h
    cases eq
    dsimp only at h
    cases hs : sliceIteratorTake m a s 1 false with
    | error _ => rw [hs] at h; cases h
    | ok r =>
      cases ht : sliceIteratorTake m b t 1 false with
      | error _ => rw [hs, ht] at h; cases r <;> cases h
      | ok r' =>
        rw [hs, ht] at h
        cases r with
        | none => cases h
        | some r =>
          cases r' with
          | none => cases h
          | some r' =>
            let ⟨_, _⟩ := r
            let ⟨_, _⟩ := r'
            cases h
            let ⟨_, _, _, _, es, et, lt⟩ := one hs
            let ⟨_, _, _, _, es', et', lt'⟩ := one ht
            cases es; cases et; cases es'; cases et'; cases left
            exact ⟨_, rfl, minLt lt lt'⟩
  | @zip3 l mu nu xi a b c _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    let ⟨s, t, u, eq⟩ : ∃ s t u, v = .tuple [s, t, u] := by
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | nil => cases h
          | cons t rest =>
            cases rest with
            | nil => cases h
            | cons u rest =>
              cases rest with
              | cons _ _ => cases h
              | nil => exact ⟨s, t, u, rfl⟩
      | _ => cases h
    cases eq
    dsimp only at h
    cases hs : sliceIteratorTake m a s 1 false with
    | error _ => rw [hs] at h; cases h
    | ok r =>
      cases ht : sliceIteratorTake m b t 1 false with
      | error _ => rw [hs, ht] at h; cases r <;> cases h
      | ok r' =>
        cases hu : sliceIteratorTake m c u 1 false with
        | error _ => rw [hs, ht, hu] at h; cases r <;> cases r' <;> cases h
        | ok r'' =>
          rw [hs, ht, hu] at h
          cases r with
          | none => cases h
          | some r =>
            cases r' with
            | none => cases h
            | some r' =>
              cases r'' with
              | none => cases h
              | some r'' =>
                let ⟨_, _⟩ := r
                let ⟨_, _⟩ := r'
                let ⟨_, _⟩ := r''
                cases h
                let ⟨_, _, _, _, e, f, lt⟩ := one hs
                let ⟨_, _, _, _, e', f', lt'⟩ := one ht
                let ⟨_, _, _, _, e'', f'', lt''⟩ := one hu
                cases e; cases f; cases e'; cases f'; cases e''; cases f''
                cases left
                exact ⟨_, rfl, minLt (minLt lt lt') lt''⟩
  | @chunks l elem _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    let ⟨s, w, eq⟩ : ∃ s w, v = .tuple [s, .scalar w, .unit] := by
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | nil => cases h
          | cons w rest =>
            cases rest with
            | nil => cases w <;> cases h
            | cons u rest =>
              cases rest with
              | cons _ _ => cases w <;> cases u <;> cases h
              | nil =>
                cases w with
                | scalar w =>
                  cases u with
                  | unit => exact ⟨s, w, rfl⟩
                  | _ => cases h
                | _ => cases u <;> cases h
      | _ => cases h
    cases eq
    dsimp only at h
    cases t : sliceIteratorTake m elem s w.bits.toNat true with
    | error _ => rw [t] at h; cases h
    | ok r =>
      rw [t] at h
      cases r with
      | none => cases h
      | some r =>
        let ⟨_, _⟩ := r
        cases h
        let ⟨_, _, _, _, hs, ht, ne, lt⟩ := oneChunk t
        cases hs; cases ht
        unfold iteratorItemsLeft at left
        dsimp only at left
        rw [ne] at left
        cases left
        refine ⟨_, ?_, lt⟩
        change (if Nat.beq w.bits.toNat 0 = true then none
          else some (Nat.div _ w.bits.toNat)) = _
        rw [ne]
        rfl
  | @enumerateChunks l elem _ =>
    have h := unguarded (show sliceNextValue m _ ptr v = _ from h)
    rw [ite_bool_false plain] at h
    let ⟨s, w, i, eq⟩ : ∃ s w i, v = .tuple [s, .scalar w, .scalar i] := by
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | nil => cases h
          | cons w rest =>
            cases rest with
            | nil => cases w <;> cases h
            | cons i rest =>
              cases rest with
              | cons _ _ => cases w <;> cases i <;> cases h
              | nil =>
                cases w with
                | scalar w =>
                  cases i with
                  | scalar i => exact ⟨s, w, i, rfl⟩
                  | _ => cases h
                | _ => cases i <;> cases h
      | _ => cases h
    cases eq
    dsimp only at h
    cases t : sliceIteratorTake m elem s w.bits.toNat true with
    | error _ => rw [t] at h; cases h
    | ok r =>
      rw [t] at h
      cases r with
      | none => cases h
      | some r =>
        let ⟨_, _⟩ := r
        cases h
        let ⟨_, _, _, _, hs, ht, ne, lt⟩ := oneChunk t
        cases hs; cases ht
        unfold iteratorItemsLeft at left
        dsimp only at left
        rw [ne] at left
        cases left
        refine ⟨_, ?_, lt⟩
        change (if Nat.beq w.bits.toNat 0 = true then none
          else some (Nat.div _ w.bits.toNat)) = _
        rw [ne]
        rfl
  | @nextBack l mu elem _ _ =>
    change (if sliceCursorValid m (.struct_ l [.ref mu (.slice elem)]) ptr v then
      sliceNextBackValue m elem v else .error .unsupported) = _ at h
    cases ok : sliceCursorValid m (.struct_ l [.ref mu (.slice elem)]) ptr v with
    | false => rw [ok] at h; cases h
    | true =>
      rw [ok] at h
      have h := show sliceNextBackValue m elem v = _ from h
      unfold sliceNextBackValue at h
      cases v with
      | tuple vs =>
        cases vs with
        | nil => cases h
        | cons s rest =>
          cases rest with
          | cons _ _ => cases h
          | nil =>
            dsimp only at h
            cases t : sliceIteratorTakeBack m elem s with
            | error _ => rw [t] at h; cases h
            | ok r =>
              rw [t] at h
              cases r with
              | none => cases h
              | some r =>
                let ⟨_, _⟩ := r
                cases h
                let ⟨_, _, _, hs, ht, lt⟩ := oneBack t
                cases hs; cases ht; cases left
                exact ⟨_, rfl, lt⟩
      | _ => cases h
  | arrayNext _ _ =>
    let ⟨i, stop, items, eq⟩ := arrayState h
    cases eq
    have h := show arrayIterNextValue
      (.tuple [.scalar i, .scalar stop, .array items]) =
        .ok (.optionVal (some x), tail) from h
    unfold arrayIterNextValue at h
    dsimp only at h
    cases ended : Nat.ble stop.bits.toNat i.bits.toNat with
    | true => rw [ended] at h; cases h
    | false =>
      rw [ended] at h
      have h := show (match Trusted.MirSemantics.getElem? items i.bits.toNat with
        | none => Except.error FaultKind.unsupported
        | some x => .ok (Val.optionVal (some x), Val.tuple
          [iteratorUsize (i.bits.toNat + 1), .scalar stop, .array items])) = _
        from h
      cases found : Trusted.MirSemantics.getElem? items i.bits.toNat with
      | none => rw [found] at h; cases h
      | some _ =>
        rw [found] at h
        cases h; cases left
        exact ⟨_, rfl, onward ((nat_ble_false_iff _ _).mp ended) stop.bits.isLt⟩
  | vecNext _ =>
    let ⟨p, cap, stop, i, lay, eq, layout⟩ := vecState h
    cases eq
    have h := show vecIterNextValue m item _ = _ from h
    unfold vecIterNextValue at h
    rw [layout] at h
    dsimp only at h
    cases ended : Nat.ble stop.toNat i.bits.toNat with
    | true => rw [ended] at h; cases h
    | false =>
      rw [ended] at h
      have h := show (match takeVecItem m item lay p i.bits.toNat with
        | .error k => Except.error k
        | .ok x => .ok (Val.optionVal (some x),
          Val.tuple [.vec p cap stop, iteratorUsize (i.bits.toNat + 1),
            .array []])) = _ from h
      cases t : takeVecItem m item lay p i.bits.toNat with
      | error _ => rw [t] at h; cases h
      | ok _ =>
        rw [t] at h
        cases h; cases left
        exact ⟨_, rfl, onward ((nat_ble_false_iff _ _).mp ended)
          (Nat.lt_trans (u64_toNat_lt stop) (by decide))⟩
  | drainNext _ =>
    let ⟨self, i, stop, rest, lay, eq, layout⟩ := drainState h
    cases eq
    have h := show drainNextValue m item _ = _ from h
    unfold drainNextValue at h
    rw [layout] at h
    dsimp only at h
    cases ended : Nat.ble stop.bits.toNat i.bits.toNat with
    | true => rw [ended] at h; cases h
    | false =>
      rw [ended] at h
      have h := show (match readVecFromRef m true item self with
        | .error k => Except.error k
        | .ok vec =>
          match takeVecItem m item lay vec.ptr i.bits.toNat with
          | .error k => .error k
          | .ok x => .ok (Val.optionVal (some x), Val.tuple [.ptr self,
              iteratorUsize (i.bits.toNat + 1), .scalar stop, .scalar rest])) =
        _ from h
      cases read : readVecFromRef m true item self with
      | error _ => rw [read] at h; cases h
      | ok vec =>
        rw [read] at h
        dsimp only at h
        cases t : takeVecItem m item lay vec.ptr i.bits.toNat with
        | error _ => rw [t] at h; cases h
        | ok _ =>
          rw [t] at h
          cases h; cases left
          exact ⟨_, rfl, onward ((nat_ble_false_iff _ _).mp ended)
            stop.bits.isLt⟩

/-- The rest of a slice after a skip has no more elements. -/
private theorem skipped {m : MemoryState} {elem : MirTy} {s rest : Val} {k : Nat}
    (h : sliceIteratorSkip m elem s k = .ok rest) :
    ∃ p q n j, s = .slicePtr p n ∧ rest = .slicePtr q j ∧ j.toNat ≤ n.toNat := by
  unfold sliceIteratorSkip at h
  cases s with
  | slicePtr p n =>
    dsimp only at h
    cases layout : layoutOfTyV2 elem with
    | none => rw [layout] at h; cases h
    | some lay =>
      rw [layout] at h
      dsimp only at h
      cases add : ptrAddInMem m lay.size p
          (if Nat.ble n.toNat k then n.toNat else k) with
      | error _ => rw [add] at h; cases h
      | ok q =>
        rw [add] at h
        cases h
        refine ⟨p, q, n, _, rfl, rfl, ?_⟩
        rw [u64_toNat_ofNat_of_lt
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64_toNat_lt n))]
        exact Nat.sub_le _ _
  | _ => cases h

/-- An `Iterator::nth` that finds an item leaves fewer items behind. `Skip`
calls it once, to pass over the first items. -/
theorem nth_fewer {m : MemoryState} {elem : MirTy} {v x tail : Val} {k n : Nat}
    (taken : sliceNthValue m elem v k = .ok (.optionVal (some x), tail))
    (left : iteratorItemsLeft v = some n) :
    ∃ j, iteratorItemsLeft tail = some j ∧ j < n := by
  unfold sliceNthValue at taken
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases taken
    | cons s more =>
      cases more with
      | cons _ _ => cases taken
      | nil =>
        dsimp only at taken
        cases skip : sliceIteratorSkip m elem s k with
        | error _ => rw [skip] at taken; cases taken
        | ok rest =>
          rw [skip] at taken
          dsimp only at taken
          cases item : sliceIteratorTake m elem rest 1 false with
          | error _ => rw [item] at taken; cases taken
          | ok found =>
            rw [item] at taken
            cases found with
            | none => cases taken
            | some pair =>
              let ⟨_, _⟩ := pair
              cases taken
              let ⟨_, _, _, _, hs, hrest, le⟩ := skipped skip
              let ⟨_, _, _, _, hrest', htail, lt⟩ := one item
              cases hs; cases hrest; cases hrest'; cases htail; cases left
              exact ⟨_, rfl, Nat.lt_of_lt_of_le lt le⟩
  | _ => cases taken

/-- What a call leaves of the slice of `n` elements at `p`: `k` elements. `at_`
is the address of element `index`. For `next` that is element 1, where the rest
starts, and for `next_back` it is the last element, which the call takes. -/
structure Taken (m : MemoryState) (elem : MirTy) (p : PtrVal) (n : UInt64)
    (index : Nat) (at_ : PtrVal) (k : UInt64) : Prop where
  address : ∃ lay, layoutOfTyV2 elem = some lay ∧
    ptrAddInMem m lay.size p index = .ok at_
  length : k.toNat + 1 = n.toNat

/-- An ordinary iterator can take the next item of any valid slice. -/
theorem take_next {m : MemoryState} {l : StructLayout} {mu : Mutability}
    {elem : MirTy} {ptr p : PtrVal} {n : UInt64}
    (plain : isBufferCursorV2 (.struct_ l [.ref mu (.slice elem)]) = false)
    (valid : refsValidInMem m (.struct_ l [.ref mu (.slice elem)])
      (.tuple [.slicePtr p n]) = true)
    (apart : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.struct_ l [.ref mu (.slice elem)]),
        .struct_ l [.ref mu (.slice elem)]]
      [.ptr ptr, .tuple [.slicePtr p n]]) = true) :
    (n.toNat = 0 ∧
      Op.next.take m (.struct_ l [.ref mu (.slice elem)]) ptr
        (.tuple [.slicePtr p n]) = .ok (.optionVal none, .tuple [.slicePtr p n])) ∨
    ∃ q k, Taken m elem p n 1 q k ∧
      Op.next.take m (.struct_ l [.ref mu (.slice elem)]) ptr
        (.tuple [.slicePtr p n]) =
          .ok (.optionVal (some (.ptr p)), .tuple [.slicePtr q k]) := by
  have guard : (!refsValidInMem m (.struct_ l [.ref mu (.slice elem)])
      (.tuple [.slicePtr p n]) || !spansPairwiseDisjoint (valueAccessSpansList m
        [.ref .mut (.struct_ l [.ref mu (.slice elem)]),
          .struct_ l [.ref mu (.slice elem)]]
        [.ptr ptr, .tuple [.slicePtr p n]])) = false := by
    rw [valid, apart]; rfl
  let ⟨lay, a, layout, raw⟩ := sliceChecked (bool_and_left valid)
  change (n.toNat = 0 ∧ sliceNextValue m _ ptr _ = _) ∨
    ∃ q k, Taken m elem p n 1 q k ∧ sliceNextValue m _ ptr _ = _
  unfold sliceNextValue
  rw [guard]
  dsimp only
  rw [ite_bool_false plain]
  unfold sliceIteratorTake sliceIteratorStep
  dsimp only
  rw [layout]
  dsimp only
  cases some_ : Nat.ble 1 n.toNat with
  | false =>
    exact .inl ⟨Nat.lt_one_iff.mp ((nat_ble_false_iff _ _).mp some_), rfl⟩
  | true =>
    have le := (nat_ble_iff _ _).mp some_
    let ⟨q, add⟩ := Slice.slicePrefixAdd raw le
    refine .inr ⟨q, UInt64.ofNat (n.toNat - 1), ⟨⟨lay, layout, add⟩, ?_⟩, ?_⟩
    · rw [u64_toNat_ofNat_of_lt
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64_toNat_lt n))]
      exact Nat.sub_add_cancel le
    · change (match (match ptrAddInMem m lay.size p 1 with
        | .error k => Except.error k
        | .ok tail => .ok (some (Val.ptr p, Val.slicePtr tail
          (UInt64.ofNat (n.toNat - 1))))) with
        | .error k => Except.error k
        | .ok none => .ok (Val.optionVal none, Val.tuple [.slicePtr p n])
        | .ok (some (x, tail)) =>
          .ok (Val.optionVal (some x), Val.tuple [tail])) = _
      rw [add]

/-- `next_back` on an iterator over a valid slice of any type succeeds. -/
theorem take_nextBack {m : MemoryState} {l : StructLayout} {mu : Mutability}
    {elem : MirTy} {ptr p : PtrVal} {n : UInt64}
    (valid : refsValidInMem m (.struct_ l [.ref mu (.slice elem)])
      (.tuple [.slicePtr p n]) = true)
    (apart : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.struct_ l [.ref mu (.slice elem)]),
        .struct_ l [.ref mu (.slice elem)]]
      [.ptr ptr, .tuple [.slicePtr p n]]) = true) :
    (n.toNat = 0 ∧
      (Op.nextBack elem).take m (.struct_ l [.ref mu (.slice elem)]) ptr
        (.tuple [.slicePtr p n]) = .ok (.optionVal none, .tuple [.slicePtr p n])) ∨
    ∃ last k, Taken m elem p n (n.toNat - 1) last k ∧
      (Op.nextBack elem).take m (.struct_ l [.ref mu (.slice elem)]) ptr
        (.tuple [.slicePtr p n]) =
          .ok (.optionVal (some (.ptr last)), .tuple [.slicePtr p k]) := by
  have guard : sliceCursorValid m (.struct_ l [.ref mu (.slice elem)]) ptr
      (.tuple [.slicePtr p n]) = true := (bool_and_iff _ _).mpr ⟨valid, apart⟩
  have poll : (Op.nextBack elem).take m (.struct_ l [.ref mu (.slice elem)]) ptr
      (.tuple [.slicePtr p n]) =
        sliceNextBackValue m elem (.tuple [.slicePtr p n]) := by
    change (if sliceCursorValid m _ ptr _ then sliceNextBackValue m elem _
      else .error .unsupported) = _
    rw [guard]
    exact ite_bool_true rfl
  let ⟨lay, a, layout, raw⟩ := sliceChecked (bool_and_left valid)
  have back : sliceNextBackValue m elem (.tuple [.slicePtr p n]) =
      (match (match sliceIteratorStep n.toNat 1 with
        | none => Except.ok none
        | some remaining =>
          match ptrAddInMem m lay.size p remaining with
          | .error k => .error k
          | .ok last => .ok (some (Val.ptr last, Val.slicePtr p
            (UInt64.ofNat remaining)))) with
        | .error k => .error k
        | .ok none => .ok (.optionVal none, .tuple [.slicePtr p n])
        | .ok (some (x, front)) => .ok (.optionVal (some x), .tuple [front])) := by
    unfold sliceNextBackValue
    dsimp only
    unfold sliceIteratorTakeBack
    rw [layout]
    rfl
  unfold sliceIteratorStep at back
  cases some_ : Nat.ble 1 n.toNat with
  | false =>
    rw [some_] at back
    exact .inl ⟨Nat.lt_one_iff.mp ((nat_ble_false_iff _ _).mp some_),
      poll.trans back⟩
  | true =>
    have le := (nat_ble_iff _ _).mp some_
    let ⟨last, add⟩ := Slice.slicePrefixAdd raw (Nat.sub_le n.toNat 1)
    refine .inr ⟨last, UInt64.ofNat (n.toNat - 1), ⟨⟨lay, layout, add⟩, ?_⟩,
      poll.trans (back.trans ?_)⟩
    · rw [u64_toNat_ofNat_of_lt
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64_toNat_lt n))]
      exact Nat.sub_add_cancel le
    · rw [some_]
      change (match (match ptrAddInMem m lay.size p (n.toNat - 1) with
        | .error k => Except.error k
        | .ok last => .ok (some (Val.ptr last, Val.slicePtr p
          (UInt64.ofNat (n.toNat - 1))))) with
        | .error k => Except.error k
        | .ok none => .ok (Val.optionVal none, Val.tuple [.slicePtr p n])
        | .ok (some (x, front)) =>
          .ok (Val.optionVal (some x), Val.tuple [front])) = _
      rw [add]

/-- A call that finds no item leaves the memory as it is. -/
theorem Ready.stop {op : Op} {ty item dst : MirTy} {out : Option Val → Val}
    {m : MemoryState} {ptr : PtrVal} {place : MemPlace} {v v' : Val}
    (ready : Ready ty m ptr place v) (typed : op.Typed ty item)
    (returns : op.Returns item dst out)
    (h : op.take m ty ptr v = .ok (.optionVal none, v')) :
    execCoreCallOpWithMemOutcome m op.call [(.ref .mut ty, .ptr ptr)] dst =
      .ok (out none) m := by
  let ⟨_, layout, load⟩ := ready.load
  refine typed.dispatch returns ?_
  unfold execIteratorNext
  rw [ready.valid, layout]
  dsimp only
  rw [load]
  dsimp only
  rw [h]
  exact Slice.onEmpty_plain ty v
    (match storeIndirectV2 m ty place v' with
     | .error k => .error k
     | .ok m1 => .ok (.optionVal none, m1))
    (.ok (.optionVal none, m)) typed.plain

/-- A call that takes an item stores the iterator with the items after it. -/
theorem Ready.yield {op : Op} {ty item dst : MirTy} {out : Option Val → Val}
    {m m' : MemoryState} {ptr : PtrVal} {place : MemPlace} {v x tail : Val}
    (ready : Ready ty m ptr place v) (typed : op.Typed ty item)
    (returns : op.Returns item dst out)
    (h : op.take m ty ptr v = .ok (.optionVal (some x), tail))
    (store : storeIndirectV2 m ty place tail = .ok m') :
    execCoreCallOpWithMemOutcome m op.call [(.ref .mut ty, .ptr ptr)] dst =
      .ok (out (some x)) m' := by
  let ⟨_, layout, load⟩ := ready.load
  refine typed.dispatch returns ?_
  unfold execIteratorNext
  rw [ready.valid, layout]
  dsimp only
  rw [load]
  dsimp only
  rw [h]
  dsimp only
  rw [store]

/-- A run ends if each round that does not end the run itself leads to another
one with a smaller measure, such as the number of items left. -/
theorem runs_of_fewer {p : Program} {post : TerminalOut → Prop}
    {Inv : Nat → State → Prop}
    (round : ∀ n s, Inv n s →
      RunsV2 p post s ∨ ∃ k t, k < n ∧ RunsToV2 p s t ∧ Inv k t)
    {n : Nat} {s : State} (start : Inv n s) : RunsV2 p post s := by
  have go : ∀ fuel n s, n < fuel → Inv n s → RunsV2 p post s := by
    intro fuel
    induction fuel with
    | zero => intro n s lt; exact False.elim (Nat.not_lt_zero _ lt)
    | succ f ih =>
      intro n s lt inv
      cases round n s inv with
      | inl ends => exact ends
      | inr more =>
        let ⟨k, t, less, steps, next⟩ := more
        exact runsToV2_runsV2 steps
          (ih k t (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ lt)) next)
  exact go _ n s (Nat.lt_succ_self _) start

/-- `runs_of_fewer` from the start of a query. -/
theorem terminates_of_runs {p : Program} {q : Query} {start s : State}
    {post : TerminalOut → Prop} (init : initStateV2 p q = .ok start)
    (enter : RunsToV2 p start s) (runs : RunsV2 p post s) :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out := by
  let ⟨_, exec⟩ := execProgV2_of_runsV2 init (runsToV2_runsV2 enter runs)
  exact wellFormed_and_spec_of_execV2_base p q _ post exec

/-- The static facts about one call in a captured loop. All of them hold by
`rfl`. The program is a part of the type, so that the facts about one program do
not serve for another. -/
structure Site (p : Program) (op : Op) (ty item : MirTy) where
  id : DefId
  block : BasicBlockId
  index : Nat
  arg : Operand
  dst : Nat
  target : BasicBlockId
  body : Body
  dstTy : MirTy
  out : Option Val → Val
  active : ∀ l, activeFrameBody p (frameV2 id block index l) = some body
  lookup : ∃ bb uw,
    Trusted.MirSemantics.getElem? body.basicBlocks block = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements index = none ∧
    Nat.beq index bb.statements.length = true ∧
    bb.terminator = .coreCall op.call [arg] ⟨dst, []⟩ (some target) uw
  result : Trusted.MirSemantics.getElem? body.locals dst = some dstTy
  typed : op.Typed ty item
  returns : op.Returns item dstTy out

namespace Site

variable {p : Program} {op : Op} {ty item : MirTy}

abbrev args (site : Site p op ty item) : List Operand := [site.arg]

abbrev place (site : Site p op ty item) : Place := ⟨site.dst, []⟩

abbrev before (site : Site p op ty item) (cm : CallerMemory)
    (locals : List LocalSlot) (mem : MemoryState) : State :=
  stateV2 (frameV2 site.id site.block site.index locals) cm mem

abbrev after (site : Site p op ty item) (cm : CallerMemory)
    (locals : List LocalSlot) (mem : MemoryState) : State :=
  stateV2 (frameV2 site.id site.target 0 locals) cm mem

/-- The step that makes the call, from its result. -/
theorem step (site : Site p op ty item) (cm : CallerMemory)
    {l l₁ l₂ : List LocalSlot} {m m₁ m₂ m₃ : MemoryState} {ptr : PtrVal}
    {value : Val}
    (adm : coreCallOperandsAdmittedV2 l op.call site.args site.place = true)
    (args : evalArgOperandsV2 site.body.locals l m site.args =
      .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁))
    (call : execCoreCallOpWithMemOutcome m₁ op.call
      [(.ref .mut ty, .ptr ptr)] site.dstTy = .ok value m₂)
    (write : writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy
      value = .ok (l₂, m₃)) :
    evalStepV2 p (site.before cm l m) = .step (site.after cm l₂ m₃) := by
  let ⟨_, _, bb, stmt, len, term⟩ := site.lookup
  exact evalStepV2_coreCall_ok (site.active l) bb stmt len term rfl
    site.result args call write adm (by cases op <;> rfl)

/-- What the proof author shows about one round of the loop, which starts at the
call with the iterator `v`. The code after a call that found an item ends the
run, or it comes back to the call with the iterator `tail` that the call stored.
It may change the rest of the memory. -/
@[expose] def Round (site : Site p op ty item) (cm : CallerMemory)
    (Inv : Val → List LocalSlot → MemoryState → Prop)
    (post : TerminalOut → Prop) (v : Val) (l : List LocalSlot)
    (m : MemoryState) : Prop :=
  coreCallOperandsAdmittedV2 l op.call site.args site.place = true ∧
  ∃ ptr place l₁ m₁,
    evalArgOperandsV2 site.body.locals l m site.args =
      .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁) ∧
    Ready ty m₁ ptr place v ∧
    ((∃ v' l₂ m₂, op.take m₁ ty ptr v = .ok (.optionVal none, v') ∧
        writePlaceV2 site.body.locals l₁ m₁ site.place site.dstTy
          (site.out none) = .ok (l₂, m₂) ∧
        RunsV2 p post (site.after cm l₂ m₂)) ∨
      ∃ x tail m₂ l₃ m₃,
        op.take m₁ ty ptr v = .ok (.optionVal (some x), tail) ∧
        storeIndirectV2 m₁ ty place tail = .ok m₂ ∧
        writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy
          (site.out (some x)) = .ok (l₃, m₃) ∧
        (RunsV2 p post (site.after cm l₃ m₃) ∨
          ∃ next mem, RunsToV2 p (site.after cm l₃ m₃) (site.before cm next mem) ∧
            Inv tail next mem))

/-- The loop ends, whatever the number of items `n`. -/
theorem runs (site : Site p op ty item) {cm : CallerMemory}
    {Inv : Val → List LocalSlot → MemoryState → Prop} {post : TerminalOut → Prop}
    (round : ∀ v l m, Inv v l m → site.Round cm Inv post v l m)
    {v : Val} {l : List LocalSlot} {m : MemoryState} {n : Nat}
    (left : iteratorItemsLeft v = some n) (first : Inv v l m) :
    RunsV2 p post (site.before cm l m) := by
  refine runs_of_fewer (Inv := fun n s => ∃ v l m, s = site.before cm l m ∧
    iteratorItemsLeft v = some n ∧ Inv v l m) ?_ ⟨v, l, m, rfl, left, first⟩
  intro n s ⟨v, l, m, eq, left, inv⟩
  cases eq
  let ⟨adm, _, _, _, _, args, ready, more⟩ := round v l m inv
  cases more with
  | inl stop =>
    let ⟨_, _, _, empty, write, finish⟩ := stop
    exact .inl (runsV2_step
      (site.step cm adm args (ready.stop site.typed site.returns empty) write)
      finish)
  | inr more =>
    let ⟨_, _, _, _, _, taken, store, write, rest⟩ := more
    have step := site.step cm adm args
      (ready.yield site.typed site.returns taken store) write
    cases rest with
    | inl finish => exact .inl (runsV2_step step finish)
    | inr back =>
      let ⟨next, mem, steps, inv⟩ := back
      let ⟨k, left', less⟩ := site.typed.fewer taken left
      exact .inr ⟨k, _, less, .step step steps, _, next, mem, rfl, left', inv⟩

/-- The query ends without a fault, in a result that satisfies `post`. The proof
author reaches the first call and shows each round. -/
theorem terminates (site : Site p op ty item) {q : Query} {start : State}
    {Inv : Val → List LocalSlot → MemoryState → Prop} {post : TerminalOut → Prop}
    {v : Val} {l : List LocalSlot} {m : MemoryState} {n : Nat}
    (init : initStateV2 p q = .ok start)
    (enter : RunsToV2 p start (site.before q.callerMem l m))
    (left : iteratorItemsLeft v = some n) (first : Inv v l m)
    (round : ∀ v l m, Inv v l m → site.Round q.callerMem Inv post v l m) :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out :=
  terminates_of_runs init enter (site.runs round left first)

end Site

end Anneal.LoopInvV2.Items

end
