-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.LeafField
public import Anneal.MirWp.TbCalls

@[expose] public section

namespace Anneal.Redb.LeafHeader
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Anneal.Redb.LeafField

abbrev machine := MirTy.int .isize false
abbrev asWord (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

structure CountField (m : MemoryState) (aid : Nat) (off : UInt64) (a : Allocation)
    (n : Nat) : Prop where
  baseOk : SharedBorrow.InMemory m aid off.toNat 56 3 a
  limit : a.bytes.length < Nat.pow 2 64
  decoded : decodeValV2 .little machine ((a.bytes.drop (off.toNat + 48)).take 8) =
    .ok (some (asWord n))
  plain : tbBytesHaveNoProv ((a.bytes.drop (off.toNat + 48)).take 8) = true

structure Header (m : MemoryState) (v : Val) (n : Nat) : Prop where
  count : ∃ aid off a, v = argument aid off ∧ CountField m aid off a n
  valid : refValidInMemTb m .shared leaf v { isFreeze := true } none [] = .ok ()
  nested : tbEntryNestedRefsValid m accessor v = .ok ()
  fit : n ≤ 65535

variable {m : MemoryState} {s u : StateTb} {v : Val} {tv : TbTagVal} {n : Nat}

theorem Header.keep (h : Header s.mem v n) (pres : Preserve s u) : Header u.mem v n := by
  rw [pres.mem]
  exact h

theorem Header.ref (h : Header s.mem v n) (live : Shared s leaf v tv) : Ref s leaf v tv := by
  let ⟨_, _, _, shape, _⟩ := h.count
  exact ⟨live, h.valid, by rw [shape]; rfl⟩

-- The receiver and the bytes it borrows may overlap. Both are shared.
-- None of the scalar fields or the byte slice owns a further buffer.
private abbrev Span := Bool × AllocId × Nat × Nat

private theorem filtered (xs tail : List Span)
    (shared : ∀ q, spanDisjointWith (false,q) tail = true ∧ spansPairwiseDisjoint tail = true)
    (p : AllocId × Nat × Nat) :
    spanDisjointWith (false,p) (xs.filter (fun s => !s.1) ++ tail) = true ∧
    spansPairwiseDisjoint (xs.filter (fun s => !s.1) ++ tail) = true := by
  induction xs generalizing p with
  | nil => exact shared p
  | cons head xs ih =>
    let ⟨b,q⟩ := head
    cases b with
    | true => exact ih p
    | false =>
      let ys := xs.filter (fun s => !s.1) ++ tail
      change (true && spanDisjointWith (false,p) ys) = true ∧
        (spanDisjointWith (false,q) ys && spansPairwiseDisjoint ys) = true
      rw [Bool.true_and, (ih p).1, (ih q).1, (ih q).2]
      exact ⟨rfl,rfl⟩

private def Plain (m : MemoryState) (ts : List MirTy) :=
  ∀ vs, tbNestedRefsWalkList m true (tbNestedRefsValidAt m 1) ts vs = .ok () →
    tbOwnerBorrowSpanList m ts vs = .ok []

private theorem plain_cons {ty : MirTy} {ts : List MirTy}
    (value : ∀ v, tbOwnerBorrowSpans m ty v = .ok []) (rest : Plain m ts) :
    Plain m (ty :: ts) := by
  intro vs h
  cases vs with
  | nil => cases h
  | cons v vs =>
    rw [tbNestedRefsWalkList] at h
    cases eq : tbNestedRefsWalk m true (tbNestedRefsValidAt m 1) ty v with
    | error k => rw [eq] at h; cases h
    | ok u =>
      rw [eq] at h
      rw [tbOwnerBorrowSpanList, value, rest vs h]
      rfl

private theorem no_buffers (m : MemoryState) (v : Val)
    (h : tbNestedRefsValidAt m 2 leaf v = .ok ()) :
    tbOwnerBorrowSpans m leaf v = .ok [] := by
  have word : ∀ x, tbOwnerBorrowSpans m machine x = .ok [] := fun _ => rfl
  have width : ∀ x, tbOwnerBorrowSpans m (.option machine) x = .ok [] := by
    intro x
    cases x with
    | optionVal w => cases w <;> rfl
    | _ => rfl
  have bytes : ∀ x, tbOwnerBorrowSpans m (.ref .shared (.slice (.int .i8 false))) x =
      .ok [] := by intro x; cases x <;> rfl
  have nil : Plain m [] := by
    intro vs eq
    cases vs <;> first | rfl | cases eq
  have fields := plain_cons bytes (plain_cons width (plain_cons width (plain_cons word nil)))
  cases v <;> first | rfl | exact fields _ h

private theorem loans {aid : Nat} {off : UInt64}
    (nested : tbEntryNestedRefsValid m accessor (argument aid off) = .ok ()) :
    ∃ xs : List Span, tbOwnerBorrowSpans m accessor (argument aid off) =
      .ok (xs.filter (fun s => !s.1)) := by
  let v := argument aid off
  change (match tbLoadRefPointee m leaf v with
    | .error k => .error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt m 2 leaf dv) = Except.ok () at nested
  have expand : tbOwnerBorrowSpans m accessor v = (match tbLoadRefPointee m leaf v with
    | .error k => .error k
    | .ok none => .error .undefined
    | .ok (some dv) =>
      match tbOwnerBorrowSpans m leaf dv with
      | .ok more => .ok ((refAccessSpans leaf dv).filter (fun s => !s.1) ++ more)
      | .error k => .error k) := rfl
  rw [expand]
  cases h : tbLoadRefPointee m leaf v with
  | error k => rw [h] at nested; cases nested
  | ok opt =>
    cases opt with
    | none =>
      change (match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          match decodeValV2 profileV2TargetEndian leaf ((a.bytes.drop off.toNat).take 56) with
          | .ok (some dv) => .ok (some dv)
          | .ok none => .error .undefined
          | .error k => .error k) = Except.ok none at h
      cases find : findAllocation aid m.allocations with
      | none => rw [find] at h; cases h
      | some a =>
        rw [find] at h
        dsimp only at h
        cases dec : decodeValV2 profileV2TargetEndian leaf
            ((a.bytes.drop off.toNat).take 56) with
        | error k => rw [dec] at h; cases h
        | ok w => rw [dec] at h; cases w <;> cases h
    | some dv =>
      rw [h] at nested
      dsimp only
      rw [no_buffers m dv nested]
      dsimp only
      rw [List.append_nil]
      exact ⟨_, rfl⟩

private theorem shared_roots (xs : List Span) :
    (embeddedRootsV2 xs).all ownedRootSelfOkV2 = true ∧
    (∀ id, (embeddedRootsV2 xs).all (ownedRootPairOkV2 (false,some id,[])) = true) ∧
    ownedRootsPairwiseOkV2 (embeddedRootsV2 xs) = true := by
  induction xs with
  | nil => exact ⟨rfl, fun _ => rfl, rfl⟩
  | cons x xs ih =>
    have step : embeddedRootsV2 (x :: xs) = (false,some x.2.1,[]) :: embeddedRootsV2 xs :=
      rfl
    rw [step, ownedRootsPairwiseOkV2, ih.2.1 x.2.1, ih.2.2]
    exact ⟨ih.1, ih.2.1, rfl⟩

private theorem embedded_append (xs ys : List Span) :
    embeddedRootsV2 xs ++ embeddedRootsV2 ys = embeddedRootsV2 (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (false,some x.2.1,[])) ih

/-- The caller owns no heap storage through the accessor. Account
for its backing page even if it aliases a shared input slice. -/
theorem accessor_owned {m : MemoryState} {aid : Nat} {off : UInt64}
    {ts : List MirTy} {vs : List Val} (ys : List (Bool × AllocId × Nat × Nat))
    (h : ownedRootsListWithVTablesV2 [] m ts vs = some (embeddedRootsV2 ys)) :
    ownedTreeOkWithVTablesV2 [] m (accessor :: ts) (argument aid off :: vs) = true := by
  let xs := addByteViewSpanV2 m (accessor,argument aid off) []
  have root : ownedRootsWithVTablesV2 [] m accessor (argument aid off) =
      some ((false,some aid,[]) :: embeddedRootsV2 xs) := rfl
  rw [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, root, h]
  dsimp only
  rw [List.cons_append, embedded_append]
  have all := shared_roots ((false,aid,0,0) :: (xs ++ ys))
  let roots := embeddedRootsV2 ((false,aid,0,0) :: (xs ++ ys))
  change (roots.all ownedRootSelfOkV2 && ownedRootsPairwiseOkV2 roots) = true
  rw [all.1, all.2.2]
  rfl

/-- The receiver's backing slice is also checked against each caller
ownership root. Shared roots have no exclusive footprint. -/
theorem accessor_refs {m : MemoryState} {aid : Nat} {off : UInt64}
    {ts : List MirTy} {vs : List Val}
    (nested : tbEntryNestedRefsValid m accessor (argument aid off) = .ok ())
    (ys : List (Bool × AllocId × Nat × Nat))
    (own : ownedRootsListWithVTablesV2 [] m ts vs = some (embeddedRootsV2 ys))
    (noneHeld : tbOwnerBorrowSpanList m ts vs = .ok [])
    (valid : tbRefsValidList { localFacts := [] } m 1
      (accessor :: ts) (argument aid off :: vs) [] = true) :
    entryRefsValidTb { localFacts := [] } m 1
      (accessor :: ts) (argument aid off :: vs) [] = true := by
  let xs := addByteViewSpanV2 m (accessor,argument aid off) []
  have root : ownedRootsWithVTablesV2 [] m accessor (argument aid off) =
      some ((false,some aid,[]) :: embeddedRootsV2 xs) := rfl
  let ⟨spans, eq⟩ := loans nested
  rw [entryRefsValidTb, valid, Bool.true_and, tbOwnerBorrowSpanList, eq, noneHeld,
    ownedRootsListWithVTablesV2, root, own]
  dsimp only
  rw [List.append_nil, List.cons_append, embedded_append]
  cases spans.filter (fun s => !s.1) with
  | nil => rfl
  | cons s ss =>
    dsimp only
    have ok := shared_roots ((false,aid,0,0) :: (xs ++ ys))
    have all : ∀ items : List Span, items.all (fun s =>
        (embeddedRootsV2 ((false,aid,0,0) :: (xs ++ ys))).all
          (ownedRootPairOkV2 (false,some s.2.1,[]))) = true := by
      intro items
      induction items with
      | nil => rfl
      | cons x items ih =>
        rw [List.all_cons, ok.2.1, ih]
        rfl
    exact all (s :: ss)

/-- Adding the reader's shared bytes preserves the disjointness
test for a shared key, index slice or list of immediate integers. -/
theorem accessor_disjoint {m : MemoryState} {aid : Nat} {off : UInt64}
    {ts : List MirTy} {vs : List Val}
    (nested : tbEntryNestedRefsValid m accessor (argument aid off) = .ok ())
    (shared : ∀ q, let tail := tbEntryValueSpans { localFacts := [] } m 2 ts vs
      spanDisjointWith (false,q) tail = true ∧ spansPairwiseDisjoint tail = true) :
    spansPairwiseDisjoint
      (tbEntryValueSpans { localFacts := [] } m 1
        (accessor :: ts) (argument aid off :: vs)) = true := by
  let tail := tbEntryValueSpans { localFacts := [] } m 2 ts vs
  let ⟨xs, ok⟩ := loans nested
  change spansPairwiseDisjoint ((false, aid, off.toNat, 56) ::
    ((match tbOwnerBorrowSpans m accessor (argument aid off) with
      | .ok ys => ys | .error _ => []) ++ tail)) = true
  rw [ok]
  dsimp only
  have safe := filtered xs tail shared (aid,off.toNat,56)
  rw [spansPairwiseDisjoint, safe.1, safe.2]
  rfl

theorem Header.call (h : Header m v n) : Valid m [(accessor,v)] [accessor] [v] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, rfl, accessor_refs h.nested [] rfl rfl ?_,
    accessor_owned [] rfl, accessor_disjoint h.nested (fun _ => ⟨rfl,rfl⟩)⟩
  have ok : refsValidInMemTb m accessor (argument aid off) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
  dsimp only [tbRefsValidList]
  rw [ok, h.nested]
  rfl

abbrev countPlace : Place := ⟨1, [.deref, .field 3 machine]⟩

variable {aid : Nat} {off : UInt64} {a : Allocation}

theorem CountField.read (h : CountField s.mem aid off a n)
    (shared : Shared s leaf (argument aid off) tv) :
    let ls := [unset, live (argument aid off)]
    ∃ u, evalOperandToSlotTb [machine, accessor] ls [.none, tv] s (.copy countPlace) =
      .ok (machine, some (asWord n), .none, ls, [.none, tv], u) ∧ Stable s u := by
  have field : Field s.mem aid off 6 8 machine (asWord n) :=
    ⟨rfl, Nat.le_refl _, a, h.baseOk, h.limit, h.decoded, h.plain⟩
  exact field.copy shared [unset, live (argument aid off)] [.none,tv]

abbrev numAt (k : Link) (id : Nat) (s : StateTb) (v : Val)
    (tv : TbTagVal) (i : Nat) (out : LocalSlot) :=
  k.atPc s id 0 i [out, live v] [.none, tv]

/-- Read the count slot of an actual LeafAccessor. The getter body may
appear at different indices in different selected units. -/
theorem num_pairs {p : Program} {id : Nat} {body : Body} {bb : BasicBlock}
    (k : Link) (h : Header s.mem v n) (shared : Shared s leaf v tv)
    (hb : get p.bodies id = some body) (start : get body.basicBlocks 0 = some bb)
    (pc : get bb.statements 0 = some (.assign (localPlace 0) (.use (.copy countPlace))))
    (hmeta : lookupBodyTbMeta id body.tbMeta [] = { localFacts := [] })
    (ls : body.locals = [machine, accessor]) (vt : body.vtables = []) :
    ∃ u, Steps p (numAt k id s v tv 0 unset) (numAt k id u v tv 1 (word n)) ∧
      Stable s u := by
  let ⟨aid, offset, alloc, shape, field⟩ := h.count
  subst v
  let arg := argument aid offset
  let t := numAt k id s arg tv 0 unset
  have init : Stable s t := overlay _ _
  let ⟨u, operandOk, ready⟩ := field.read (s := t) (shared.keep init.toPreserve)
  let getter := Rvalue.use (.copy countPlace)
  have rhs : evalRvalueTb { localFacts := [] } (some 0) body.locals [unset, live arg] [.none,tv]
      t machine getter body.vtables =
      .ok (asWord n, .none, [unset, live arg], [.none,tv], u) := by
    rw [ls, vt]
    unfold evalRvalueTb
    dsimp only [getter]
    rw [operandOk]
    rfl
  have valid : checkValV2 (asWord n) machine = true := by
    apply checkVal_scalar_of_toNat_lt
    have small := Nat.lt_of_le_of_lt h.fit (by decide : 65535 < Nat.pow 2 128)
    rw [bv_toNat_ofNat_of_lt small]
    exact Nat.lt_of_le_of_lt h.fit (by decide)
  refine ⟨u, Steps.one ?_, init.trans ready⟩
  refine statement hb start pc hmeta (assign (s' := u) ?_ ?_ rhs
    (write_local valid rfl rfl rfl) ?_) <;> rw [ls] <;> rfl

end Anneal.Redb.LeafHeader
