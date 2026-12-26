-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorField

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (one two three)

structure Invocation where
  k : Link
  id : Nat
  tag : TbTagVal

namespace Invocation

abbrev arg (c : Invocation) := Local.pointer c.id
abbrev locals (c : Invocation) (first second l r : LocalSlot) :=
  [unset, live RedbPredicate.receiver, live c.arg, first, second, l, r]
abbrev tags (c : Invocation) (x y l r : TbTagVal) :=
  [.none, .ptrTag none, c.tag, x, y, l, r]
abbrev point (c : Invocation) (s : StateTb) (i : Nat) (a b : LocalSlot)
    (t u : TbTagVal) :=
  c.k.atPc s 4 0 i (c.locals a b dead dead) (c.tags t u .none .none)

abbrev start (c : Invocation) (s : StateTb) :=
  c.point s 0 dead dead .none .none
abbrev fields (c : Invocation) (s : StateTb) (a b : Address) :=
  c.point s 4 (live a.val) (live b.val) a.tag b.tag

structure Input (c : Invocation) (s : StateTb) (x y : UInt8) : Prop where
  live : Shared s ByteMir.ty_7 c.arg c.tag
  items : ∃ a b, (Local.pair a b).Stored s c.id ∧ a.Data s x ∧ b.Data s y

variable {c : Invocation} {s u : StateTb} {x y : UInt8}

theorem Input.keep (h : c.Input s x y) (p : Preserve s u) : c.Input u x y := by
  let ⟨a, b, stored, lhs, rhs⟩ := h.items
  let g := Grows.ofPreserve p
  exact ⟨h.live.keep p, a, b, stored.grow g, lhs.grow g, rhs.grow g⟩

-- A projected &&u8 carries both the tag on the field in the tuple
-- and the tag of the original &u8 stored there.
structure Field (a : Address) (s : StateTb) (x : UInt8) : Prop where
  item : ∃ p : Address, a.Holds s one p.val p.tag ∧ p.Data s x

theorem Field.grow {a : Address} (f : Field a s x) (g : Grows s u) :
    Field a u x := by
  let ⟨p, h, v⟩ := f.item
  exact ⟨p, h.grow g, v.grow g⟩

abbrev source (i : Side) : Place := ⟨2, [.deref, .field i.field one]⟩

private theorem member (h : c.Input s x y) (i : Side) (dst : Nat)
    (a b : LocalSlot) (t r : TbTagVal) :
    ∃ u, ∃ p : Address, evalRvalueTb {} (some dst) ByteMir.body_4.locals (c.locals a b dead dead)
        (c.tags t r .none .none) s two (.ref .shared (source i)) [] =
        .ok (p.val, p.tag, c.locals a b dead dead, c.tags t r .none .none, u) ∧
      Stable s u ∧ Field p u (i.pick x y) := by
  let ⟨l, q, stored, left, right⟩ := h.items
  let ls := c.locals a b dead dead
  let ts := c.tags t r .none .none
  have addr : placeAddrTb ByteMir.body_4.locals ls ts s 2 (source i).projection =
      .ok (one, .shared, i.ptr c.id, tbExtractPtrTag? c.tag, ls, ts, s) := by
    refine Eq.trans (b := (match findAllocation c.id s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some obj =>
        if !obj.live || !isInBounds obj 0 16 || !isAligned obj 0 3 then .error .undefined
        else .ok (one, .shared, i.ptr c.id, tbExtractPtrTag? c.tag, ls, ts, s))) ?_ ?_
    · cases i <;> rfl
    rw [stored.find]
    rfl
  let ⟨u, tag, step, keep, loan⟩ := (i.alias h.live).share
  let ⟨z, same⟩ := address_tag (size := 7) loan rfl
  subst tag
  have data : (i.pick l q).Data s (i.pick x y) := by
    cases i
    · exact left
    · exact right
  have valid := (i.word stored).valid data
  let g := Grows.ofPreserve keep.toPreserve
  refine ⟨u, ⟨c.id, i.offset, z⟩, ?_, keep, ⟨i.pick l q, ⟨loan, ?_⟩, data.grow g⟩⟩
  · change evalRefRvalueTb {} dst ByteMir.body_4.locals ls ts s two .shared (source i) [] = _
    have read : evalRefRvalueTb {} dst ByteMir.body_4.locals ls ts s two .shared (source i) [] =
        (match placeAddrTb ByteMir.body_4.locals ls ts s 2 (source i).projection with
        | .error k => .error k
        | .ok (ty, m, ptr, parent, ls', ts', u) =>
          if true && Mutability.beq m .shared && Mutability.beq .shared .mut then
            .error .undefined
          else if !MirTy.beq two (.ref .shared ty) then .error .unsupported
          else match refValidInMemTb u.mem .shared ty (.ptr ptr) {} none [] with
          | .error k => .error k
          | .ok () =>
            match tbReborrowVal u none .default_ false two (.ptr ptr)
                (.ptrTag parent) {} none [] [] with
            | .error k => .error k
            | .ok (v, tag) => .ok (.ptr ptr, tag, ls', ts', v)) := by
      cases i <;> rfl
    rw [read, addr]
    dsimp only
    erw [valid, step]
    rfl
  · intro v more
    exact ((i.word stored).grow (g.trans more)).load (.inl rfl)

theorem project (h : c.Input s x y) :
    ∃ u a b, Steps prog (c.start s) (c.fields u a b) ∧
      Stable s u ∧ Field a u x ∧ Field b u y := by
  let st := c.point s 1 unset dead .none .none
  have init : Stable s st := overlay _ _
  let ⟨v, a, l, keep, left⟩ := member (h.keep init.toPreserve) .left 3 unset dead .none .none
  have step : Steps prog (c.start s) (c.point v 2 (live a.val) dead a.tag .none) := by
    refine Steps.move (t := st) rfl (Steps.one ?_)
    exact statement rfl rfl rfl rfl
      (assign (s' := v) rfl rfl l (write_local rfl rfl rfl rfl) rfl)
  let mid := c.point v 3 (live a.val) unset a.tag .none
  have before : Stable v mid := overlay _ _
  have total := (init.trans keep).trans before
  let ⟨u, b, r, stay, right⟩ := member (h.keep total.toPreserve) .right 4
    (live a.val) unset a.tag .none
  refine ⟨u, a, b, step.thenDo ?_, total.trans stay,
    left.grow (.ofPreserve (before.trans stay).toPreserve), right⟩
  refine Steps.move (t := mid) rfl (Steps.one ?_)
  exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl r (write_local rfl rfl rfl rfl) rfl)

end Invocation

end Separator
