-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorReturn

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {n : Nat}

abbrev refs (m : Method) (s : StateTb) (n i : Nat) (left right : LocalSlot)
    (t u w : TbTagVal) :=
  m.k.atPc s 3 16 i (m.cutSlots n [left, right, live (partVal m.b n)]) (m.tags 28 [t, u, w])

theorem rightLoans (part : View s (partVal m.b n) l (ys.take n)) :
    ∃ z t u, Steps prog (m.piece s n l 2 dead dead)
      (m.refs z n 4 (live (partVal m.b n)) (live (partVal m.b n)) t u l) ∧
      Stable s z ∧ View z (partVal m.b n) t (ys.take n) := by
  let v := partVal m.b n
  have one : ∃ u t, Steps prog (m.piece s n l 2 dead dead)
      (m.refs u n 3 unset (live v) .none t l) ∧
      Stable s u ∧ Ref u bytes v t :=
    Borrowed.borrow (src := 30) (dst := 29) (ts' := fun t => m.tags 29 [t, l])
      part.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, keep, ref⟩ := one
  have two : ∃ z w, Steps prog (m.refs u n 3 unset (live v) .none t l)
      (m.refs z n 4 (live v) (live v) w t l) ∧ Stable u z ∧ Ref z bytes v w :=
    Borrowed.borrow (src := 29) (dst := 28) (ts' := fun w => m.tags 28 [w, t, l])
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z, w, next, after, last⟩ := two
  exact ⟨z, w, t, step.thenDo next, keep.trans after,
    part.retag (keep.trans after).mem last.live⟩

theorem partialKey (h : m.Ready s xs ys) (lt : n < m.b.len.toNat) :
    ∃ z t, Steps prog (m.cutStart s n) (m.done z (partVal m.b n) t) ∧
      Stable s z ∧ View z (partVal m.b n) t (ys.take n) := by
  let v := partVal m.b n
  let ⟨u, l, first, prior, part⟩ := shorten h lt
  let ⟨w, a, b, steps, keep, view⟩ := rightLoans (ys := ys) part
  let q := m.refs w n 4 (live v) (live v) a b l
  have frame : Stable w q := overlay _ _
  have loan := view.keep frame.toPreserve
  let ⟨z, t, pack, after, result⟩ := Cow.pack (src := 28)
    (ls := m.cutSlots n [live v, live v, live v]) (ts := m.tags 28 [a, b, l])
    (ls' := m.cutSlots n [unset, live v, live v]) (ts' := m.tags 29 [b, l]) loan rfl
  let post (i : Nat) (slots : List LocalSlot) (tags : List TbTagVal) := m.k.atPc z 3 16 i
    (m.filled n v unset ++ slots ++ List.replicate (7 - slots.length) dead)
    (wrapped t :: (m.tags 29 tags).drop 1)
  refine ⟨z, t, (first.thenDo steps).thenDo ?_, ((prior.trans keep).trans frame).trans after, result⟩
  refine Steps.move (t := post 5 [unset, live v, live v] [b, l]) ?_ ?_
  · exact statement (body := ByteMir.body_3) rfl rfl rfl rfl
      (assign (s' := z) rfl rfl pack (write_local (Cow.check loan) rfl rfl rfl) rfl)
  refine Steps.move (t := post 6 [unset, live v] [b]) rfl ?_
  refine Steps.move (t := post 7 [unset] []) rfl ?_
  refine Steps.move (t := post 8 [] []) rfl ?_
  exact Steps.move rfl (m.release z n v t unset (.inr rfl))

end Separator.Method
