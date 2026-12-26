-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorCow

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {n : Nat}

abbrev result (m : Method) (v : Val) := live (cow v) :: m.initial.drop 1
abbrev outTags (m : Method) (t : TbTagVal) := wrapped t :: (m.tags 3 []).drop 1

abbrev slots (m : Method) (v : Val) :=
  m.result v ++ List.replicate 16 dead ++ tail

abbrev done (m : Method) (s : StateTb) (v : Val) (t : TbTagVal) :=
  m.k.atPc s 3 20 3 (m.slots v) (m.outTags t)

abbrev filled (m : Method) (n : Nat) (v : Val) (guard : LocalSlot) :=
  m.result v ++ (m.afterAdd n).drop 3 ++ firstGuard ++ [guard, dead, dead, dead]

abbrev join (m : Method) (s : StateTb) (n : Nat) (v : Val) (t : TbTagVal) (guard : LocalSlot) :=
  m.k.atPc s 3 20 0 (m.filled n v guard ++ List.replicate 7 dead) (m.outTags t)

theorem release (m : Method) (s : StateTb) (n : Nat) (v : Val) (t : TbTagVal)
    (guard : LocalSlot) (cases_ : guard = dead ∨ guard = unset) :
    Steps prog (m.join s n v t guard) (m.done s v t) := by
  let q := m.k.atPc s 3 20 1 (m.filled n v dead ++ List.replicate 7 dead) (m.outTags t)
  refine Steps.move (t := q) ?_ ?_
  · cases cases_ with
    | inl h | inr h => subst guard; rfl
  exact Steps.move rfl (Steps.one rfl)

abbrev fallbackSlots (m : Method) (n : Nat) (guard arg : LocalSlot) :=
  m.afterAdd n ++ firstGuard ++ [guard] ++ List.replicate 9 dead ++ [arg]

abbrev fallback (m : Method) (s : StateTb) (n : Nat) (guard : LocalSlot) :=
  m.k.atPc s 3 19 0 (m.fallbackSlots n guard dead) (m.tags 3 [])

theorem full (h : m.Ready s xs ys) (n : Nat) (guard : LocalSlot)
    (cases_ : guard = dead ∨ guard = unset) :
    ∃ z t, Steps prog (m.fallback s n guard) (m.done z m.a.val t) ∧
      Stable s z ∧ View z m.a.val t xs := by
  let st := m.k.atPc s 3 19 1 (m.fallbackSlots n guard unset) (m.tags 3 [])
  let ls := m.fallbackSlots n guard (live m.a.val)
  have activate : Steps prog (m.fallback s n guard) st := Steps.one rfl
  have loan : ∃ u t, Steps prog st (m.k.atPc u 3 19 2 ls (m.tags 34 [t])) ∧
      Stable s u ∧ Ref u bytes m.a.val t :=
    Borrowed.borrow (src := 1) (dst := 34) (ts' := fun t => m.tags 34 [t])
      h.left.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, keep, ref⟩ := loan
  let q := m.k.atPc u 3 19 2 ls (m.tags 34 [t])
  have overlay : Stable u q := overlay _ _
  have prior := keep.trans overlay
  have view := h.left.view.retag prior.mem (ref.live.keep overlay.toPreserve)
  let ⟨z, a, pack, after, result⟩ := Cow.pack (src := 34) (ls := ls) (ts := m.tags 34 [t])
    (ls' := m.fallbackSlots n guard unset) (ts' := m.tags 3 []) view rfl
  let post (i : Nat) (slot : LocalSlot) := m.k.atPc z 3 19 i
    (m.filled n m.a.val guard ++ List.replicate 6 dead ++ [slot]) (m.outTags a)
  refine ⟨z, a, (activate.thenDo step).thenDo ?_, prior.trans after, result⟩
  refine Steps.move (t := post 3 unset) ?_ ?_
  · exact statement (body := ByteMir.body_3) rfl rfl rfl rfl
      (assign (s' := z) rfl rfl pack (write_local (Cow.check view) rfl rfl rfl) rfl)
  exact Steps.move (t := post 4 dead) rfl
    (Steps.move rfl (m.release z n m.a.val a guard cases_))

end Separator.Method
