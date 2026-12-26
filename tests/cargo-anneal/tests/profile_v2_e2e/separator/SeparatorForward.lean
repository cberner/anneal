-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorResume

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {v : Val} {t : TbTagVal} {raw : List UInt8}

abbrev savedResult (e : Entry) (s : StateTb) (v : Val) (t : TbTagVal) :=
  Caller.root.atPc s 0 30 2 (e.parameters (live (cow v)) dead dead)
    (e.tags 17 [wrapped t])

theorem skipChecks (e : Entry) (s : StateTb) (v : Val) (t : TbTagVal) :
    Steps prog (e.after s v t) (e.savedResult s v t) := by
  let mid (b i : Nat) (xs : List LocalSlot) :=
    Caller.root.atPc s 0 b i
      ((e.parameters (live (cow v)) dead dead).take 18 ++ xs ++
        List.replicate (12-xs.length) dead ++ unused) (e.tags 17 [wrapped t])
  let late (b i : Nat) (x y : LocalSlot) :=
    Caller.root.atPc s 0 b i
      ((e.parameters (live (cow v)) dead dead).take 33 ++ [x, y] ++ unused.drop 5)
      (e.tags 17 [wrapped t])
  refine Steps.move (t := mid 12 1 [unset]) rfl ?_
  refine Steps.move (t := mid 12 2 []) rfl ?_
  refine Steps.move (t := mid 12 3 [dead, dead, unit]) rfl ?_
  refine Steps.move (t := mid 12 4 [dead, dead, unit, unset]) rfl ?_
  refine Steps.move (t := mid 12 5 [dead, dead, unit, flag false]) rfl ?_
  refine Steps.move (t := mid 20 0 [dead, dead, unit, unset]) rfl ?_
  refine Steps.move (t := mid 20 1 [dead, dead, unit, unset]) rfl ?_
  refine Steps.move (t := mid 21 0 [dead, dead, unit, unset]) rfl ?_
  refine Steps.move (t := mid 21 1 [dead, dead, unit]) rfl ?_
  refine Steps.move (t := mid 21 2 []) rfl ?_
  refine Steps.move (t := late 21 3 unit dead) rfl ?_
  refine Steps.move (t := late 21 4 unit unset) rfl ?_
  refine Steps.move (t := late 21 5 unit (flag false)) rfl ?_
  refine Steps.move (t := late 29 0 unit unset) rfl ?_
  refine Steps.move (t := late 29 1 unit unset) rfl ?_
  refine Steps.move (t := late 30 0 unit unset) rfl ?_
  refine Steps.move (t := late 30 1 unit dead) rfl ?_
  exact Steps.one rfl

abbrev finalSlots (e : Entry) (v : Val) (tmp : LocalSlot) :=
  live (cow v) :: (e.parameters tmp dead dead).drop 1
abbrev finalTags (e : Entry) (t : TbTagVal) := wrapped t :: (e.tags 3 []).drop 1
abbrev finalState (e : Entry) (s : StateTb) (v : Val) (t : TbTagVal) :=
  Caller.root.atPc s 0 31 0 (e.finalSlots v dead) (e.finalTags t)

theorem forward (e : Entry) (view : View s v t raw) :
    ∃ u r, Steps prog (e.after s v t) (e.finalState u v r) ∧ Stable s u ∧ View u v r raw := by
  let q := e.savedResult s v t
  have frame : Stable s q := overlay _ _
  let ⟨u, r, retag, keep, output⟩ := Cow.forward
    (ls := e.parameters (live (cow v)) dead dead) (ts := e.tags 17 [wrapped t])
    (ls' := e.parameters unset dead dead) (ts' := e.tags 3 []) (view.keep frame.toPreserve) rfl
  let post (i : Nat) (tmp : LocalSlot) :=
    Caller.root.atPc u 0 30 i (e.finalSlots v tmp) (e.finalTags r)
  refine ⟨u, r, (e.skipChecks s v t).thenDo ?_, frame.trans keep, output⟩
  refine Steps.move (t := post 3 unset) ?_ ?_
  · exact statement (body := ByteMir.body_0) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl retag (write_local (Cow.check view) rfl rfl rfl) rfl)
  exact Steps.move (t := post 4 dead) rfl (Steps.one rfl)

end Separator.Entry
