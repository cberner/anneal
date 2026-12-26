-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorMethod
import LeafWidthRead

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

-- The outer branch_separator checks Value::fixed_width before calling
-- Key::separator. The two release-mode debug assertions after the call
-- do not evaluate either comparison.
structure Entry where
  a : Key
  b : Key
  t : TbTagVal
  r : TbTagVal

namespace Entry

abbrev method (e : Entry) (k : Link) (l r : TbTagVal) : Method := ⟨k, e.a, e.b, l, r⟩
abbrev Ready (e : Entry) := (e.method Caller.root e.t e.r).Ready

abbrev tags (e : Entry) (i : Nat) (ts : List TbTagVal) :=
  [.none, e.t, e.r] ++ List.replicate (i-3) .none ++ ts ++ List.replicate (46-i-ts.length) .none

abbrev args (e : Entry) := [unset, live e.a.val, live e.b.val]
abbrev unused := [unset, unset, unit] ++ List.replicate 10 dead ++ [unset, unset, unit]

abbrev head (e : Entry) := e.args ++ List.replicate 8 dead
abbrev tail := [unset] ++ List.replicate 14 dead ++ unused

abbrev slots (e : Entry) (width : List LocalSlot) :=
  e.head ++ width ++ List.replicate (4-width.length) dead ++ tail

abbrev fixed (e : Entry) (s : StateTb) (i : Nat) (slots : List LocalSlot) :=
  Caller.root.atPc s 0 7 i (e.slots slots) (e.tags 3 [])

abbrev call (e : Entry) (s : StateTb) := e.fixed s 6 [unit, unset, unset, unset]

abbrev result (e : Entry) (s : StateTb) :=
  Caller.root.atPc s 0 8 0 (e.slots [unit, unset, unset, live (.optionVal none)]) (e.tags 3 [])

theorem prepare (e : Entry) (s : StateTb) :
    Steps prog (first s e.a e.b e.t e.r) (e.call s) := by
  let boot (b i : Nat) (x y : LocalSlot) := Caller.root.atPc s 0 b i
    (e.args ++ [x, y] ++ List.replicate 10 dead ++ tail) (e.tags 3 [])
  have start : first s e.a e.b e.t e.r = boot 0 0 dead dead := rfl
  rw [start]
  refine Steps.move (t := boot 0 1 unit dead) rfl ?_
  refine Steps.move (t := boot 0 2 unit unset) rfl ?_
  refine Steps.move (t := boot 0 3 unit (flag false)) rfl ?_
  refine Steps.move (t := boot 6 0 unit unset) rfl ?_
  refine Steps.move (t := boot 6 1 unit unset) rfl ?_
  refine Steps.move (t := boot 7 0 unit unset) rfl ?_
  refine Steps.move (t := boot 7 1 unit dead) rfl ?_
  refine Steps.move (t := e.fixed s 2 []) rfl ?_
  refine Steps.move (t := e.fixed s 3 [unit]) rfl ?_
  refine Steps.move (t := e.fixed s 4 [unit, unset]) rfl ?_
  refine Steps.move (t := e.fixed s 5 [unit, unset, unset]) rfl ?_
  exact Steps.one rfl

theorem width (e : Entry) {s : StateTb} (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps prog (first s e.a e.b e.t e.r) (e.result u) ∧ Stable s u := by
  let q := e.call s
  let ls := e.slots [unit, unset, unset, unset]
  let ts := e.tags 3 []
  let f := Caller.root.frame 0 7 6 ls ts
  let k := nextLink q f [] 14 8
  have frame : Stable s q := overlay _ _
  have valid : Valid q.mem [] [] [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let ⟨u, tags, push, keep, top, params⟩ := direct (p := prog) (body := ByteMir.body_2)
    (s := q) (caller := f) (rest := []) (id := 2) (dst := 14) (target := 8)
    valid below .nil rfl rfl rfl rfl
  cases params
  let endSlots := [live (.optionVal none)]
  let ret := k.atPc u 2 0 1 endSlots [.none]
  have step : Steps prog (k.atPc u 2 0 0 [unset] [.none]) ret := Steps.one rfl
  have next : Stable u ret := overlay _ _
  have pop : ∃ z, Steps prog ret (e.result z) ∧ Stable q z :=
    Borrowed.pop (slots := endSlots) (tys := ByteMir.body_0.locals)
      (ls := ls) (ts := ts) (ty := .option uint) (x := .optionVal none)
      (tag := .none) (dst := 14) (keep.trans next.toPreserve) (next.top top)
      (fun _ => rfl) rfl (fun _ => rfl) rfl rfl rfl rfl
  let ⟨z, last, after⟩ := pop
  exact ⟨z, (e.prepare s).thenDo (push.thenDo (step.thenDo last)), frame.trans after⟩

end Entry

end Separator
