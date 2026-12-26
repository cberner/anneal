-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SearchCall
import CutEffect
import FlowFields

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

variable {c : Config} {p : Page} {key : Bytes} {i n : Nat} {s : Store}
  {d : Directory} {allow hit : Bool}

theorem follow (pages : PageLog.Law) (cut : Cut.Law) (t : Search)
    (support : Supported c) (free : Disjoint d) (base : Present c s d)
    (openPath : t.Open d s hit) :
    t.Calls c key allow hit ∧ Returned (t.report c allow hit) ∧
      (hit = false → t.report c allow hit = subtree t.p) := by
  induction t with
  | stop p bytes xs i q own =>
    let ⟨atP, saved, _, inBounds⟩ := openPath
    let a : Single := ⟨c, p, bytes, i, q⟩
    have fields := leafFields pages support free base atP saved
    refine ⟨⟨forward true fields.header.kind, fields, a.lookup _ _ _ _, ?_⟩, ?_, ?_⟩
    · intro h
      have legal : Legal xs.length [i] := by
        refine ⟨.cons (fun _ mem => nomatch mem) .nil, ?_⟩
        intro j mem
        cases List.eq_of_mem_singleton mem
        exact inBounds h
      exact (cut a.a d s xs support free base atP saved (List.cons_ne_nil _ _)
        legal).2.1 i rfl
    · cases hit
      · exact ⟨_, _, rfl⟩
      · exact cutResult a.a allow own (one i) a.a.choice
    · intro miss
      subst hit
      rfl
  | frame p bytes ps ks i t after ih =>
    let ⟨atP, saved, child, lower, parentResult⟩ := openPath
    let ⟨next, encoded, _⟩ := ih lower
    let a : Branch := ⟨c, p, bytes, ps, ks⟩
    have read := access (a := a) pages support free base atP saved
    let ⟨_, _, _, reader, _⟩ := read
    refine ⟨⟨forward false reader.fields.header.kind, read,
      (List.getElem?_eq_some_iff.mp child).1, handle a after encoded, next⟩, ?_, ?_⟩
    · cases hit
      · exact ⟨_, _, rfl⟩
      · exact parentResult rfl
    · intro miss
      subst hit
      rfl

theorem law (pages : PageLog.Law) (cut : Cut.Law) : Law := by
  refine ⟨remove, empty, insert, changeRoot, ?_⟩
  intro c d s key allow hit t sum n support free base valid size
  let ⟨path, ⟨tag, args, eq⟩, miss⟩ := follow (key := key) (allow := allow)
    pages cut t support free base valid
  exact ⟨path, eq.symm ▸ root sum size tag args, miss⟩

end TreeFlow.Driver
