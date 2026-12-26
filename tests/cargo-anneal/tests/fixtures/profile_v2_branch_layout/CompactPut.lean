-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CompactState

namespace CompactPut
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Compact WriterHeap
open SharedHeap (Found)
open SharedUse (usize)
open Spec (Bytes word)
open TbTrace (Slots Tags)

inductive Field where
  | source
  | dest

abbrev Field.pick (field : Field) (src dst : Nat) :=
  match field with
  | .source => src
  | .dest => dst

-- Each cursor's local and allocation share an index. The three protected
-- argument tags follow the three allocation roots.
abbrev Field.index (field : Field) := field.pick 2 3
abbrev Field.place (field : Field) : Place := ⟨field.index, [.deref]⟩
abbrev Field.target (field : Field) : PlaceDestTb :=
  ⟨.deref usize ⟨8, 3⟩ (cursor field.index), some (field.index + 3)⟩

variable {a : Input} {page : Bytes} {src dst n : Nat} {s : StateTb} {x : Heap}

-- Each cursor has its own allocation. Its only protector holds the tip,
-- so writing through that tag can discard any unprotected readers.
private theorem exclusive (field : Field) (h : Running a page src dst s x)
    (found : Found s.mem field.index 8) :
    Exclusive x field.index (field.index + 3) := by
  let ⟨_, shape⟩ := h.valid.shape found
  have tip : (x.path field.index).tip = field.index + 3 := by
    cases field
    · exact h.source
    · exact h.dest
  have writer : (x.path field.index).writer (field.index + 3) :=
    tip ▸ shape.tip
  refine ⟨writer, ?_⟩
  intro t lock
  rw [h.frames] at lock
  let ⟨f, mem, pair⟩ := lock
  rw [List.mem_singleton.mp mem] at pair
  have tags : ∀ p ∈ locks, p.2 = p.1 + 3 := by
    simp only [locks, List.forall_mem_cons] <;> decide
  rw [show t = field.index + 3 from tags _ pair]
  exact ⟨writer, Nat.le_refl _⟩

private theorem write (field : Field) (h : Running a page src dst s x)
    (fit : n < 2 ^ 64) (frames : List FrameTb) (ys : Slots) (us : Tags) :
    ∃ z y, writePlaceDestTb ys us (x.apply {s with frames}) field.target
        usize (word n) .none = .ok (ys, us, y.apply {z with frames}) ∧
      Running a page (field.pick n src) (field.pick dst n) z y := by
  let z := {s with mem := {s.mem with
    allocations := replaceAllocation (cell field.index n) s.mem.allocations}}
  have hit : findAllocation field.index s.mem.allocations =
      some (cell field.index (field.pick src dst)) := by
    cases field
    · exact h.left
    · exact h.right
  have found : Found s.mem field.index 8 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, rfl⟩
  let ⟨y, access, ok, keep⟩ := WriterHeap.write (s := {s with frames})
    (off := 0) (len := 8) rules h.valid found (exclusive field h found)
    (by decide)
  have layout : layoutOfTyV2 usize = some ⟨8, 3⟩ := rfl
  have value : writePlaceDestV2 ys s.mem field.target.dest usize (word n) =
      .ok (ys, z.mem) := by
    simp only [writePlaceDestV2, cursor, SharedArith.word_ok fit,
      ite_bool_false (b := !true) rfl, hit, storeIndirectV2, layout,
      (LeafRecord.wordField fit).encoded, writeBytes]
    rfl
  refine ⟨z, y, ?_, h.caller, ?_, h.clean, ?_, keep.stack.trans h.frames,
    keep.writer 1 4 ?_, (keep.tip 2).trans ?_, (keep.tip 3).trans ?_⟩
  · unfold writePlaceDestTb
    rw [show (x.apply {s with frames}).mem = s.mem from rfl, value]
    simp only [cursor, tbCommitMemWrite, layout,
      show (0 : UInt64).toNat = 0 from rfl, access]
    have clear : tbClearMemTagsRange field.index 0 8 s.memTags = s.memTags := by
      rw [h.clean]
      rfl
    rw [show (y.apply {s with frames}).memTags = s.memTags from rfl, clear]
    rfl
  · dsimp only [z]
    rw [h.allocs]
    cases field <;> rfl
  · exact WriterBytes.validReplace (bs := (cell field.index n).bytes) ok hit rfl
  · cases field <;> exact h.pageRoot
  · cases field
    · rfl
    · exact h.source
  · cases field
    · exact h.dest
    · rfl

/-- Resolve the pointer before moving a checked sum into the destination or
the end of a hole into the source. The continuation keeps the page and the
other cursor. Only the new value's bound is needed for a full-word store. -/
theorem store (field : Field) {c : Site} {post : TerminalOut → Prop}
    {pc stmt : Nat} {bb : BasicBlock} {operand : Place}
    {ls ys : Slots} {ts us : Tags}
    (h : Running a page src dst s x)
    (fit : n < 2 ^ 64)
    (block : Trusted.MirSemantics.getElem? (body c).basicBlocks pc = some bb)
    (atStmt : Trusted.MirSemantics.getElem? bb.statements stmt =
      some (.assign field.place (.use (.move operand))))
    (ty : placeStaticTyV2 (body c).locals field.place = some usize)
    (resolve : ∀ st, resolvePlaceDestTb (body c).locals ls ts st field.place
      usize = .ok (field.target, st))
    (move : ∀ st, evalRvalueTb {} none (body c).locals ls ts st usize
      (.use (.move operand)) [] = .ok (word n, .none, ys, us, st))
    (next : ∀ z y, Running a page (field.pick n src) (field.pick dst n) z y →
      run c post z y pc (stmt + 1) ys us) :
    run c post s x pc stmt ls ts := by
  let f := SharedFrame.Stack.frame {id := 1} (fn c) pc stmt ls ts
  let st := x.apply {s with frames := [f]}
  let ⟨z, y, written, running⟩ := write field h fit [f] ys us
  have active : activeFrameBody (api c) f.frame = some (body c) := by
    cases c <;> rfl
  have facts : lookupBodyTbMeta (fn c) (body c).tbMeta
      EraseMir.tbProgramMeta.bodyMeta = {} := by cases c <;> rfl
  have tables : (body c).vtables = [] := by cases c <;> rfl
  refine .step ?_ (next z y running)
  change evalStepTbWith (api c) EraseMir.tbProgramMeta 0 st = _
  -- Simplifying the entire step under binders introduces Quot.sound.
  -- Reduce the matches in execution order before simplifying the move.
  rw [evalStepTbWith, evalStepTbWithState, show st.frames = [f] from rfl]
  dsimp only
  rw [active]
  dsimp only [f, SharedFrame.Stack.frame, FrameTb.mk]
  rw [block]
  dsimp only
  rw [atStmt, facts]
  dsimp only
  rw [evalStatementTb, ty]
  dsimp only
  rw [resolve]
  simp only [List.isEmpty, ite_bool_false (b := false) rfl, tables, move]
  rw [written]
  rfl

end CompactPut
