-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CompactSlots
import CompactState
import CompactPut
import CompactStart

namespace CompactTests
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open Compact
open SharedHeap (Found Short)
open WriterEntry (byte slice)
open CompactSlots hiding compare

variable {a : Input} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

-- A zero-length interval and a run already in place are both unchanged.
theorem empty (eq : a.stop = a.src) : Compact.moved a = a.page ∧
    endDst a = a.dst := by
  dsimp only [Compact.moved, endDst]
  rw [eq, Nat.sub_self, List.take_zero, List.append_nil, Nat.add_zero,
    List.take_append_drop]
  exact ⟨rfl, rfl⟩

theorem stationary (eq : a.dst = a.src) : Compact.moved a = a.page := by
  dsimp only [Compact.moved]
  rw [eq, ← List.drop_drop, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

theorem test (c : Site) (h : Running a a.page a.src a.dst s x)
    (ok : Bounded a)
    (yes : ∀ y, Running a a.page a.src a.dst s y →
      run c post s y (baseBlock c + 1) 5 (CompactSlots.compare c a) (tagged c))
    (no : ∀ y, Running a (Compact.moved a) a.src (endDst a) s y →
      run c post s y (baseBlock c + 9) 0 (finish c a) (tagged c)) :
    Runs (api c) tbProgramMeta post (first c a s x) := by
  let ⟨_, stop, src, _, _, _⟩ := CompactSlots.fits ok
  refine beginRun c ?_
  cases c <;>
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load h ok .source rfl rfl rfl)
      (word_ok src) rfl rfl ?_ <;>
    intro y valid more _ <;> refine steps 1 rfl ?_
  all_goals
    first
    | refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok stop) rfl rfl ?_
    | refine TbTrace.assign rfl rfl rfl rfl rfl (by rw [← project stop]; rfl)
        (word_ok stop) rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (lt src stop)) rfl rfl rfl ?_
    by_cases less : a.src < a.stop
    · rw [decide_eq_true less]
      refine steps 3 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 3 rfl (yes y (h.extend valid more))
    · rw [decide_eq_false less]
      let ⟨one, two⟩ := empty (Nat.le_antisymm (Nat.le_of_not_gt less) ok.order)
      rw [one, two] at no
      refine steps 3 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 2 rfl (no y (h.extend valid more))

theorem compare (c : Site) (h : Running a a.page a.src a.dst s x)
    (ok : Bounded a)
    (yes : ∀ y, Running a a.page a.src a.dst s y →
      run c post s y (baseBlock c + 2) 4 (transfer c a) (tagged c))
    (no : ∀ y, Running a (Compact.moved a) a.src a.dst s y →
      run c post s y (baseBlock c + 5) 4 (increment c a) (tagged c)) :
    run c post s x (baseBlock c + 1) 5 (CompactSlots.compare c a)
      (tagged c) := by
  let ⟨_, _, src, dst, _, _⟩ := CompactSlots.fits ok
  cases c <;>
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load h ok .source rfl rfl rfl)
      (word_ok src) rfl rfl ?_ <;>
    intro y valid more _ <;>
    refine steps 1 rfl ?_ <;>
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load (h.extend valid more) ok .dest rfl rfl rfl)
      (word_ok dst) rfl rfl ?_ <;>
    intro z good grows _ <;>
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (different src dst)) rfl rfl rfl ?_
  all_goals
    have hz := h.extend good (more.trans grows)
    by_cases same : a.src = a.dst
    · rw [decide_eq_true same]
      rw [stationary same.symm] at no
      refine steps 3 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 3 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 3 rfl (no z hz)
    · rw [decide_eq_false same]
      refine steps 3 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 2 rfl (yes z hz)

end CompactTests

namespace CompactReturn
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Compact TbTrace
open WriterHeap (Heap Protects cut rules)
open SharedFrame (Stack)

variable {a : Input} {s : StateTb} {x : Heap}

-- Each allocation has just one protector. Cutting its path at that writer
-- discards readers without invalidating any protector in the frame.
private theorem trim {m : MemoryState} (i t : Nat)
    (valid : WriterHeap.Valid m x) (frames : x.tree.frames = [⟨1, locks⟩])
    (mem : (i, t) ∈ locks) (grant : (x.path i).writer t ∨ (x.path i).tip = t) :
    WriterHeap.Valid m (x.trim i t) := by
  have lock : Protects x.tree.frames i t := by
    rw [frames]
    exact ⟨_, .head _, mem⟩
  let ⟨⟨_, found⟩, _⟩ := valid.locks i t lock
  let ⟨_, shape⟩ := valid.shape found
  have writer : (x.path i).writer t :=
    grant.elim (fun w => w) (fun eq => eq ▸ shape.tip)
  refine cut rules valid found ⟨writer, ?_⟩
  intro u protectedTag
  let ⟨f, hf, pair⟩ := protectedTag
  rw [frames] at hf
  rw [List.mem_singleton.mp hf] at pair
  have numbered : ∀ p ∈ locks, p.2 = p.1 + 3 := by
    simp only [locks, List.forall_mem_cons] <;> decide
  have eq : u = t := (numbered _ pair).trans (numbered _ mem).symm
  subst u
  exact ⟨writer, Nat.le_refl _⟩

private theorem release {page : Spec.Bytes} {src dst : Nat}
    (h : Running a page src dst s x) :
    ∃ tree, miriExitCallFrame s.mem x.tree 1 = .ok tree := by
  have pageOk := trim 1 4 h.valid h.frames (.head _) (.inl h.pageRoot)
  have srcOk := trim 2 5 pageOk h.frames (.tail _ (.head _)) (.inr h.source)
  have dstOk := trim 3 6 srcOk h.frames
    (.tail _ (.tail _ (.head _))) (.inr h.dest)
  let y := ((x.trim 1 4).trim 2 5).trim 3 6
  have clear : ∀ p ∈ locks, ∀ u, ¬ (y.path p.1).reader u := by
    simp only [locks, List.forall_mem_cons]
    exact ⟨fun _ => id, fun _ => id, fun _ => id, List.forall_mem_nil _⟩
  let ⟨tree, exit, _⟩ := WriterExit.exit rules dstOk h.frames
    (fun _ empty => nomatch empty) (fun i t mem _ => clear (i, t) mem)
  exact ⟨tree, exit⟩

/-- Return the compacted page and both cursors after the unit assignment. -/
theorem finish (c : Site) {bb stmt : Nat} {b : BasicBlock}
    {ls : Slots} {ts : TbTrace.Tags}
    (h : Running a (Compact.moved a) (next c a) (a.dst + (a.stop - a.src)) s x)
    (block : Trusted.MirSemantics.getElem? (body c).basicBlocks bb = some b)
    (atEnd : stmt = b.statements.length)
    (term : b.terminator = .return_) (ordinary : b.cleanup = false)
    (value : Trusted.MirSemantics.getElem? ls 0 = some (slot .unit))
    (tags : Trusted.MirSemantics.getElem? ts 0 = some .none)
    (clean : ∀ z, tbRetireSlots z ls = .ok z) :
    run c (result c a) s x bb stmt ls ts := by
  let ⟨tree, exit⟩ := release h
  let f := Stack.frame {id := 1} (fn c) bb stmt ls ts
  let st := {s with frames := [f]}
  let out := {x.apply st with tbState := tree}
  have close : tbExitFrameAndClean (x.apply st) 1 ls = .ok out := by
    dsimp only [tbExitFrameAndClean, Heap.apply, st]
    rw [exit]
    exact clean out
  have ret : extractReturnMemoryV2 s.callerMem s.mem ls = output c a := by
    rw [h.caller]
    dsimp only [extractReturnMemoryV2, extractCallerMemory,
      extractCallerAllocations, memory]
    rw [h.allocs]
    rfl
  refine .done (o := .returned ⟨.unit, output c a⟩)
    (SharedFinish.lastStep (st := x.apply st) (f := f) (b := body c)
      (out := out) (ty := .unit) (tv' := .none) rfl ?_ block atEnd term
      ordinary ?_ value tags close ?_ ?_ ret rfl rfl rfl rfl rfl rfl)
    rfl <;> cases c <;> rfl

end CompactReturn

namespace CompactMove
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open Compact
open SharedHeap (Found Short)
open WriterEntry (byte slice)
open CompactSlots

variable {a : Input} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

-- Keep the reborrow alive across both cursor reads. Its tag identifies
-- the exact writer used for the overlapping copy.
theorem move (c : Site) (h : Running a a.page a.src a.dst s x)
    (ok : Bounded a)
    (next : ∀ z y, Running a (Compact.moved a) a.src a.dst z y →
      run c post z y (baseBlock c + 5) 4 (increment c a) (tagged c)) :
    run c post s x (baseBlock c + 2) 4 (transfer c a) (tagged c) := by
  let ⟨_, stop, src, dst, _, _⟩ := CompactSlots.fits ok
  cases c <;>
    refine CompactCopy.Running.reborrow h ok rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_ <;>
    intro y hy owner <;>
    refine steps 2 rfl ?_ <;>
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load hy ok .source rfl rfl rfl)
      (word_ok src) rfl rfl ?_ <;>
    intro z valid more _ <;>
    refine steps 1 rfl ?_
  all_goals
    first
    | refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok stop) rfl rfl ?_
    | refine TbTrace.assign rfl rfl rfl rfl rfl (by rw [← project stop]; rfl)
        (word_ok stop) rfl rfl ?_
    have hz := hy.extend valid more
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange src stop (TbTrace.moved rfl rfl rfl rfl)
        (TbTrace.moved rfl rfl rfl rfl))
      SharedWord.range_ok rfl rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load hz ok .dest rfl rfl rfl)
      (word_ok dst) rfl rfl ?_
    intro w good grows _
    refine CompactCopy.Running.copy (hz.extend good grows) ok
      ((more.trans grows).exclusive owner) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (argument rfl rfl rfl rfl
        (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl)))
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro v st done
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact steps 1 rfl (next st v done)

end CompactMove

namespace CompactAdvance
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open Compact
open SharedHeap (Found Short)
open WriterEntry (byte slice)
open CompactSlots

variable {a : Input} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

theorem advance (c : Site) (h : Running a (Compact.moved a) a.src a.dst s x)
    (ok : Bounded a)
    (next : ∀ z y, Running a (Compact.moved a) a.src (endDst a) z y →
      run c post z y (baseBlock c + 9) 0 (finish c a) (tagged c)) :
    run c post s x (baseBlock c + 5) 4 (increment c a) (tagged c) := by
  let ⟨_, stop, src, _, len, sum⟩ := CompactSlots.fits ok
  cases c
  all_goals
    first
    | refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok stop) rfl rfl ?_
    | refine TbTrace.assign rfl rfl rfl rfl rfl (by rw [← project stop]; rfl)
        (word_ok stop) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.load h ok .source rfl rfl rfl)
      (word_ok src) rfl rfl ?_
    intro y valid more _
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (sub stop src ok.order)) (pair_ok len) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok len) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (CompactRead.add (h.extend valid more) ok rfl rfl rfl rfl rfl
        rfl len sum) (pair_ok sum) rfl rfl ?_
    intro z good grows _
    have hz := h.extend good (more.trans grows)
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  · refine CompactPut.store (s := s) (x := z) (c := .hole) (post := post)
      (pc := 12) (stmt := 0) .dest hz sum rfl rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
    intro u v live
    exact steps 3 rfl (next u v live)
  · refine CompactPut.store (s := s) (x := z) (c := .tail) (post := post)
      (pc := 7) (stmt := 0) .dest hz sum rfl rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
    intro u v live
    exact steps 3 rfl (next u v live)

end CompactAdvance

namespace CompactProof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open Compact
open SharedHeap (Found Short)
open WriterEntry (byte slice)
open CompactSlots

private theorem complete (c : Site) {a : Input} {s : StateTb} {x : Heap}
    (ok : Bounded a)
    (h : Running a (Compact.moved a) a.src (endDst a) s x) :
    run c (result c a) s x (baseBlock c + 9) 0 (finish c a) (tagged c) := by
  cases c with
  | tail =>
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact CompactReturn.finish .tail (s := s) (x := x) (bb := 9) (stmt := 1)
      h rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  | hole =>
    let ⟨resume, _⟩ := CompactSlots.fits ok
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (by rw [← project resume]; rfl)
      (word_ok resume) rfl rfl ?_
    refine CompactPut.store (c := .hole) (s := s) (x := x) (pc := 14)
      (post := result .hole a) (stmt := 4) .source h resume rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) ?_
    intro st y hy
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact CompactReturn.finish .hole (s := st) (x := y) (bb := 14) (stmt := 7)
      hy rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theorem prove (c : Site) : Law c := by
  intro a ok
  refine CompactStart.enter c a ok ?_
  intro s x h
  refine CompactTests.test c h ok ?_ (fun _ => complete c ok)
  intro y live
  have bump := fun {s x} (h : Running a (Compact.moved a) a.src a.dst s x) =>
    CompactAdvance.advance c h ok (fun _ _ => complete c ok)
  exact CompactTests.compare c live ok
    (fun _ h => CompactMove.move c h ok (fun _ _ => bump))
    (fun _ => bump)

end CompactProof
