-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFlow
import WriterArray
import EditLoad
import EditReturn
import EditWidth

namespace EditMove
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Spec TbTrace PageInput WriterHeap
open EditMir EditContext EditState EditFlow EditCell

variable {k : Option Spill} {ls : List Allocation} {d : Data} {s : StateTb}
  {x : Heap} {post : TerminalOut → Prop} {n t u : Nat}

private abbrev buffer (id n : Nat) :=
  WriterSpill.allocation id ⟨4, 0⟩ (storage (little 4 n))

private abbrev ptr (id : Nat) := slot (.ptr (WriterSpill.pointer id))

private noncomputable abbrev borrowed (c : Site) (a : Args) (d : Data)
    (n id : Nat) :=
  ready c a d n [blank, ptr id, ptr id, .indirect ⟨id, 0⟩]

private abbrev refs (c : Site) (t u q : Nat) :=
  (both c t u).set (dst c + 12) (tag q)

private theorem borrow (c : Site) (a : Args)
    (h : Running d .none d.page s x ls) (kept : Kept k ls s x)
    (owner : Owner x u)
    (next : ∀ st z v,
      Running d .none d.page st z (ls ++ [buffer s.mem.nextAllocId n]) →
      Kept k ls st z → Owner z u →
      Held z st (buffer s.mem.nextAllocId n) x.next →
      s.mem.nextAllocId < st.mem.nextAllocId →
      (z.path s.mem.nextAllocId).reader v →
      run c post st z (pc c + 15) 3 (borrowed c a d n s.mem.nextAllocId)
        ((refs c t u (x.next + 1)).set (dst c + 11) (tag v))) :
    run c post s x (pc c + 15) 1 (encoded c a d n) (both c t u) := by
  have len : (little 4 n).length = 4 := rfl
  let st := WriterSpill.state s x.next ⟨4, 0⟩ (storage (little 4 n))
  cases c
  all_goals
    refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y made
    refine WriterSteps.read (x := y) (m := st.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterArray.refDeref made.valid made.reader made.held.lookup len
        (by decide) (by decide) rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro z ok grew reader
    exact next st z y.next (made.running.extend ok grew)
      ((kept.hold made).extend grew) ((made.owner owner).extend grew)
      (made.held.extend grew) (Nat.lt_succ_self _) reader

private abbrev body : Site → Body
  | .key => body_12
  | .value => body_9

variable {id root q v : Nat}

private noncomputable abbrev wide (c : Site) (a : Args) (d : Data)
    (n id : Nat) :=
  ready c a d n [slot (.slicePtr (WriterSpill.pointer id) (UInt64.ofNat 4)),
    .dead, ptr id, .indirect ⟨id, 0⟩]

private theorem cast (c : Site) (a : Args)
    (h : Running d .none d.page s x (ls ++ [buffer id n]))
    (held : Held x s (buffer id n) root) (reader : (x.path id).reader v)
    (next : ∀ y, WriterHeap.Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run c post s y (pc c + 15) 5 (wide c a d n id)
        ((refs c t u q).set (dst c + 10) (tag x.next))) :
    run c post s x (pc c + 15) 3 (borrowed c a d n id)
      ((refs c t u q).set (dst c + 11) (tag v)) := by
  let xs := borrowed c a d n id
  let ts := (refs c t u q).set (dst c + 11) (tag v)
  let st := atFrame s {id := 1} x (fn c) (pc c + 15) 3 xs ts
  let tys := (body c).locals
  let i := dst c + 11
  let j := dst c + 10
  have len : (little 4 n).length = 4 := rfl
  cases c
  all_goals
    let ⟨y, step, ok, grew, fresh⟩ := WriterArray.unsize
      (i := i) (dst := j) (tys := tys) (ls := xs) (ts := ts)
      h.valid reader held.lookup len (by decide) (by decide) rfl rfl rfl st rfl
    refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact steps 1 rfl (next y ok grew fresh)

private noncomputable abbrev movedSlots (c : Site) (a : Args) (d : Data)
    (n id : Nat) :=
  (ready c a d n [blank, .dead, ptr id, .indirect ⟨id, 0⟩]).set
    (dst c + 1) blank

private abbrev movedTags (c : Site) (t q : Nat) :=
  (rangeTags c t).set (dst c + 12) (tag q)

private theorem arguments (c : Site) (a : Args) (d : Data) (n id t u q v : Nat)
    (st : StateTb) :
    evalArgOperandsTb (body c).locals (wide c a d n id)
      ((refs c t u q).set (dst c + 10) (tag v)) st
      [.move ⟨dst c + 1, []⟩, .move ⟨dst c + 10, []⟩] =
      .ok (copyArgs id (off c a) (little 4 n), [tag u, tag v],
        movedSlots c a d n id, movedTags c t q, st) := by
  cases c
  all_goals
    exact TbTrace.argument rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl)

private theorem retire (c : Site) (a : Args) {out : Bytes}
    (h : Running d .none out s x (ls ++ [buffer id n]))
    (kept : Kept k ls s x) (held : Held x s (buffer id n) root)
    (outside : 2 < id) (newer : ∀ b, b ∈ ls → b.allocId < id)
    (fresh : id < s.mem.nextAllocId)
    (next : ∀ st y rest, Running d .none out st y rest →
      Kept k rest st y → (y.path 1).tip = 2 → after c a d n post st y) :
    run c post s x (pc c + 16) 0 (movedSlots c a d n id) (movedTags c t q) := by
  cases c
  all_goals
    refine steps 2 rfl ?_
    refine h.dead held rfl rfl outside rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
    intro y live preserves
    let ⟨ok, tip⟩ := live.resetPage
    have carry := (kept.recycle newer fresh held preserves).reset
    exact steps 3 rfl
      (next (dispose s (buffer id n)) (y.trim 1 2) _ ok carry tip)

theorem write (c : Site) (a : Args)
    (h : Running d .none d.page s x ls) (kept : Kept k ls s x)
    (bound : off c a + 4 ≤ d.page.length) (owner : Owner x u)
    (next : ∀ st y rest,
      Running d .none (LeafBuild.write d.page (off c a) (little 4 n))
        st y rest →
      Kept k rest st y → (y.path 1).tip = 2 → after c a d n post st y) :
    run c post s x (pc c + 15) 1 (encoded c a d n) (both c t u) := by
  refine borrow c a h kept owner ?_
  intro st z v live prior dest held fresh reader
  refine cast c a live held reader ?_
  intro w valid grew source
  have ne : s.mem.nextAllocId ≠ 1 :=
    Nat.ne_of_gt (Nat.lt_trans (show 1 < 2 by decide) h.next)
  have saved := held.extend grew
  have ready := live.extend valid grew
  have carry := prior.extend grew
  let site := c
  cases c
  all_goals
    refine ready.copy (data := little 4 n) (dest.extend grew) (.inr source)
      saved.lookup ne bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (arguments site a d n s.mem.nextAllocId t u (x.next + 1) z.next _)
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y out running preserves
    exact retire (s := update st out) (t := t) (q := x.next + 1) site a
      running (carry.write preserves out) (saved.update ne preserves out)
      h.next kept.prior fresh next

end EditMove

namespace EditEntry
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open EditMir EditContext EditState EditCell SharedArith TbTrace
open WriterHeap (Heap)
open LeafInput (builder)
open Spec (Bytes word)

private abbrev fieldFor : Site → EditWidth.Field
  | .key => .key
  | .value => .value

abbrev widthFor (c : Site) (d : Data) := (fieldFor c).width d

abbrev bodyFor : Site → Body
  | .key => body_12
  | .value => body_9

-- The width test retires locals 4 through 6 on both branches. The value
-- update has extra slots for the accessor and the size of the key table.
noncomputable abbrev before (c : Site) (i : Nat) (dlt : Int) : Slots :=
  [slot .unit, slot (.ptr builder), slot (word i), slot (EditInput.delta dlt),
    .dead, .dead, .dead, blank] ++
  (match c with
    | .key => dead 4 ++ [blank, blank]
    | .value => dead 10 ++ [blank, blank] ++ dead 6 ++ [blank, blank]) ++
  dead 11 ++ [blank] ++ dead 7 ++ [blank] ++ dead 9 ++ [blank] ++ dead 5 ++
  (match c with
    | .key => [blank, blank]
    | .value => [blank, blank, blank])

abbrev initialTags : Site → TbTrace.Tags
  | .key => EditCell.tags .key .none .none
  | .value => [.none, tag 3] ++ List.replicate 64 .none

variable {d : Data} {s : StateTb} {x : Heap} {result : Bytes}
  {post : TerminalOut → Prop} {i : Nat} {dlt : Int}

-- Both updates return the original page when the corresponding width
-- is fixed. Otherwise the caller continues with the extended borrow tree.
theorem check (c : Site) (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2) (i : Nat) (dlt : Int)
    (fixed : (widthFor c d).isSome = true → result = d.page)
    (variableWidth : widthFor c d = none → ∀ y, Running d .none d.page s y →
      (y.path 1).tip = 2 →
      run c (EditReturn.post (EditInput.caller result d.bs .none))
        s y 3 4 (before c i dlt) (initialTags c)) :
    Runs (api (fn c)) tbProgramMeta
      (EditReturn.post (EditInput.caller result d.bs .none))
      (EditContext.first s {id := 1} x (fn c) (bodyFor c)
        (EditInput.shift d.page d.bs i dlt).args [tag 3, .none, .none]) := by
  -- The early exit joins the final return block (23 for keys, 32 for
  -- values) with the same locals and tags as at entry.
  have finish (z : Heap) (hz : Running d .none d.page s z) :
      run c (EditReturn.post (EditInput.caller d.page d.bs .none))
        s z (pc c + 17) 0 (before c i dlt) (initialTags c) := by
    cases c <;> exact EditReturn.finish hz
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  let field := fieldFor c
  cases c
  all_goals
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 1 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (EditWidth.borrow (mode := .mut) h.ready (h.live tip) field
        rfl rfl rfl) rfl rfl rfl ?_
    intro y valid grows reader
    refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
      (EditWidth.isSome h.ready valid field reader _) rfl rfl ?_
    intro z ok called
    have kept := grows.trans called
    have hz := h.extend ok kept
    cases width : field.width d with
    | none =>
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 1 rfl (variableWidth width z hz ((kept.tip 1).trans tip))
    | some _ =>
      have same := fixed (congrArg Option.isSome width)
      subst result
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      exact steps 1 rfl (finish z hz)

-- Bounding the entire four-byte cell also bounds the intermediate product
-- and sum checked by the two MIR overflow assertions.
theorem address (h : Running d .none d.page s x)
    (bound : 4 + 4 * i + 4 ≤ d.page.length)
    (next : run .key post s x 6 8 (EditLoad.before .key ⟨i, dlt, 0, 0, 0⟩ d)
      (EditCell.tags .key .none .none)) :
    run .key post s x 3 4 (before .key i dlt) (initialTags .key) := by
  have limit : 4 + 4 * i < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) bound) h.stored.small) (by decide)
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  have index : i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i (by decide : 0 < 4)) product
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok index) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) index product)) (pair_ok product)
    rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) product limit)) (pair_ok limit)
    rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact steps 1 rfl next

end EditEntry

namespace EditStore
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open TbTrace SharedArith EditContext EditState EditCell EditFlow

variable {k : Option Spill} {ls : List Allocation} {d : Data} {s : StateTb}
  {x : WriterHeap.Heap} {post : TerminalOut → Prop} {n : Nat}

theorem encode (c : Site) (a : Args)
    (h : Running d .none d.page s x ls) (kept : Kept k ls s x)
    (bound : off c a + 4 ≤ d.page.length) (tip : (x.path 1).tip = 2)
    (fit : n < 4294967296)
    (next : ∀ y t u, Running d .none d.page s y ls → Kept k ls s y →
      Owner y u → run c post s y (pc c + 15) 1 (encoded c a d n) (both c t u)) :
    run c post s x (pc c + 11) 7 (adjusted c a d n) (tags c (tag 2) .none) := by
  have pageRef := EditSlice.pageRef h.ready h.backing h.length
  have stop : off c a + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  let destTags := rangeTags c
  let destReady := fun y t u => run c post s y (pc c + 14) 3
    (ready c a d n (dead 4)) (both c t u)
  cases c
  all_goals
    refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.putLive rfl rfl) ?_
    intro y valid grows
    have hy := h.extend valid grows
    refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
      (Nat.le_of_eq (Nat.zero_add _))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.putLive rfl rfl) ?_
    intro z hz full unchanged
    have spill := (kept.extend grows).away unchanged

    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok pos)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok pos)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add pos (by decide) stop)) (pair_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange pos stop (moved rfl rfl rfl rfl)
        (moved rfl rfl rfl rfl)) rfl (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_

    refine hz.index (us := destTags) full bound rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
      rfl rfl rfl rfl (fun _ => LeafSlice.putLive rfl rfl) ?_
    intro w t hw dest more
    refine hw.reborrow dest bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro v hv own other
    refine steps 2 rfl ?_

    change destReady v t w.next
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (WriterArray.u32_ok fit)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (argument rfl rfl rfl rfl rfl) rfl rfl
      (WriterArray.intToLeBytes _ _ fit) rfl (WriterArray.array_ok _)
      (LeafSlice.putLive rfl rfl) ?_
    exact steps 1 rfl (next v t w.next hv ((spill.keep more).away other) own)

end EditStore

namespace EditModify
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open EditCell EditFlow

variable {k : Option Spill} {ls : List Allocation} {d : Data} {s : StateTb}
  {x : Heap} {post : TerminalOut → Prop} {n m : Nat}

abbrev written (c : Site) (a : Args) (d : Data) (m : Nat) :=
  LeafBuild.write d.page (off c a) (little 4 m)

-- The old end and the replacement end are exact natural numbers. The
-- signed arithmetic connects them before the second borrow of the page.
theorem modify (c : Site) (a : Args)
    (h : Running d .none d.page s x ls) (kept : Kept k ls s x)
    (tip : (x.path 1).tip = 2)
    (field : Fields.WordAt d.page (off c a) 4 n)
    (hd : -(2 ^ 63) ≤ a.delta ∧ a.delta < 2 ^ 63)
    (hy : m < 4294967296) (sum : Int.ofNat n + a.delta = Int.ofNat m)
    (next : ∀ st y rest, Running d .none (written c a d m) st y rest →
      Kept k rest st y → after c a d m post st y) :
    run c post s x (pc c) 8 (EditLoad.before c a d) (tags c .none .none) := by
  refine EditLoad.readWord c a ⟨h.ready, h.backing⟩ (h.live tip) field ?_
  intro y u valid growth
  refine EditAdjust.adjust c a field.fits hd hy sum ?_
  refine EditStore.encode c a (h.extend valid growth) (kept.extend growth)
    field.bound ((growth.tip _).trans tip) hy ?_
  intro z t v hz carried dest
  refine EditMove.write c a hz carried field.bound dest ?_
  exact fun st w rest hw slots _ => next st w rest hw slots

variable {out : Bytes}

abbrev postFor (d : Data) (out : Bytes) :=
  EditReturn.post (EditInput.caller out d.bs .none)

theorem key (a : Args) (h : Running d .none out s x ls)
    (kept : Kept none ls s x) :
    after .key a d m (postFor d out) s x := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  exact EditReturn.finish (s := s) (x := x) (fn := 12) (pc := 23) (stmt := 0)
    (h.collect kept.gone) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (fun _ => rfl)

-- The accessor was spilled before the four-byte array. Its retirement
-- therefore precedes only dead allocations in the allocation list.
private theorem gone {i : Spill} (kept : Kept (some i) ls s x) :
    ∀ b, b ∈ replaceAllocation (retired i.slot) ls → b.live = false := by
  let ⟨dead, old, shape⟩ := kept.shape
  rw [shape]
  change ∀ b, b ∈ replaceAllocation (retired i.slot) (i.slot :: dead) → _
  rw [replaceAllocation, show Nat.beq i.slot.allocId (retired i.slot).allocId =
    true from Nat.beq_refl _]
  intro b mem
  cases List.mem_cons.mp mem with
  | inl eq => rw [eq]; rfl
  | inr other => exact old b other

theorem value (a : Args) {i : Spill} (eq : a.id = i.id)
    (h : Running d .none out s x ls) (kept : Kept (some i) ls s x) :
    after .value a d m (postFor d out) s x := by
  let ⟨outside, held⟩ := kept.active i rfl
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine h.dead held rfl rfl outside rfl rfl rfl rfl rfl rfl rfl rfl ?_
    (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
  · rw [← show a.id = i.slot.allocId from eq]
    rfl
  intro y live _
  refine steps 1 rfl ?_
  exact EditReturn.finish (s := dispose s i.slot) (x := y) (fn := 9)
    (pc := 32) (stmt := 0) (live.collect (gone kept)) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (fun _ => rfl)

end EditModify
