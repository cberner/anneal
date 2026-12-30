-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawSection
import RawSlice
import SharedSubslice
import WriterLive
import WriterSlice

namespace RawKeyEnd
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open RawMir RawContext RawCall WriterHeap SharedArith
open BranchBuild (dataStart endAt)
open SharedFrame (Stack)
open LeafInput (builder)

variable {d : Data} {s : StateTb} {x : Heap} {w : Option Nat}
  {n i j stop t root : Nat} {stack : Stack} {post : TerminalOut → Prop}

private abbrev empty := LocalSlot.immediate none

private abbrev discriminant (present : Bool) :=
  Val.scalar ⟨.isize, true, BitVec.ofNat 128 present.toNat⟩

-- Locals 7 through 15 belong to the fixed-width path. Both paths start
-- with the same receiver and index and move the discriminant at the switch.
private abbrev locals (j : Nat) (unit test pos : LocalSlot) (temps : Slots) :=
  [empty, slot (.ptr builder), slot (word j), unit, test, .dead, empty] ++
  List.replicate 6 .dead ++ [empty, empty, empty, pos] ++
  List.replicate 5 .dead ++ [empty, .dead, .dead, empty, empty, empty,
    .dead, .dead, .dead, empty, empty] ++ temps ++ [empty, empty]

private abbrev tested (j : Nat) (present : Bool) :=
  locals j (slot .unit) (slot (discriminant present)) .dead
    (List.replicate 11 .dead)

private abbrev positioned (j off : Nat) :=
  locals j .dead empty (slot (word off))
    (List.replicate 6 empty ++ List.replicate 5 .dead)

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 44 .none

private theorem checked (b : Bool) :
    checkValV2 (discriminant b) (.int .isize true) = true := by
  cases b <;> rfl

private theorem testWidth (h : Ready d s) (kind : d.kind = .branch w n i)
    (live : Live s x t)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y 7 0 3 (tested j w.isSome) (tags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 7 body_7 [.ptr builder, word j] [tag t, .none]) := by
  refine steps 1 rfl ?_
  refine RawWidth.mention h kind rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawWidth.discriminant h live kind rfl rfl rfl)
    (checked _) rfl rfl ?_
  intro y valid grows _
  exact next y valid grows

-- A zero-width key gives no bound on j + 1. Use the count for that
-- increment and the endpoint for the product and final addition.
private theorem fixedWidth {k : Nat} (h : Backing d s)
    (kind : d.kind = .branch (some k) n i) (live : Live s x t)
    (idx : j < n) (limit : dataStart (some k) n + k * (j + 1) < 2 ^ 64)
    (next : Resume (api root) tbProgramMeta post s stack x 7 body_7
      (word (dataStart (some k) n + k * (j + 1))) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 0 3 (tested j true) (tags t)) := by
  have fields := h.stored.fields
  rw [kind] at fields
  let ⟨fit, narrow, _⟩ := fields
  have width := fit k rfl
  have count : n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have small := Nat.lt_trans idx count
  have succ : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt idx count
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit

  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawWidth.payload h.toReady live kind rfl rfl rfl rfl)
    (word_ok width) rfl rfl ?_
  intro y vy xy _
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.reborrow h.toReady (live.extend vy xy) kind rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz fresh
  have sectionCall := RawSection.call h.toReady kind
  refine RawCall.invoke (accessible h) (live.extend vz (xy.trans yz))
    (.inr fresh) (by rw [kind]; exact sectionCall)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [kind]; rfl) rfl rfl ?_
  intro a va za

  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok width) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add small (by decide) succ)) (pair_ok succ) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok succ) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul width succ product)) (pair_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start product limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next a va ((xy.trans yz).trans za) 22 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

-- The page tag comes from the receiver field. Indexing reborrows the
-- page, and the array conversion reads through a tag on just four bytes.
private theorem readOffset {off : Nat} (h : Backing d s)
    (kind : d.kind = .branch none n i) (live : Live s x t)
    (field : Fields.WordAt d.page off 4 stop)
    (next : Resume (api root) tbProgramMeta post s stack x 7 body_7
      (word stop) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 15 9 (positioned j off) (tags t)) := by
  have limit : off + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt field.bound h.stored.small) (by decide)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have small : stop < 2 ^ 64 := Nat.lt_trans field.fits (by decide)
  have page := RawSlice.pageRef h.toReady h.page rfl
  have backing : WriterSlice.PageBacking d.page s := ⟨h.page, h.stored.small⟩
  refine RawSlice.copy (mode := .shared) h.toReady live page rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by rw [kind]; rfl) rfl rfl rfl ?_
  intro a va xa
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawSlice.borrow (live.extend va xa) page rfl rfl rfl)
    rfl rfl rfl ?_
  intro y vy ay whole

  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add pos (by decide) limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange pos limit (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSlice.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.sliceIndex backing vy whole field.bound) rfl ?_
  intro z u vz yz part
  refine ⟨_, _, LeafSlice.putLive rfl rfl, ?_⟩
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterSlice.refDeref backing vz part field.bound rfl rfl rfl)
    rfl rfl rfl ?_
  intro b vb zb bytes
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.call (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.copyWord backing vb bytes field (by decide) _)
    (SharedArray.result_ok 4 stop) rfl ?_
  intro q vq bq

  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 4 stop) rfl (SharedArray.array_ok 4 stop) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i32 field.fits) rfl
    (SharedArray.int_ok .i32 field.fits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (cast_u32 field.fits rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  exact next q vq (((xa.trans ay).trans yz).trans (zb.trans bq)) 22 0 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

-- Each child contributes its serialized page number and a checksum.
-- The bound on the table field bounds every intermediate byte offset.
private theorem variableWidth (h : Backing d s)
    (kind : d.kind = .branch none n i) (live : Live s x t) (idx : j < n)
    (field : Fields.WordAt d.page (endAt n j) 4 stop)
    (next : Resume (api root) tbProgramMeta post s stack x 7 body_7
      (word stop) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 0 3 (tested j false) (tags t)) := by
  have fields := h.stored.fields
  rw [kind] at fields
  have narrow : n < 65536 := fields.2.1
  have count : n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have small := Nat.lt_trans idx count
  have children : n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt narrow (by decide)
  have limit : 8 + 24 * (n + 1) + 4 * j < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) field.bound) h.stored.small)
      (by decide)
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have childBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have keyBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit

  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawPure.size (s := s) (c := stack) live.valid
    rfl rfl rfl rfl rfl rfl rfl ?_
  intro a va xa
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount h.toReady (live.extend va xa) kind rfl rfl rfl)
    (word_ok count) rfl rfl ?_
  intro b vb ab _
  have kept := xa.trans ab
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add count (by decide) children))
    (pair_ok children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) children childBytes))
    (pair_ok childBytes) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok childBytes) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) childBytes base)) (pair_ok base) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_

  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small keyBytes)) (pair_ok keyBytes)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok keyBytes) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add base keyBytes limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact readOffset (s := s) (stack := stack) (j := j) h kind
    (live.extend vb kept) field
    (fun y vy more => next y vy (kept.trans more))

/-- The shared builder call returns the absolute end of key j. Only
variable-width keys require an initialized offset in the current page. -/
theorem call (h : Backing d s) (eq : d.kind = .branch w n i) (idx : j < n)
    (fixed : ∀ width, w = some width →
      stop = dataStart w n + width * (j + 1) ∧ stop < 2 ^ 64)
    (table : w = none → Fields.WordAt d.page (endAt n j) 4 stop) :
    RawCall.Call ty_2 s 7 body_7 (some j) (word stop) .none := by
  have fields := h.stored.fields
  rw [eq] at fields
  have small : j < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans idx fields.2.1) (by decide)
  have bound : stop < 2 ^ 64 := by
    cases hw : w with
    | some k => exact (fixed k hw).2
    | none => exact Nat.lt_trans (table hw).fits (by decide)
  refine ⟨by constructor <;> rfl, ?_, SharedReturn.Plain.word bound, ?_⟩
  · intro k same
    cases same
    exact small
  intro root x t live stack post next
  refine testWidth h.toReady eq live ?_
  intro y valid grows
  have active := live.extend valid grows
  have resume : Resume (api root) tbProgramMeta post s stack y 7 body_7
      (word stop) .none :=
    fun z vz yz => next z vz (grows.trans yz)
  cases w with
  | some k =>
    have value := (fixed k rfl).1
    rw [value] at bound resume
    exact fixedWidth h eq active idx bound resume
  | none => exact variableWidth h eq active idx (table rfl) resume

end RawKeyEnd
