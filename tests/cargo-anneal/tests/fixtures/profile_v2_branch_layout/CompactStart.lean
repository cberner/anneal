-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CompactState
import SharedTypes

namespace CompactStart
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open Compact EraseMir PageInput WriterHeap WriterRoots
open SharedHeap (Found)
open SharedEntry (seed)
open SharedUse (usize)
open WriterEntry (slice)

-- Both bodies check recursive types across the entire program. Preserve the
-- binder tables across chunks of locals in the larger deletion bodies.
theorem types : programRecTysAdmittedV2 program = true := by
  have ok : (recAdmitWalkListV2 none (bodiesLocalTysV2 program.bodies)
      (.leaf, .leaf)).isSome = true := by
    simp only [program, bodies_chunk_0, bodies_chunk_1, List.append]
    simp only [bodiesLocalTysV2, body_0, body_13, List.append_eq,
      List.append_assoc]
    repeat refine ReadTypes.chunk rfl ?_
    rfl
  exact ReadTypes.checked rfl ⟨_, (Option.some_get ok).symm⟩

private theorem static (c : Site) :
    BodyStaticAdmittedTb program (body c) = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [types]
  cases c <;> rfl

private abbrev params (c : Site) : List MirTy :=
  [slice .mut, .ref .mut usize, .ref .mut usize,
    match c with | .hole => .range usize | .tail => usize]

private theorem cursorRef {m : MemoryState} {id n : Nat}
    (hit : findAllocation id m.allocations = some (cell id n))
    (fit : n < 2 ^ 64) :
    refsValidInMemTb m (.ref .mut usize) (.ptr (cursor id))
      (lookupLocalFacts id []) (lookupPointeeSize id []) [] [] = .ok () := by
  change (match findAllocation id m.allocations with
    | none => Except.error FaultKind.undefined
    | some a =>
      if !a.live || !isInBounds a 0 8 || !isAligned a 0 3 then .error .undefined
      else if !Mutability.beq a.mutability .mut then .error .undefined
      else tbDecodeOwnedValid m true [id] usize ((a.bytes.drop 0).take 8)) = _
  have bound : isInBounds (cell id n) 0 8 = true := rfl
  have aligned : isAligned (cell id n) 0 3 = true := rfl
  have bytes : (cell id n).bytes = LeafRecord.wordBytes n := rfl
  rw [hit]
  dsimp only
  rw [bound, aligned, bytes, List.drop_zero, List.take_of_length_le
    (show (LeafRecord.wordBytes n).length ≤ 8 from Nat.le_refl 8),
    tbDecodeOwnedValid, (LeafRecord.wordField fit).decoded]
  rfl

private theorem refs (c : Site) (a : Input) (ok : Bounded a)
    (stop : a.stop < 2 ^ 64) :
    entryRefsValidTb {} (entryMemoryWithCaller (memory a.page a.src a.dst))
      1 (params c) (query c a).args [] = true := by
  let m := entryMemoryWithCaller (memory a.page a.src a.dst)
  have page : refsValidInMemTb m (slice .mut) (view a.page)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () :=
    WriterBytes.sliceRef (m := m) (id := 1) (align := 0) (mode := .mut)
      (req := .mut) (xs := a.page) (off := 0) (len := a.page.length)
      rfl (fun _ => rfl)
      (Nat.le_of_eq (Nat.zero_add a.page.length)) ok.small
  have fit := Nat.lt_of_le_of_lt ok.order stop
  have src := cursorRef (m := m) (id := 2) rfl fit
  have dst := cursorRef (m := m) (id := 3) rfl (Nat.lt_of_le_of_lt ok.dest fit)
  dsimp only [query, params, entryRefsValidTb, tbRefsValidList]
  rw [page, src, dst]
  cases c <;> rfl

private theorem spans (m : MemoryState) (c : Site) (a : Input) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1 (params c)
      (query c a).args []) = true := by
  have disjoint (n : Nat) : spansPairwiseDisjoint
      [(true, 1, 0, n), (true, 2, 0, 8), (true, 3, 0, 8)] = true := by
    simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
      show (!Nat.beq 1 2) = true from rfl, show (!Nat.beq 1 3) = true from rfl,
      Bool.or_true]
    rfl
  cases c <;> exact disjoint ((UInt64.ofNat a.page.length).toNat * 1)

private theorem validArgs (c : Site) (a : Input) (ok : Bounded a) :
    ValidEntryArgsTb (body c) (query c a) := by
  have mem : validCallerMemory (memory a.page a.src a.dst) = true := by
    change (true && Nat.blt (storage a.page).length isizeMaxBytes &&
      true && true) = true
    rw [show (storage a.page).length = a.page.length from List.length_map _,
      blt_true_of_lt (show a.page.length < isizeMaxBytes from ok.small)]
    rfl
  have stop : a.stop < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans ok.limit ok.bound)
      (Nat.lt_trans ok.small (by decide))
  have valid := refs c a ok stop
  cases c with
  | hole => exact ⟨mem, rfl, valid, fun _ => spans _ .hole a, rfl⟩
  | tail =>
    refine ⟨mem, ?_, valid, fun _ => spans _ .tail a, rfl⟩
    change checkArgsMatchV2 [Spec.word a.stop] [usize] = true
    exact Bool.and_eq_true_iff.mpr ⟨SharedArith.word_ok stop, rfl⟩

-- Each direct reference borrows its entire allocation from the corresponding
-- root. Register each protector in the same frame, preserving earlier ones.
private theorem protect {s : StateTb} {x : Heap} {locks : List (Nat × Nat)}
    {align : Nat} {bs : List AllocByte} (id size : Nat)
    (valid : Valid s.mem x) (stack : x.tree.frames = [⟨1, locks⟩])
    (root : x.path id = WriterRoots.singleton id)
    (hit : findAllocation id s.mem.allocations =
      some ⟨id, align, .mut, bs, true⟩) (len : bs.length = size) :
    ∃ y, tbReborrowOnePtr (x.apply s) (some 1) .fnEntry true .mutable false
        (cursor id) (tag id) {} size = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Fork x y id .mutable (some 1) ∧
      y.tree.frames = [⟨1, locks ++ [(id, x.next)]⟩] := by
  have found : Found s.mem id size :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, len⟩
  have kind : WriterTree.Kind (x.path id) id .mutable := by
    rw [root]
    exact .inr ⟨rfl, rfl, fun _ h => h⟩
  have check : miriCheckFrameOpt (some 1) x.tree.frames = .ok () := by
    rw [stack]
    exact checkFrame (fun _ h => nomatch h)
  let ⟨y, step, vy, forked⟩ := fork (ptr := cursor id) (len := size)
    (mode := .fnEntry) rules valid found kind
    (fun _ => WriterEntry.writable hit rfl) rfl (Nat.le_of_eq (Nat.zero_add _))
    true check rfl rfl
  exact ⟨y, step, vy, forked, forked.register stack (fun _ h => nomatch h)⟩

private theorem retag (c : Site) (a : Input) (ok : Bounded a) :
    let m := memory a.page a.src a.dst
    let s := seed m (params c) (query c a).args
    ∃ z, Running a a.page a.src a.dst s z ∧
      tbRetagParamsLoop {} ((beginHeap (initial m)).apply s) (some 1) 1
        (params c) (query c a).args [tag 1, tag 2, tag 3, .none] [] =
        .ok (z.apply s, tags) := by
  intro m s
  have mem : s.mem = entryMemoryWithCaller m :=
    (CountRoots.regs_preserves m).2.1
  have prior : Valid s.mem (initial m) := mem.symm ▸ WriterRoots.valid m
  let ⟨x, page, vx, pageFork, pageLocks⟩ :=
    protect (s := s) 1 a.page.length (beginFrame prior).2 (locks := [])
      rfl rfl (by rw [mem]; rfl) (List.length_map _)
  let ⟨y, src, vy, srcFork, srcLocks⟩ := protect (s := s) 2 8 vx pageLocks
    (by rw [pageFork.away (show 1 ≠ 2 by decide)]; rfl)
    (by rw [mem]; rfl) rfl
  let ⟨z, dst, vz, dstFork, allLocks⟩ := protect (s := s) 3 8 vy srcLocks
    (by
      rw [srcFork.away (show 2 ≠ 3 by decide),
        pageFork.away (show 1 ≠ 3 by decide)]
      rfl) (by rw [mem]; rfl) rfl
  have nx : x.next = 5 := pageFork.next
  have ny : y.next = 6 := by rw [srcFork.next, nx]
  rw [nx, ny] at allLocks
  rw [nx] at src
  rw [ny] at dst
  refine ⟨z, ⟨(CountRoots.regs_preserves m).2.2, ?_, ?_, vz, allLocks,
    ?_, ?_, ?_⟩, ?_⟩
  · rw [mem]
    rfl
  · cases c <;> rfl
  · rw [dstFork.away (show 3 ≠ 1 by decide),
      srcFork.away (show 2 ≠ 1 by decide), pageFork.here]
    exact .inr rfl
  · rw [dstFork.away (show 3 ≠ 2 by decide), srcFork.here]
    exact nx
  · rw [dstFork.here]
    exact ny
  · have pageStep : tbReborrowVal ((beginHeap (initial m)).apply s) (some 1)
        .fnEntry true (slice .mut) (view a.page) (tag 1) {} none [] [] =
        .ok (x.apply s, tag 4) := by
      change tbReborrowOnePtr _ _ _ _ .mutable false (cursor 1) (tag 1) {}
        ((UInt64.ofNat a.page.length).toNat * 1) = _
      rw [toNat_uint64_ofNat_lt (Nat.lt_trans ok.small (by decide)),
        Nat.mul_one]
      exact page
    have srcStep : tbReborrowVal (x.apply s) (some 1) .fnEntry true
        (.ref .mut usize) (.ptr (cursor 2)) (tag 2) {} none [] [] =
        .ok (y.apply s, tag 5) := src
    have dstStep : tbReborrowVal (y.apply s) (some 1) .fnEntry true
        (.ref .mut usize) (.ptr (cursor 3)) (tag 3) {} none [] [] =
        .ok (z.apply s, tag 6) := dst
    simp only [query, params, tbRetagParamsLoop, lookupLocalFacts,
      lookupPointeeSize, pageStep, srcStep, dstStep]
    cases c <;> rfl

/-- Both body proofs start at the first MIR statement with separate protectors
for the page and each cursor, including when the page is empty. -/
theorem enter (c : Site) (a : Input) (ok : Bounded a)
    (exec : ∀ s x, Running a a.page a.src a.dst s x →
      Runs (api c) tbProgramMeta (result c a) (first c a s x)) :
    Returns c a := by
  have lookup : Trusted.MirSemantics.getElem? program.bodies (fn c) =
      some (body c) := by cases c <;> rfl
  have valid := validArgs c a ok
  refine ⟨⟨body c, lookup, by cases c <;> rfl, static c, valid⟩, ?_⟩
  let m := memory a.page a.src a.dst
  let ⟨x, running, step⟩ := retag c a ok
  refine TbTrace.outcome ?_ (exec _ x running)
  refine SharedEntry.enter (y := loans x) (mi := tbProgramMeta)
    (cm := m) (tys := params c) (vals := (query c a).args)
    (ts := [tag 1, tag 2, tag 3, .none]) (us := tags)
    valid lookup rfl rfl ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ (spans _ c a) ?_
    (beginFrame (WriterRoots.valid m)).1 step <;> cases c <;> rfl

end CompactStart
