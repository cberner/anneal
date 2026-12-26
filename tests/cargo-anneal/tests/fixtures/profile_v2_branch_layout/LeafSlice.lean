-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext

namespace LeafSlice
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafContext LeafInput LeafMir PageInput WriterHeap

variable {d : Data} {s u : StateTb} {x : Heap} {t i k : Nat} {mode : Mutability}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

private abbrev sliceTy := MirTy.slice (.int .i8 false)
private abbrev field : Place := ⟨1, [.deref, .field 0 (.ref .mut sliceTy)]⟩

-- Append can change the page between copies. The stored pointer still
-- describes the whole initialized allocation when its length is unchanged.
theorem pageRef {current : Spec.Bytes} (h : Ready d s)
    (page : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage current, true⟩)
    (len : current.length = d.page.length) :
    refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok () := by
  unfold view
  rw [← len]
  exact LeafTypes.sliceRef page (by rw [len]; exact h.stored.small)

private theorem projectedRead (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false field =
      .ok (.ref .mut sliceTy, some (view d.page), ls, s.mem) := by
  have size : 72 ≤ d.bs.length := Nat.le_of_eq h.stored.length.symm
  have room : isInBounds ⟨2, 3, .mut, d.bs, true⟩ 0 72 = true :=
    Nat.ble_eq_true_of_le size
  have bytes : readBytes s.mem ⟨2, 32⟩ 16 3 = .ok ((d.bs.drop 32).take 16) :=
    readBytes_ok_of_alloc (place := ⟨2, 32⟩) (size := 16) h.found rfl
      (Nat.ble_eq_true_of_le (Nat.le_trans (by decide) size)) rfl
  have load : loadPlaceLeafAtV2 s.mem (.rawPtr .shared ty_2)
      field.projection (.ref .mut sliceTy) ⟨2, 32⟩ =
      .ok (some (view d.page)) := by
    change (match readBytes s.mem ⟨2, 32⟩ 16 3 with
      | .error e => Except.error e
      | .ok bs => decodeValV2 profileV2TargetEndian (.ref .mut sliceTy) bs) = _
    rw [bytes]
    exact h.stored.data
  dsimp only [readPlaceV2, field]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
    [.field 0 (.ref .mut sliceTy)] = _
  simp only [readDerefProjectedV2, slot, builder,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨72, 3⟩ from rfl,
    show projectMemoryLayoutV2 ty_2 [.field 0 (.ref .mut sliceTy)] =
      .ok (.ref .mut sliceTy, 32) from rfl,
    show layoutOfTyV2 (.ref .mut sliceTy) = some ⟨16, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, h.found, room, load]
  rfl

-- The builder tag authorizes reading the two words. Only the address
-- carries the stored page tag. The length must be free of provenance.
theorem copyField (h : Ready d s) (live : Live s x t)
    (page : refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok ())
    (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    ∃ y, evalRvalueTb {} (some i) tys ls ts (x.apply u)
        (.ref .mut (.slice (.int .i8 false)))
        (.use (.copy ⟨1, [.deref,
          .field 0 (.ref .mut (.slice (.int .i8 false)))]⟩))
        [] = .ok (view d.page, tag 2, ls, ts, y.apply u) ∧
      Valid s.mem y ∧ Preserves x y := by
  have valid : Valid u.mem x := mem.symm ▸ live.valid
  let ⟨y, access, ok, more⟩ := WriterHeap.read (off := 32) (len := 16)
    rules valid (mem.symm ▸ h.recordAlloc) live.builder (by decide)
  have prov : tbCheckMemProvOk s.mem 2 32 16 (.ref .mut sliceTy)
      (view d.page) = true := by
    rw [tbCheckMemProvOk, h.found]
    exact h.stored.lengthClean
  have stored : tbReadValTags 2 32 (.ref .mut sliceTy) (view d.page)
      (y.apply u).memTags = tag 2 := by
    rw [show (y.apply u).memTags = s.memTags from tags]
    exact congrArg TbTagVal.ptrTag h.tagged
  have commit : tbCommitMemRead (x.apply u) u.mem (.ref .mut sliceTy) 2 32
      (some t) (some (view d.page)) false = .ok (tag 2, y.apply u) := by
    rw [tbCommitMemRead,
      show layoutOfTyV2 (.ref .mut sliceTy) = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [show (y.apply u).mem = s.mem from mem, prov, stored]
    rfl
  have read : readPlaceTb tys ls ts (x.apply u) false field =
      .ok (.ref .mut sliceTy, some (view d.page), tag 2, ls, ts,
        y.apply u) := by
    have load := projectedRead h ty val
    rw [← mem] at load
    dsimp only [readPlaceTb, field]
    rw [ty, val, tv]
    change (match readPlaceV2 tys ls u.mem false field with
      | .error e => Except.error e
      | .ok (pty, v, slots, m) =>
        match tbCommitMemRead (x.apply u) m pty 2 32 (some t) v false with
        | .error e => .error e
        | .ok (vtag, st) => .ok (pty, v, vtag, slots, ts, st)) = _
    rw [load]
    dsimp only
    rw [commit]
  have checked : refsValidInMemTb (y.apply u).mem (.ref .mut sliceTy)
      (view d.page) {} none [] [] = .ok () := by
    rw [show (y.apply u).mem = s.mem from mem]
    exact page
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [checked]
  rfl

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock} {ys : Slots}
  {us : TbTrace.Tags}

-- Append stores copies in locals 177 through 180. Reduce each list update
-- one cons at a time so the kernel need not unfold a stack of nested matches.
theorem setLive {α : Type} {xs : List α} {old : α}
    (live : Trusted.MirSemantics.getElem? xs i = some old) (v : α) :
    Trusted.MirSemantics.setElem? xs i v = some (xs.set i v) := by
  induction xs generalizing i with
  | nil => cases live
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [Trusted.MirSemantics.setElem?, ih live]
      rfl

theorem putLive {old : Option Val} {prev tv : TbTagVal} {v : Val}
    (live : Trusted.MirSemantics.getElem? ls i = some (.immediate old))
    (tagged : Trusted.MirSemantics.getElem? ts i = some prev) :
    put i ls ts v tv = some (ls.set i (slot v), ts.set i tv) := by
  rw [put, live, setLive live, setLive tagged]

-- Use both the memory tags and the bytes. The copy recovers
-- the original page tag while the builder read advances the heap.
theorem copy (h : Ready d s) (live : Live s x t)
    (page : refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok ())
    (same : x.apply u = u) (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩ (.use (.copy ⟨1, [.deref,
        .field 0 (.ref .mut (.slice (.int .i8 false)))]⟩))))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ =
      some (.ref .mut (.slice (.int .i8 false))))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (saved : put i f.frame.locals f.localTags (view d.page) (tag 2) =
      some (ys, us))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs p mi post (advance f rest (y.apply u) ys us)) :
    Runs p mi post u := by
  let ⟨y, step, valid, more⟩ :=
    copyField (i := i) h live page mem tags ty val tv
  rw [same, ← tm, ← vt] at step
  exact TbTrace.assign head body block stmt dest step rfl saved rfl
    (next y valid more)

-- Both the builder's page and append's shared arguments can be borrowed
-- with &*p. Invert slice validity to bound the Tree Borrows access, even
-- for an empty slice or a slice starting inside the allocation.
theorem refDeref {m : MemoryState} {id : Nat} {off len : UInt64}
    (valid : Valid m x) (active : (x.path id).active t)
    (slice : refValidInMem m mode (.slice (.int .i8 false))
      (.slicePtr ⟨some id, off, .isize⟩ len) = .ok ())
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref mode (.slice (.int .i8 false))))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.slicePtr ⟨some id, off, .isize⟩ len)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    WriterSteps.Reads x m {} k tys ls ts
      (.ref .shared (.slice (.int .i8 false)))
      (.ref .shared ⟨i, [.deref]⟩) (.slicePtr ⟨some id, off, .isize⟩ len)
      (tag x.next) (fun y => (y.path id).reader x.next) := by
  intro st eq
  subst m
  let ptr : PtrVal := ⟨some id, off, .isize⟩
  have raw : sliceFromRawPartsCheck st.mem false 1 0 ptr len =
      .ok (.slicePtr ptr len) := by
    have check := sliceCheck_of_refValidInMem slice
    cases mode with
    | shared => exact check
    | «mut» => exact sliceCheck_shared_of_mut check
  let ⟨a, found, alive, bound, _⟩ :=
    (sliceFromRawPartsCheck_u8_inv raw).2.2.2 id rfl
  have alloc : SharedHeap.Found st.mem id a.bytes.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq _ _).trans found, alive, rfl⟩
  let ⟨y, step, ok, more, fresh⟩ := WriterHeap.borrow (ptr := ptr)
    (len := len.toNat * 1) rules valid alloc active rfl
    (by rw [Nat.mul_one]; exact bound)
  have good : refValidInMemTb (x.apply st).mem .shared sliceTy
      (.slicePtr ptr len) {} none [] = .ok () :=
    refValidInMem_of_sliceCheck (reqMut := .shared) raw
  change tbReborrowVal (x.apply st) none .default_ false (.ref .shared sliceTy)
    (.slicePtr ptr len) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) at step
  refine ⟨y, ?_, ok, more, fresh⟩
  change evalRefRvalueTb {} k tys ls ts (x.apply st) (.ref .shared sliceTy)
    .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  cases mode <;>
    dsimp only [slot, readSlotValTb, Option.getD] <;>
    rw [good, step] <;> rfl

end LeafSlice
