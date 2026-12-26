-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditLoad
import EditWidth
import EditModify
import EditInvoke
import EditStart
import EditHold
import EditCount
import FieldBounds
import LeafEditProofs

namespace EditAddress
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open EditContext EditState EditCell WriterHeap SharedArith

-- Only locals 13, 14 and 20 through 22 differ at entry to bb5, bb9 and bb15.
-- Group the suffix on the right so indexing early slots can skip it.
private noncomputable abbrev locals (a : Args) (d : Data)
    (accessorRef pos unit test widthRef : LocalSlot) :=
  start a ++ [.indirect ⟨a.id, 0⟩, .dead, .dead, .dead, slot (word a.count),
    accessorRef, pos, .dead, .dead, .dead, blank, blank, unit, test,
    widthRef] ++
    (dead 3 ++ [blank, blank] ++ (dead 11 ++ [blank] ++
      (dead 7 ++ [blank] ++ (dead 9 ++ [blank] ++
        (dead 5 ++ tail .value d blank blank)))))

-- The count call moved the accessor reference out of local 13. The
-- accessor itself remains on the stack in local 8.
noncomputable abbrev before (a : Args) (d : Data) :=
  locals a d blank .dead .dead .dead .dead

variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {post : TerminalOut → Prop}

private theorem prepareLoad (a : Args)
    (next : run .value post s x 15 8 (EditLoad.before .value a d)
      (tags .value .none .none)) :
    run .value post s x 15 0
      (locals a d .dead (slot (word a.off)) (slot .unit) blank .dead)
      (tags .value .none .none) := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next

-- Only variable-width keys have a table of key ends before the value ends.
private theorem skipKeyEnds (a : Args) (missing : Bool)
    (count : a.count < 65536)
    (limit : 4 + 4 * a.i + (if missing then 4 * a.count else 0) < 2 ^ 64)
    (next : run .value post s x 15 0
      (locals a d .dead
        (slot (word (4 + 4 * a.i + (if missing then 4 * a.count else 0))))
        (slot .unit) blank .dead)
      (tags .value .none .none)) :
    run .value post s x 9 0
      (locals a d .dead (slot (word (4 + 4 * a.i))) (slot .unit)
        (slot (.bool missing)) blank)
      (tags .value .none .none) := by
  cases missing with
  | false =>
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 1 rfl ?_
    exact next
  | true =>
    change 4 + 4 * a.i + 4 * a.count < 2 ^ 64 at limit
    have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
    have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
    have n : a.count < 2 ^ 64 := Nat.lt_trans count (by decide)
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok n) rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) n size)) (pair_ok size) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok size) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add base size limit)) (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok limit) rfl rfl ?_
    refine steps 3 rfl ?_
    exact next

-- The key width test borrows the receiver. Pass the resulting heap to
-- the load with the value end's byte offset in local 14.
theorem compute (a : Args) (h : Running d .none d.page s x ls)
    (tip : (x.path 1).tip = 2) (count : a.count < 65536)
    (bound : a.off + 4 ≤ d.page.length)
    (pos : a.off = (4 + 4 * a.i) + (if d.kw.isNone then 4 * a.count else 0))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .value post s y 15 8 (EditLoad.before .value a d) (tags .value .none .none)) :
    run .value post s x 5 0 (before a d) (tags .value .none .none) := by
  have limit : a.off < 2 ^ 64 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) bound)
      h.stored.small) (by decide)
  rw [pos] at limit
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have index := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) size
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok index) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) index size)) (pair_ok size) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok size) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) size base)) (pair_ok base) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditWidth.borrow h.ready (h.live tip) .key rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz borrow reader
  refine WriterSteps.call (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (EditWidth.isNone h.ready vz .key reader _)
    rfl rfl ?_
  intro y vy test
  refine skipKeyEnds (s := s) (x := y) (d := d) a d.kw.isNone count limit ?_
  rw [← pos]
  exact prepareLoad a (next y vy (borrow.trans test))

end EditAddress

namespace EditFetch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open EditCell

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {i n : Nat} {dlt : Int}

abbrev trailing (d : Data) :=
  dead 4 ++ [blank, blank] ++ (dead 6 ++ [blank, blank] ++
    (dead 11 ++ [blank] ++ (dead 7 ++ [blank] ++ (dead 9 ++ [blank] ++
      (dead 5 ++ [page d, blank, blank])))))

noncomputable abbrev locals (i : Nat) (dlt : Int) (d : Data)
    (acc count ref : LocalSlot) :=
  start ⟨i, dlt, 0, 0, 0⟩ ++
    [acc, .dead, .dead, .dead, count, ref] ++ trailing d

abbrev tagged (d : Data) (t : Nat) :=
  (tags .value .none .none).set 8 (EditInvoke.tv d t)

-- The widths move into the callee. The returned accessor retains a
-- shared reference to the page and the count decoded from its header.
theorem fetch (h : Running d .none d.page s x) (tip : (x.path 1).tip = 2)
    (field : Fields.WordAt d.page 2 2 n)
    (next : ∀ y t, Running d .none d.page s y → (y.path 1).tip = 2 →
      run .value post s y 4 5
        (locals i dlt d (slot (EditInvoke.val d n)) blank blank)
        (tagged d t)) :
    run .value post s x 3 4 (EditEntry.before .value i dlt)
      (EditEntry.initialTags .value) := by
  have pageRef := EditSlice.pageRef h.ready h.backing rfl
  refine steps 2 rfl ?_
  refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafSlice.putLive rfl rfl) ?_
  intro y vy xy
  have a := (h.live tip).extend vy xy
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditSlice.borrow a pageRef rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro z vz yz reader
  have b := a.extend vz yz
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditWidth.load (mode := .mut) h.ready b .key rfl rfl rfl)
    (EditWidth.checkWidth h.ready .key) (LeafSlice.putLive rfl rfl) rfl ?_
  intro v vv zv _
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := v) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditWidth.load (mode := .mut) h.ready (b.extend vv zv)
      .value rfl rfl rfl)
    (EditWidth.checkWidth h.ready .value) (LeafSlice.putLive rfl rfl) rfl ?_
  intro w vw vw' _
  have kept := zv.trans vw'
  refine EditInvoke.invoke ⟨h.ready, h.backing⟩ vw (kept.keep reader) field
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl
      (argument rfl rfl rfl rfl rfl))) rfl ?_
  intro q t ok wq _
  have growth := (xy.trans yz).trans (kept.trans wq)
  refine ⟨_, _, LeafSlice.putLive rfl rfl, ?_⟩
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next q t (h.extend ok growth) ((growth.tip 1).trans tip)

end EditFetch

namespace EditUpdate
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open EditFlow EditCell EditModify EditExec

variable {kw vw : Option Nat} {page out : Bytes} {i p : Nat} {d : Int}

private theorem result {w : Option Nat}
    (done : LeafEdit.updateEnd w p d page = some out) (lo : 4 ≤ p) :
    out.length = page.length ∧ LeafEdit.count out = LeafEdit.count page ∧
    (w.isSome = true → out = page) ∧
    (w = none → ∃ m, p + 4 ≤ page.length ∧ m < 4294967296 ∧
      Int.ofNat (readNat 4 (page.drop p)) + d = Int.ofNat m ∧
      out = LeafEdit.write page p (little 4 m)) := by
  cases w with
  | some _ =>
    have eq : page = out := Option.some.inj done
    rw [eq]
    exact ⟨rfl, rfl, fun _ => rfl, fun h => nomatch h⟩
  | none =>
    let y := Int.ofNat (readNat 4 (page.drop p)) + d
    by_cases valid : p + 4 ≤ page.length ∧ 0 ≤ y ∧ y < 4294967296
    · let ⟨eq, len, count, _⟩ := LeafEdit.update_slot (d := d) lo valid.1 valid.2
      have changeOut := Option.some.inj (done.symm.trans eq)
      rw [changeOut]
      exact ⟨len, count, (fun h => nomatch h), fun _ =>
        ⟨y.toNat, valid.1, (Int.toNat_lt valid.2.1).mpr valid.2.2,
          (Int.toNat_of_nonneg valid.2.1).symm, rfl⟩⟩
    · unfold LeafEdit.updateEnd at done
      dsimp only at done
      rw [ite_eq_right valid] at done
      contradiction

theorem key : UpdateLaw true := by
  intro kw vw page i d out hk hv small fit hd done
  let ⟨len, count, fixed, update⟩ := result (w := kw) (p := 4 + 4 * i)
    done (Nat.le_add_right _ _)
  let ⟨bs, stored⟩ := EditRecord.pack kw vw page hk hv small
  refine ⟨len, count, bs, stored.encoded, EditStart.key stored i fit d ?_⟩
  intro s x h tip
  refine EditEntry.check .key h tip i d fixed ?_
  intro var y hy last
  let ⟨m, bound, limit, sum, eq⟩ := update var
  rw [eq]
  let a : Args := ⟨i, d, 0, 0, 0⟩
  refine EditEntry.address hy bound ?_
  refine EditModify.modify .key a hy (EditFlow.empty s y) last
    (Fields.WordAt.of_read bound rfl) hd limit sum ?_
  intro st z rest live kept
  exact EditModify.key a live kept

theorem value : UpdateLaw false := by
  intro kw vw page i d out hk hv small fit hd done
  let n := LeafEdit.count page
  let p := pos false kw page i
  have lo : 4 ≤ p := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  let ⟨len, count, fixed, update⟩ := result (w := vw) (p := p) done lo
  let ⟨bs, stored⟩ := EditRecord.pack kw vw page hk hv small
  refine ⟨len, count, bs, stored.encoded, EditStart.value stored i fit d ?_⟩
  intro s x h tip
  refine EditEntry.check .value h tip i d fixed ?_
  intro var y hy last
  let ⟨m, bound, limit, sum, eq⟩ := update var
  rw [eq]
  have header : Fields.WordAt page 2 2 n := Fields.WordAt.of_read
    (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ _) bound)) rfl
  refine EditFetch.fetch hy last header ?_
  intro z t hz tipz
  refine EditHold.borrow hz tipz header.fits t rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl ?_
  intro w st spill id hw kept reader final fields clean
  obtain ⟨j, root, data⟩ := spill
  change j = s.mem.nextAllocId at id
  subst j
  let spill : Spill := ⟨s.mem.nextAllocId, root, data⟩
  let ⟨_, held⟩ := kept.active spill rfl
  refine EditCount.invoke (s := st) (x := w) (i := spill) (root := 9)
    ⟨hw.ready, hw.backing⟩ held.lookup fields clean header.fits hw.valid
    reader rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro u valid more
  let a : Args := ⟨i, d, n, spill.id, p⟩
  have addr : p = 4 + 4 * i + (if kw.isNone then 4 * n else 0) := by
    change 4 + offsetBytes n kw.isSome + 4 * i = _
    rw [Nat.add_right_comm]
    cases kw <;> rfl
  refine EditAddress.compute a (hw.extend valid more)
    ((more.tip _).trans final) header.fits bound addr ?_
  intro v good grows
  refine EditModify.modify .value a (hw.extend good (more.trans grows))
    (kept.extend (more.trans grows)) ((grows.tip _).trans ((more.tip _).trans final))
    (Fields.WordAt.of_read bound rfl) hd limit sum ?_
  intro r j rest live carry
  exact EditModify.value a rfl live carry

end EditUpdate
