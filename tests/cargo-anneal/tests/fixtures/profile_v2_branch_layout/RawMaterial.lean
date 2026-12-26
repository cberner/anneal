-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawCast
import RawInputSpec
import SharedArray
import RawEncode

namespace RawMove
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace RawSource
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat} {id root q v : Nat}

abbrev movedSlots (c : Site) (a : Args) (d : Data) (id : Nat) :=
  let src := [blank, .dead, RawSource.ptr id, LocalSlot.indirect ⟨id, 0⟩] ++
    RawSource.left c
  slots c a d ([slot .unit, blank, RawDest.target c a] ++
    (dead 6 ++ (blank :: src))) (pointer d)

abbrev movedTags (c : Site) (t q : Nat) :=
  (RawDest.rangeTags c t).set (dst c + 12) (tag q)

theorem copy (c : Site) (a : Args)
    (h : Running d (input c a) page s x (ls ++ [buffer c a id]))
    (k : Kept (index c a) ls s x)
    (owner : Owner x u) (held : Held x s (buffer c a id) root)
    (reader : (x.path id).reader v)
    (outside : lastId (input c a) < id) (bound : off c a + len c ≤ page.length)
    (next : ∀ y, let out := copied c a page
      let st := RawState.update s out
      Running d (input c a) out st y (ls ++ [buffer c a id]) →
      Kept (index c a) ls st y → Held y st (buffer c a id) root →
      run c post st y (tailBlock c) 0 (movedSlots c a d id) (movedTags c t q)) :
    run c post s x (tailBlock c - 1) 5
      (wide c a d id) (sourceTags c t u q v) := by
  have ne := Nat.ne_of_gt (Nat.lt_trans (show 1 < lastId (input c a) by
    cases c <;> simp only [lastId] <;> decide) outside)
  have room : off c a + (bytes c a).length ≤ page.length := by
    rw [RawSource.length]
    exact bound
  let data := bytes c a
  have found : findAllocation id s.mem.allocations =
      some ⟨id, 0, .mut, storage data, true⟩ := held.lookup
  cases c
  all_goals
    refine h.copy owner (.inr reader) found ne room
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl))
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y newPage live kept
    exact next y live (k.write kept newPage) (held.update ne kept newPage)

variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat} {id root q : Nat}

abbrev retiredSlots (c : Site) (a : Args) (d : Data) (id : Nat) :=
  let src := [.dead, .dead, RawSource.ptr id, .dead] ++ RawSource.left c
  slots c a d ([slot .unit, .dead, RawDest.target c a] ++
    (dead 6 ++ (blank :: src))) (pointer d)

private theorem clear (c : Site) (a : Args) (d : Data)
    (next : after c a d post s x) :
    run c post s x (tailBlock c) 3
      (retiredSlots c a d id) (movedTags c t q) := by
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

theorem retire (c : Site) (a : Args)
    (h : Running d (input c a) page s x (ls ++ [buffer c a id]))
    (k : Kept (index c a) ls s x)
    (held : Held x s (buffer c a id) root)
    (outside : lastId (input c a) < id)
    (newer : ∀ b, b ∈ ls → b.allocId < id)
    (fresh : id < s.mem.nextAllocId)
    (next : ∀ st y rest, Running d (input c a) page st y rest →
      Kept (index c a) rest st y → (y.path 1).tip = 2 →
      after c a d post st y) :
    run c post s x (tailBlock c) 0 (movedSlots c a d id) (movedTags c t q) := by
  let st := dispose s (buffer c a id)
  let site := c
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine h.dead held rfl rfl outside rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
    intro y live preserves
    let ⟨ok, tip⟩ := live.resetPage
    exact clear (id := id) (t := t) (q := q) (s := st) (x := y.trim 1 2)
      site a d (next st _ _ ok (k.recycle newer fresh held preserves).reset tip)

-- Read the encoded temporary as a shared slice, execute copy_from_slice
-- and retire the array. An earlier spill of the row must remain live.
theorem write (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x) (owner : Owner x u)
    (bound : off c a + len c ≤ page.length)
    (next : ∀ st y rest, Running d (input c a) (copied c a page) st y rest →
      Kept (index c a) rest st y → (y.path 1).tip = 2 →
      after c a d post st y) :
    run c post s x (tailBlock c - 1) 1
      (encoded c a d) (RawDest.both c t u) := by
  refine RawSource.borrow c a h k owner ?_
  intro z st hz kz held fresh read active
  refine RawSource.reborrow c a hz kz active held read ?_
  intro w hw kw owned keep reader
  refine RawSource.cast c a hw kw owned keep reader ?_
  intro b hb kb dest saved wide
  refine copy c a hb kb dest saved wide h.next bound ?_
  intro y out r hy ky slot
  exact retire c a hy ky slot h.next k.prior fresh next

end RawMove

namespace RawArray
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec (unsigned_ok)
open SharedArray (byte)
open Spec (little byteVal arrayVal)

theorem check_ok (sum : BitVec 128) :
    checkValV2 (RawInput.check sum) (.int .i128 false) = true :=
  unsigned_ok sum.isLt

theorem array_ok (sum : BitVec 128) :
    checkValV2 (arrayVal (little 16 sum.toNat)) (.array byte 16) = true :=
  SharedArray.array_ok 16 sum.toNat

private theorem littleBytes (k n : Nat) :
    (leBytesOfNat k n).map (fun b =>
      Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) =
      (little k n).map byteVal := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytesOfNat, little, List.map_cons, List.map_cons,
      u8_toNat_ofNat_of_lt (nat_mod_lt _ (by decide)), ih]
    rfl

-- The checksum already occupies the full scalar width. Every bit pattern
-- therefore passes the conversion's well-formedness check.
theorem intToLeBytes (s : StateTb) (dst : Nat) (sum : BitVec 128) :
    execCoreCallTb {} dst {} s (.intToLeBytes .i128 false)
      [(.int .i128 false, RawInput.check sum)] [.none] (.array byte 16) [] =
      (.ok (arrayVal (little 16 sum.toNat)) s.mem, .none, s) := by
  have well : (ScalarVal.mk .i128 false sum).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt (w := .i128) sum.isLt, beq_self_eq_true]
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, RawInput.check, encodeUInt]
  rw [well, littleBytes]
  rfl

end RawArray

namespace RawMaterial
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace RawSource
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat}

private abbrev initSlots (c : Site) (a : Args) (d : Data) :=
  RawDest.ready c a d (List.replicate 5 blank)

private theorem allocate (c : Site) (a : Args) (d : Data)
    (field : c ≠ .offset)
    (next : run c post s x (pc c + 3) 8
      (initSlots c a d) (RawDest.both c t u)) :
    run c post s x (pc c + 3) 3
      (RawDest.ready c a d (RawTarget.more c)) (RawDest.both c t u) := by
  cases c
  case offset => exact False.elim (field rfl)
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

private theorem encode (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls) (k : Kept (index c a) ls s x)
    (owner : Owner x u) (field : c ≠ .offset) (ok : a.p.valid)
    (next : ∀ y, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y u →
      run c post s y (tailBlock c - 1) 1 (encoded c a d)
        (RawDest.both c t u)) :
    run c post s x (pc c + 3) 8
      (initSlots c a d) (RawDest.both c t u) := by
  cases c
  case offset => exact False.elim (field rfl)
  case firstSum | nthSum | replaceSum =>
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (RawArray.check_ok a.sum)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
      (RawArray.intToLeBytes _ _ a.sum) rfl
      (RawArray.array_ok a.sum) (LeafSlice.putLive rfl rfl) ?_
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl (next x h k owner)
  case firstPage | nthPage | replacePage =>
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (RawPage.plain ok).typed
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine RawEncode.call (s := s) h.valid ok true
      rfl rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y valid grows
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl
      (next y (h.extend valid grows) (k.extend grows) (owner.extend grows))

theorem write (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x) (eq : d.kind = kind c a)
    (tip : (x.path 1).tip = 2) (field : c ≠ .offset) (ok : a.p.valid)
    (bound : off c a + len c ≤ page.length)
    (next : ∀ st y rest, Running d (input c a) (copied c a page) st y rest →
      Kept (index c a) rest st y → (y.path 1).tip = 2 →
      after c a d post st y) :
    before c a d post s x := by
  refine RawDest.prepare c a h k eq tip bound ?_
  intro y t u hy ky dest
  refine allocate c a d field ?_
  refine encode c a hy ky dest field ok ?_
  intro z hz kz owner
  exact RawMove.write c a hz kz owner bound next

end RawMaterial
