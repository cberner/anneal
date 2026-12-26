-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawBegin
import RawPrior
import RawAssert
import RawAddress

namespace RawProof
open Trusted.MirAst Trusted.MirSemantics Spec RawExec BranchBuild
open RawPlace (Args)

variable {w : Option Nat} {n i : Nat} {page old key : Bytes} {p : Page}
  {ks : List Bytes} {ps : List Page} {sums : Checksums}

-- The counter, checksum and child pointer are committed before the
-- conversion. Both the normal path and a panic start with these writes.
theorem children {s : StateTb} {x : WriterHeap.Heap} {bs : List AllocByte}
    {post : TerminalOut → Prop} (lt : i < n) (ok : p.valid)
    (sum : BitVec 128) (space : dataStart w n ≤ page.length) (pos : Nat)
    (h : RawState.Running ⟨.branch w n i, page, bs, bs⟩ (some key) page s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ id root st y ls,
      let a : Args := ⟨w, n, ⟨id, root, i⟩, p, sum, key, pos⟩
      let d := RawIncrement.advance ⟨.branch w n i, page, bs, bs⟩ a
      RawState.Running d (some key) (writeChild page n (i + 1) p sum) st y ls →
      RawFlow.Kept (some a.row) ls st y → (y.path 1).tip = 2 →
      RawPlace.after .nthPage a d post st y) :
    TbTrace.Runs (RawContext.api 2) RawMir.tbProgramMeta post
      (RawContext.first s {id := 1} x 2 RawMir.body_2
        (RawInput.nth page bs key p sum i).args
        [TbTrace.tag 4, TbTrace.tag 5, RawPlace.pageTag, .none, .none]) := by
  let ⟨left, right⟩ := bounds lt (Nat.le_trans
    (show endAt n 0 ≤ dataStart w n from Nat.le_add_right _ _) space)
  refine RawAssert.start w n i key p sum pos h rfl lt tip ?_
  intro u y id root a hy ky tipY
  refine RawIncrement.run a hy ky rfl lt tipY ?_
  intro v z hz kz tipZ
  refine RawAddress.checksum a hz kz rfl tipZ ?_
  intro b hb kb tipB
  refine RawMaterial.write .nthSum a hb kb rfl tipB
    (fun eq => nomatch eq) ok left ?_
  intro st g ls hg kg tipG
  refine RawAddress.pointer a hg kg rfl tipG ?_
  intro q hq kq tipQ
  refine RawMaterial.write .nthPage a hq kq rfl tipQ
    (fun eq => nomatch eq) ok ?_ ?_
  · rw [hq.length]
    exact right
  intro last r rest hr kr tipR
  exact next id root last r rest hr kr tipR

-- The address calculation is over the page after both child writes.
-- The prefix invariant gives its value before any new offset is stored.
theorem nth (fit : PageInput.fits w) (narrow : n < 65536)
    (small : page.length < 2 ^ 63) (lt : i < n) (ok : p.valid)
    (sum : BitVec 128) (space : dataStart w n ≤ page.length)
    (start : Nat) (val : start = keyOffset w n (writeChild page n (i + 1) p sum) i)
    (bound : start + key.length ≤ page.length)
    (table : w = none →
      endAt n i + 4 ≤ page.length ∧ start + key.length < 4294967296)
    (len : (writeNthKey w n i page key p sum).length = page.length) :
    Step w n i page key p sum := by
  subst start
  let pos := keyOffset w n (writeChild page n (i + 1) p sum) i
  let ⟨bs, stored⟩ := RawRecord.branch page w n i fit narrow (Nat.le_of_lt lt) small
  have size := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound) small
  refine ⟨bs, _, stored.encoded, RawRecord.frame stored _ (i + 1) len lt, ?_⟩
  refine RawStart.nth stored key size p ok sum ?_
  intro s x h tip
  refine children lt ok sum space pos h tip ?_
  intro id root last r rest a d hr kr tipR
  exact payload a hr kr rfl tipR lt rfl space bound table

theorem step (fit : PageInput.fits w) (narrow : ks.length < 65536)
    (small : old.length < 2 ^ 63) (room : size w ks ≤ old.length)
    (fits : fitsColumn w (dataStart w ks.length) ks)
    (h : Prefix w ps ks sums old i page) (atKey : ks[i]? = some key)
    (atChild : ps[i + 1]? = some p) (ok : p.valid) :
    Step w ks.length i page key p (sums (i + 1)) ∧
      Prefix w ps ks sums old (i + 1)
        (writeNthKey w ks.length i page key p (sums (i + 1))) := by
  let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atKey
  let ⟨actual, after⟩ := write_nth_key room fits h atKey atChild
  let ⟨_, advance, stop, table⟩ := key_bounds fits atKey
  have cap := h.capacity
  rw [← cap] at room small
  have space : dataStart w ks.length ≤ page.length :=
    Nat.le_trans (Nat.le_add_right _ _) room
  refine ⟨nth fit narrow small lt ok _ space _ actual.symm ?_ ?_
    (after.capacity.trans cap.symm), after⟩
  · rw [advance]
    exact Nat.le_trans stop room
  · intro variableWidth
    subst w
    rw [advance]
    exact ⟨Nat.le_trans table.2.1 space, table.2.2⟩

end RawProof

namespace BranchNew
open Spec PageInput BranchBuild

theorem buildCalls : RawExec.BuildCalls := by
  intro c p old ps ks ready small sums
  let ⟨_, _, _, bound, room, ne, narrow, _, fits⟩ := ready
  have space : dataStart c.keyWidth ks.length ≤ old.length :=
    Nat.le_trans (Nat.le_add_right _ ks.flatten.length) room
  have len : ks.flatten.length < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) room) bound
  have fit := fit_column ne fits len
  refine ⟨?_, ?_, ?_⟩
  · intro child found ok
    have same := (new_page false space).1
    refine ⟨RawProof.first fit narrow ?_ ?_ ok _, write_first_page room found _ _⟩
    · rw [same]
      exact small
    · rw [same]
      exact Nat.le_trans (Nat.le_add_right _ _) space
  · intro i page key child h atKey atChild ok
    exact RawProof.step fit narrow small room fits h atKey atChild ok
  · let ⟨out, ran, done⟩ :=
      (build_law c p old ps ks ready).2 false sums |>.2 (fun _ => none)
    refine ⟨out, ran, RawProof.finish fit narrow ?_⟩
    rw [done.2.1]
    exact small

end BranchNew
