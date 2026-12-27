-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Writers
import ReaderProof
import WriterCodeProof
import FlushCodeProof
import FinishProof
import PublicationProof
import Init.Data.Nat.MinMax

namespace MVCC.Writers

variable {Map : Type} (db : Database Map)

theorem draft : readDraft db = some (start db) := by
  unfold readDraft Flow.events
  rw [WriterCode.roots.1, WriterCode.roots.2.2.1,
    WriterCode.roots.2.2.2, WriterCode.checkId.1, load_latest]
  rfl

theorem memory (w : Draft Map) (err : Publication.Error)
    (policy : Option Bool) (two shrunk : Bool) (e : End)
    (valid : shrunk = true → policy.isSome = true) :
    runMemory db.header w err policy two shrunk e =
      some (finish db w e).header := by
  have h := Publication.effects _ db.header w.version
  have install := h.2.2.2 policy two shrunk valid
  cases e with
  | before mode =>
    cases mode with
    | immediate => exact h.2.2.1 err two
    | deferred => exact h.2.1
  | installed mode failed =>
    cases mode with
    | immediate => exact install
    | deferred => exact h.1
  | epilogue system failed =>
    rw [runMemory, install]
    exact (Publication.effects _ (publish db.header w.version .immediate)
      (extra w.version system)).1
  | _ => rfl

theorem continuing (ok : continuable db) : Opened db := by
  have clock := Nat.le_max_left db.clock (latest db.header).user.id
  have latestId := Nat.le_max_right db.clock (latest db.header).user.id
  exact ⟨⟨rfl, rfl, Nat.lt_succ_of_le latestId, ok.2.2, ok.2.1⟩,
    Nat.lt_succ_of_le clock, rfl, rfl, rfl, rfl, rfl, rfl, Readers.opened _ _⟩

theorem opened (ok : canStart db) : Opened db :=
  continuing db ⟨ok.1, ok.2.1, ok.2.2.1⟩

theorem busy {w : Draft Map} (hw : Issued db w) : ¬canStart db := by
  intro free
  have blocked := hw.1.symm.trans free.1
  cases blocked

theorem private_state {w : Draft Map} (hw : Issued db w) (c : Change Map) :
    Private db w c :=
  ⟨⟨rfl, hw.2⟩, rfl, rfl, Readers.opened _ _⟩

theorem Series.lookup {t : Table Map} {m n : Map} {ps}
    (edits : Series t m ps n) : t.lookup n = applyAll t (t.lookup m) ps := by
  induction edits with
  | nil => rfl
  | cons first _ ih =>
    rw [ih, funext first.2]
    rfl

theorem edit_lookup (t : Table Map) (m : Map) (c : Change Map)
    (ok : Correct t m c) (q : Blob) :
    t.lookup c.data q = applyEdit t (t.lookup m) c.edit q := by
  cases c with
  | mk op root data system pages pending =>
    cases op with
    | update k v prev => exact ok.2 q
    | bulk ps => exact congrFun (Series.lookup ok) q
    | relocate =>
      change data = m at ok
      exact congrArg (fun x => t.lookup x q) ok
    | restore s => exact congrArg (fun x => t.lookup x q) ok.1

theorem replay_congr (t : Table Map) (a b : View) (h : ∀ q, a q = b q)
    (cs : List (Change Map)) (q : Blob) : replay t a cs q = replay t b cs q :=
  congrArg (fun m => replay t m cs q) (funext h)

theorem build_law (t : Table Map) (w : Draft Map) (cs : List (Change Map))
    (ok : WellFormed t w.version.user.data cs) :
    (build w cs).version.user.id = w.version.user.id ∧
    ∀ q, t.lookup (build w cs).version.user.data q =
      replay t (t.lookup w.version.user.data) cs q := by
  induction cs generalizing w with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have tail := ih (advance w c) ok.2
    refine ⟨tail.1, fun q => (tail.2 q).trans ?_⟩
    exact replay_congr t _ _ (edit_lookup t _ c ok.1) cs q

theorem tryResult : trySlot db = some (!occupied db) := by
  unfold trySlot
  cases occupied db <;> rfl

theorem finished (w : Draft Map) (e : End) : Finished db (finish db w e) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro clear
    rw [tryResult]
    unfold occupied finish
    rw [clear]
    exact ⟨rfl, rfl⟩
  · intro retained
    rw [tryResult]
    refine ⟨?_, ?_, fun ok => retained ok.2.2.2⟩ <;>
      unfold occupied finish <;> cases h : db.leak with
      | clear => exact False.elim (retained h)
      | dependent | openTable => rfl

theorem transition (w : Draft Map) (e : End) : Transition db w e := by
  refine ⟨finished db w e, rfl, fun _ _ _ keep => keep, Readers.opened _ _, ?_, ?_, ?_⟩
  · intro bad start
    have free : (db.invalid || invalidate e) = false := start.2.1
    rw [bad, Bool.or_true] at free
    cases free
  · cases e with
    | cancel why result =>
      cases result with
      | clean => exact ⟨FinishCode.drains _ _, Bool.or_false _⟩
      | ioError => exact ⟨rfl, Bool.or_true _⟩
      | growthError => exact ⟨FinishCode.drains _ _, Bool.or_true _⟩
    | panicDrop => exact ⟨rfl, Bool.or_true _⟩
    | _ => rfl
  · cases e with
    | installed mode failed =>
      have h := Publication.visible _ db.header w.version mode
      cases mode with
      | deferred => exact ⟨h.1, h.2.2.2.2.2.2, rfl, rfl, rfl⟩
      | immediate => exact ⟨h.1, h.2.2.2.2.2.2, rfl, rfl, rfl⟩
    | epilogue system failed =>
      let next := publish db.header w.version .immediate
      have first := Publication.visible _ db.header w.version .immediate
      have last := Publication.visible _ next (extra w.version system) .deferred
      exact ⟨last.1, last.2.2.2.2.2.2.trans first.2.2.2.2.2.2, rfl, rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩

theorem read_after (w : Draft Map) (e : End) (changed : writes e = true) :
    let current := (latest (finish db w e).header).user
    current.root = w.version.user.root ∧ current.data = w.version.user.data := by
  have h := (transition db w e).2.2.2.2.2.2
  cases e with
  | installed mode failed =>
    cases mode <;> dsimp only at h ⊢ <;> rw [h.1] <;> exact ⟨rfl, rfl⟩
  | epilogue system failed =>
    dsimp only at h ⊢
    rw [h.1]
    exact ⟨rfl, rfl⟩
  | _ => cases changed

theorem batch (t : Table Map) (cs : List (Change Map))
    (ok : WellFormed t (latest db.header).user.data cs) : Batch t db cs := by
  let ⟨idEq, dataEq⟩ := build_law t (start db) cs ok
  unfold Batch
  intro w state old
  refine ⟨idEq, dataEq, Readers.opened _ _, fun _ => FlushCode.linked _ _, ?_⟩
  intro root pages e flushed next now
  refine ⟨fun _ _ _ keep => keep, ?_⟩
  split
  · rename_i visible
    have shown := read_after state flushed e visible
    exact ⟨shown.1, fun q =>
      (congrArg (fun m => t.lookup m q) shown.2).trans (dataEq q)⟩
  · rename_i invisible
    cases e <;> first | rfl | exact False.elim (invisible rfl)

theorem law : Law := by
  intro M d
  refine ⟨draft d, memory d, opened d, ?_,
    fun w hw => ⟨busy d hw, private_state d hw⟩, transition d, batch d⟩
  intro issued
  cases issued <;> exact ⟨rfl, rfl⟩

end MVCC.Writers
