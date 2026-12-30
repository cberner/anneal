-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteDirectoryClient
import StagedEditsProof
import FinalRootsProof

namespace MVCC.WriteDirectory
open Reclaim Isolation PublicMap FinalRoots TreeStorage
open GuardOps (State)
open OrderedTrees (Directory)

variable {f : File} {x : State} {w : Draft Rows} {s : ServiceOps.State}
  {h i j : Work} {r : Root} {slot : Option Root} {t : MemoryOps.State}

theorem seq {c a b d} (first : MemoryOps.Run c h a i b)
    (last : MemoryOps.Run c i b j d) : MemoryOps.Run c h a j d := by
  induction last with
  | nil => exact first
  | step _ op ih => exact .step ih op
  | disable _ ih => exact .disable ih

theorem skip (writer : Writing (api f) x w) (dir : Directory f x.store w.version.user.root)
    (same : w.pending = none ∨ w.pending = (api f).resolve x.store w.version.user.root) :
    Done f x w s w.version.user.root
      ((api f).resolve x.store w.version.user.root) x.work s.alloc := by
  have data := writer.tree.2
  refine ⟨.nil, dir, ?_, rfl, ?_⟩
  · cases stage : w.pending with
    | none => rfl
    | some r =>
      rw [stage] at same
      exact ⟨r, (same.resolve_left (fun e => by cases e)).symm, rfl⟩
  · rw [Api.effective] at data
    cases same with
    | inl absent => rw [absent] at data; exact data
    | inr equal =>
      rw [equal] at data
      cases binding : (api f).resolve x.store w.version.user.root <;>
        rw [binding] at data <;> exact data

theorem update (events : TableEvents.Law) (ok : Valid (api f) x)
    (service : NativeDispatch.Usable (api f) x s) (dir : Directory f x.store w.version.user.root)
    (active : x.active w) (step : UpdateRoot f x w s r slot j t) : Done f x w s r slot j t := by
  have writer := ok.writer w active
  cases step with
  | skip same => exact skip writer dir same
  | @insert staged i e result v _ _ sum pending hash call name slot apart =>
    have link := (service writer.issued.2.2.2.2).aligned.memory
    have hashed := ChecksumWrites.law _ _ _ _ hash
    have fresh := hashed.1.actions ok.sound link
    have effect := events _ _ _ _ _ _ _ _ _ _ _
      (fresh.1.effect ok.sound).1 fresh.2 call
    obtain ⟨n, view, top, _⟩ := effect.output
    have before := writer.tree.2
    rw [Api.effective, pending] at before
    obtain ⟨level, data, old, rows⟩ := before
    have keptData := kept (hashed.2 _ _ _ old) (PageLineage.preserve call.memory _ _ apart)
    have finalized := FinalRoots.law f _ staged _ _ keptData sum
    refine ⟨seq hashed.1 effect.actions, ⟨n, view, top⟩, ?_, ?_,
      ⟨level, data, finalized.2.1, rows⟩⟩
    · rw [pending]
      exact ⟨_, rfl, finalized.1⟩
    · have newSlot := (effect.directory name).2
      rw [slot] at newSlot
      exact newSlot.trans finalized.2.2.1

theorem finalize (done : Done f x w s r slot i t) (hash : ChecksumWrites.Run f i t j)
    (sum : BitVec 128) : Done f x w s (finish r sum) slot j t := by
  obtain ⟨n, dir, source⟩ := done.shape
  obtain ⟨h, data, held, rows⟩ := done.tree
  have refresh := ChecksumWrites.law _ _ _ _ hash
  have now := refresh.2 _ _ _ source
  have root := FinalRoots.law f _ _ _ _ now sum
  have same : (api f).resolve j.disk.arena.store r = (api f).resolve i.disk.arena.store r :=
    ((DirectoryMap.law f.format f.extra f.name _ _).1 _ _ now).2.trans
      ((DirectoryMap.law f.format f.extra f.name _ _).1 _ _ source).2.symm
  exact ⟨seq done.actions refresh.1, ⟨n, dir, root.2.1⟩, done.same,
    root.2.2.2.trans (same.trans done.found), ⟨h, data, refresh.2 _ _ _ held, rows⟩⟩

theorem law (events : TableEvents.Law) : Law := by
  intro f x w s r slot j t recorded ok service dir call
  cases call with
  | close sum live closed write hash result order =>
    have done := finalize (update events ok service dir live write) hash sum
    exact ⟨done.shape, live, closed, done.actions, ⟨_, result, order⟩, done.same,
      done.found, done.tree⟩

end MVCC.WriteDirectory
