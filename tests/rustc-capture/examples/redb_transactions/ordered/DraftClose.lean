-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCarry

namespace MVCC.DraftPages
open Reclaim Isolation PublicMap TreeStorage FinalRoots
open GuardOps (State)
open StagedEdits (current)
open OrderedTrees (Directory)

variable {f : File} {x : State} {s : ServiceOps.State} {w : Draft Rows}
  {r source : Root} {h j : Work} {slot : Option Root} {a t : MemoryOps.State}

theorem hash (fromRoot : From f source h r) (dir : Directory f h.disk.arena.store r)
    (run : Forward f source h j) (ops : ChecksumWrites.Run f h a j) :
    From f source j r := by
  obtain ⟨n, v, held⟩ := dir
  exact fromRoot.same run held ((ChecksumWrites.law _ _ _ _ ops).2 _ _ _ held)

theorem stamp (fromRoot : From f source j r) (dir : Directory f j.disk.arena.store r)
    (sum : BitVec 128) : From f source j (finish r sum) := by
  obtain ⟨n, v, held⟩ := dir
  have new := (FinalRoots.law f _ _ _ _ held sum).2.1
  exact fromRoot.same ⟨fun _ h => h, .refl _ _ _⟩ held new

theorem update (events : TableEvents.Law) (ready : PublicDriver.Ready f x s)
    (paths : Tracked f x) (live : x.active w)
    (op : WriteDirectory.UpdateRoot f x w s r slot j t) :
    Saved f x r slot j := by
  have writer := ready.valid.writer w live
  obtain ⟨dir, data⟩ := paths w live
  cases op with
  | skip same =>
    refine ⟨dir, ?_⟩
    unfold current Api.effective at data
    cases same with
    | inl absent => rw [absent] at data; exact data
    | inr eq =>
      rw [eq] at data
      cases found : (api f).resolve x.store w.version.user.root <;>
        rw [found] at data <;> exact data
  | @insert staged i e result v _ _ sum pending check call _ _ apart =>
    have ok := ready.valid.sound
    have link := (ready.service writer.issued.2.2.2.2).aligned.memory
    have hashed := ChecksumWrites.law _ _ _ _ check
    have earlier := hashed.1.actions ok link
    have effect := earlier.1.effect ok
    have installed := events _ _ _ _ _ _ _ _ _ _ _ effect.1 earlier.2 call
    have edited := (installed.actions.actions effect.1 earlier.2).1
    have start := advance ok writer.source earlier.1
    have source := writer.source.steps (PublicMap.laws f) effect
    have last := advance effect.1 source edited
    have beginning := hash dir (ready.roots.draft w live) start check
    refine ⟨beginning.edited last installed, ?_⟩
    have view := writer.tree.2
    unfold current Api.effective at data
    rw [Api.effective, pending] at view
    rw [pending] at data
    obtain ⟨n, tree, old, _⟩ := view
    have first : From f x.source.root i staged := From.same data start old (hashed.2 _ _ _ old)
    have frame := PageLineage.preserve call.memory _ _ apart
    have held := kept (hashed.2 _ _ _ old) frame
    exact stamp (first.kept last ⟨_, _, held⟩ frame) ⟨_, _, held⟩ sum

theorem closed (events : TableEvents.Law) (ready : PublicDriver.Ready f x s)
    (paths : Tracked f x) {recorded}
    (call : WriteDirectory.Call f x w s r slot j t recorded) : Saved f x r slot j := by
  cases call with
  | close sum live _ op check _ _ =>
    have writer := ready.valid.writer w live
    have ok := ready.valid.sound
    have link := (ready.service writer.issued.2.2.2.2).aligned.memory
    have done := WriteDirectory.update events ready.valid ready.service
      (ready.roots.draft _ live) live op
    obtain ⟨dir, data⟩ := update events ready paths live op
    obtain ⟨ops, linked⟩ := done.actions.actions ok link
    have e := ops.effect ok
    have next := writer.source.steps (PublicMap.laws f) e
    have hashPass := ChecksumWrites.law _ _ _ _ check
    have run := advance e.1 next (hashPass.1.actions e.1 linked).1
    obtain ⟨n, v, held⟩ := done.shape
    obtain ⟨level, tree, before, _⟩ := done.tree
    have now := hashPass.2 _ _ _ held
    exact ⟨stamp (dir.same run held now) ⟨_, _, now⟩ sum,
      data.same run before (hashPass.2 _ _ _ before)⟩

end MVCC.DraftPages
