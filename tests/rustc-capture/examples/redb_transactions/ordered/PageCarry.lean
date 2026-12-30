-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftPagesClient
import PublicDriverProof

namespace MVCC.DraftPages
open PublicMap Reclaim Isolation
open GuardOps (State)
open TreeStorage (Holds children)
open OrderedTrees (Directory)

variable {f : File} {x : State} {source r u : Root} {h i j : Work}
  {p now id : Nat} {cfg : Config} {n : Nat} {v : Option Spec.View}

-- An extent that was private cannot become a committed extent during
-- staging. It can disappear and later be reissued at the same number.
def PrivateAt (h : Work) (p : Nat) :=
  Live h.disk.arena.store p → p ∈ h.ledger.members

theorem retain (ok : Sound cfg now id h) (op : Action cfg none h j)
    (own : PrivateAt h p) : PrivateAt j p := by
  intro live
  cases op with
  | issue q bytes pool grant size =>
    cases Nat.decEq p q with
    | isTrue eq => subst p; exact .head _
    | isFalse ne =>
      apply List.Mem.tail
      apply own
      obtain ⟨raw, hit⟩ := live
      exact ⟨raw, (Pages.away _ _ ne).symm.trans hit⟩
  | write q bytes test len =>
    cases Nat.decEq p q with
    | isTrue eq => subst p; exact ok.owned test
    | isFalse ne =>
      apply own
      obtain ⟨raw, hit⟩ := live
      exact ⟨raw, (Pages.away _ _ ne).symm.trans hit⟩
  | free q test =>
    obtain ⟨raw, hit⟩ := live
    cases Nat.decEq p q with
    | isTrue eq =>
      subst p
      have bad := (Pages.atPut h.disk.arena.store q none).symm.trans hit
      cases bad
    | isFalse ne =>
      exact (remove_iff _).mpr ⟨own ⟨raw, (Pages.away _ _ ne).symm.trans hit⟩, ne⟩
  | defer => exact own live
  | transfer _ _ _ allowed => cases allowed

structure Forward (f : File) (source : Root) (h j : Work) : Prop where
  privatePages : ∀ p, PrivateAt h p → PrivateAt j p
  sourceFrame : Frame (api f).config.links (seed source)
    h.disk.arena.store j.disk.arena.store

theorem advance (ok : Sound (api f).config now id h)
    {a : Snapshot Rows} (image : Backed (api f) h.disk a)
    (ops : Actions (api f).config none h j) : Forward f a.root h j := by
  refine ⟨?_, ((ops.effect ok).2.2 _ True.intro image.image).2.2.2.1⟩
  intro p own
  induction ops with
  | nil => exact own
  | snoc run last ih => exact retain (run.effect ok).1 last ih

theorem On.live (dir : Directory f h.disk.arena.store r) (path : On f h r p) :
    Live h.disk.arena.store p := by
  obtain ⟨level, tree, held⟩ := dir
  obtain ⟨page, mem, rfl⟩ := ((PageScope.law _ _ _ _ _ held).2.2.2.2 _).mp path
  cases tree with
  | none => cases mem
  | some t =>
    rw [PageScope.list] at mem
    exact (TreeStorage.reached held page mem).2.1

theorem From.step (start : From f source h r) (run : Forward f source h j)
    (out : Directory f j.disk.arena.store u)
    (ancestry : ∀ p, On f j u p → p ∈ j.ledger.members ∨ On f h r p) :
    From f source j u := by
  intro p live
  cases ancestry p live with
  | inl allocated => exact .inl allocated
  | inr kept =>
    cases start p kept with
    | inl own => exact .inl (run.privatePages _ (fun _ => own) (On.live out live))
    | inr old => exact .inr (run.sourceFrame.forward old)

theorem From.kept (start : From f source h r) (run : Forward f source h j)
    (out : Directory f j.disk.arena.store r)
    (frame : Frame (children f.format) (seed r) h.disk.arena.store j.disk.arena.store) :
    From f source j r :=
  start.step run out (fun _ hit => .inr (frame.back hit))

theorem From.same (start : From f source h r) (run : Forward f source h j)
    (old : Holds f.format h.disk.arena.store r n v)
    (new : Holds f.format j.disk.arena.store u n v) :
    From f source j u := by
  apply start.step run ⟨n, v, new⟩
  intro p reach
  exact .inr (((PageScope.law _ _ _ _ _ old).2.2.2.2 _).mpr
    (((PageScope.law _ _ _ _ _ new).2.2.2.2 _).mp reach))

theorem From.edited {b c e result log} (start : From f source h r)
    (run : Forward f source h j) (installed : TableEvents.Installed f h b r e result log j c) :
    From f source j result.table := by
  obtain ⟨n, v, held, _⟩ := installed.output
  exact start.step run ⟨_, _, held⟩ (fun p live => (installed.lineage p live).imp_right And.left)

theorem initial (f : File) (h : Work) (root : Root) :
    Paths f root h root (((api f).resolve h.disk.arena.store root).getD none) := by
  refine ⟨?_, fun _ hit => .inr (DirectoryMap.downstream hit)⟩
  intro p path
  obtain ⟨role, visit⟩ := path
  refine .inr ⟨role, ?_⟩
  induction visit with
  | root entry => exact .root entry
  | child _ read edge ih => exact .child ih read (.inl edge)

end MVCC.DraftPages
