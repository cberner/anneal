-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterTree
import SharedSegment
import Init.Data.List.Sublist

namespace WriterSegment
open WriterTree Trusted.MirSemantics

-- A local write promotes an unconflicted reservation to unique. A local
-- read preserves either writable permission, even with a protector.
private theorem local_writer (t : Nat) (loc : MiriLocState)
    (k : MiriAccessKind) (isProt : Bool) (valid : Writable loc.perm) :
    ∃ next, miriPerformLocAccess t loc k .localAccess isProt = .ok next ∧
      Writable next.perm := by
  unfold miriPerformLocAccess
  dsimp only
  cases valid with
  | inl unique =>
    rw [unique]
    cases k <;> cases isProt <;> cases loc.accessed <;> exact ⟨_, rfl, .inl rfl⟩
  | inr reserved =>
    rw [reserved]
    cases k with
    | read => cases isProt <;> cases loc.accessed <;> exact ⟨_, rfl, .inr rfl⟩
    | write => cases isProt <;> cases loc.accessed <;> exact ⟨_, rfl, .inl rfl⟩

-- Unprotected foreign tags include inactive tags with arbitrary permissions
-- and live readers whose frozen permission must survive reads.
private theorem unprotected_foreign (t : Nat) (loc : MiriLocState)
    (k : MiriAccessKind) :
    ∃ next, miriPerformLocAccess t loc k .foreignAccess false = .ok next ∧
      (k = .read → loc.perm = .frozen → next.perm = .frozen) := by
  unfold miriPerformLocAccess
  dsimp only
  cases k <;> cases loc.perm <;> refine ⟨_, rfl, ?_⟩ <;>
    intro read frozen <;> cases read <;> cases frozen <;> rfl

private theorem access_location {p : Path} {tree : List MiriTopoNode}
    {prot : List Nat} {t : Nat} {k : MiriAccessKind} {rel : MiriRelatedness}
    (shape : Shape p tree) (safe : Safe p prot)
    (allowed : Allowed p k ⟨t, rel⟩) (readOnly : p.reader t → k = .read)
    (loc : MiriLocState) (writable : p.writer t → Writable loc.perm)
    (frozen : p.reader t → loc.perm = .frozen) :
    ∃ next, miriPerformLocAccess t loc k rel (miriNatListMem t prot) =
        .ok next ∧
      (p.writer t → Writable next.perm) ∧
      (p.reader t → next.perm = .frozen) := by
  -- Local events visit live tags. A protector also implies liveness, so
  -- every protected foreign tag must be a reader.
  have cover : p.live t ∨ rel = .foreignAccess ∧
      miriNatListMem t prot = false := by
    cases rel with
    | localAccess => exact .inl (allowed.2.1 rfl).1
    | foreignAccess =>
      cases h : miriNatListMem t prot with
      | true => exact .inl (safe t allowed.1 h)
      | false => exact .inr ⟨rfl, rfl⟩
  cases cover with
  | inr foreign =>
    let ⟨next, done, keep⟩ := unprotected_foreign t loc k
    rw [foreign.1, foreign.2]
    exact ⟨next, done, fun w => False.elim (allowed.2.2 foreign.1 w),
      fun r => keep (readOnly r) (frozen r)⟩
  | inl live =>
    cases live with
    | inl writer =>
      have related : rel = .localAccess := by
        cases rel with
        | localAccess => rfl
        | foreignAccess => exact False.elim (allowed.2.2 rfl writer)
      let ⟨next, done, keep⟩ :=
        local_writer t loc k (miriNatListMem t prot) (writable writer)
      rw [related]
      exact ⟨next, done, fun _ => keep,
        fun r => False.elim (shape.separate t writer r)⟩
    | inr reader =>
      unfold miriPerformLocAccess
      dsimp only
      rw [readOnly reader, frozen reader]
      cases rel <;> cases miriNatListMem t prot <;> cases loc.accessed <;>
        exact ⟨_, rfl, fun w => False.elim (shape.separate t w reader),
          fun _ => rfl⟩

private theorem access_entry {p : Path} {tree : List MiriTopoNode}
    {prot : List Nat} {k : MiriAccessKind} {xs : List MiriTagEntry}
    (shape : Shape p tree) (safe : Safe p prot)
    (readOnly : ∀ u, p.reader u → k = .read)
    (entries : Entries p xs) (ev : MiriTraversalEvent)
    (allowed : Allowed p k ev) :
    ∃ e next, miriFindTagEntry? ev.tag xs = some e ∧
      miriPerformLocAccess ev.tag e.loc k ev.rel (miriNatListMem ev.tag prot) =
        .ok next ∧
      Entries p (miriUpsertTagEntry ⟨ev.tag, next⟩ xs) := by
  let ⟨e, found, writable, frozen⟩ := entries ev.tag allowed.1
  let ⟨next, done, write, read⟩ :=
    access_location (t := ev.tag) (rel := ev.rel) shape safe allowed
      (readOnly ev.tag) e.loc writable frozen
  refine ⟨e, next, found, done, ?_⟩
  intro u hu
  rw [SharedSegment.find_upsert]
  dsimp only
  cases hit : Nat.beq ev.tag u with
  | false => exact entries u hu
  | true =>
    have same := Nat.eq_of_beq_eq_true hit
    subst u
    exact ⟨_, rfl, write, read⟩

private theorem access_events {p : Path} {tree : List MiriTopoNode}
    {prot : List Nat} {k : MiriAccessKind} {seg : MiriSegment}
    (shape : Shape p tree) (safe : Safe p prot)
    (readOnly : ∀ u, p.reader u → k = .read)
    (entries : Entries p seg.entries) (es : List MiriTraversalEvent)
    (allowed : ∀ ev, ev ∈ es → Allowed p k ev) :
    ∃ next, miriProcessSegmentEvents prot k seg es = .ok next ∧
      next.offset = seg.offset ∧ next.size = seg.size ∧
      Entries p next.entries := by
  induction es generalizing seg with
  | nil => exact ⟨seg, rfl, rfl, rfl, entries⟩
  | cons ev es ih =>
    let ⟨e, loc, found, step, updated⟩ :=
      access_entry shape safe readOnly entries ev (allowed ev (.head _))
    let after := { seg with
      entries := miriUpsertTagEntry ⟨ev.tag, loc⟩ seg.entries }
    let ⟨next, done, offset, size, ok⟩ :=
      ih (seg := after) updated (fun x mem => allowed x (.tail _ mem))
    refine ⟨next, ?_, offset, size, ok⟩
    unfold miriProcessSegmentEvents
    simp only [List.foldl_cons, found, step]
    exact done

theorem segment (events : WriterTree.EventLaw) : WriterTree.SegmentLaw := by
  intro p tree shape t k mode access prot safe seg entries
  have live : p.live t := by
    cases access.start with
    | inl active =>
      cases active with
      | inl tip =>
        rw [tip]
        exact .inl shape.tip
      | inr reader => exact .inr reader
    | inr skip => exact .inl skip.2
  have self : Allowed p k ⟨t, .localAccess⟩ :=
    ⟨shape.known t live, fun _ => ⟨live, fun w => (access.write w).1⟩,
      fun h => nomatch h⟩
  have readOnly (u : Nat) (reader : p.reader u) : k = .read := by
    cases k with
    | read => rfl
    | write => exact False.elim ((access.write rfl).2 u reader)
  let ⟨node, present⟩ := shape.nodes.complete t self.1
  let ⟨e, loc, found, step, updated⟩ :=
    access_entry shape safe readOnly entries ⟨t, .localAccess⟩ self
  let after := { seg with entries := miriUpsertTagEntry ⟨t, loc⟩ seg.entries }

  -- The original segment determines which foreign subtrees to skip.
  -- The remaining events see the result of the first access.
  let tail := (miriTraverseSegmentEvents tree seg t k mode).drop 1
  let ⟨next, done, offset, size, ok⟩ :=
    access_events (seg := after) shape safe readOnly updated tail
      (fun ev mem => events p tree shape t k mode access seg ev
        (List.mem_of_mem_drop mem))
  refine ⟨next, ?_, offset, size, ok⟩
  dsimp only [after, tail] at done
  dsimp only at found step
  simp only [miriPerformSegmentAccess, present, found, step, done,
    shape.nodes.roots, Bool.false_eq_true, ite_false]

end WriterSegment
