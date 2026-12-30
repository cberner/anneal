-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceWrites
import SpliceProofs

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

-- A redirect can skip the write when both number and checksum match.
-- Record the resulting child array even on this no-write path.
def Applied (e : Directory) (a : Frame) (xs : List Arm) :=
  match (a.routeAt xs).2 with
  | some (x, _) =>
    e ((a.redir x).returned a.own) =
      some (Node.branch (a.p.a.ps.set a.p.i x.p) a.p.a.ks)
  | none => Visible e (a.rebuild xs).writes

def Published (e : Directory) : List Frame → List Arm → Prop
  | [], _ => True
  | a :: fs, xs =>
    Applied e a xs ∧ Published e fs (a.action xs).nodes

variable {c : Config} {d e : Directory} {s : Store} {a : Frame}
  {xs : List Arm} {gone ps : List Page} {ts : List Request}

theorem appliedAt (pages : PageLog.Law) (live : a.p.Live d s)
    (ok : Repack.Compact a.p.c xs) (fits : a.Fits d xs)
    (reserved : Held d (gone ++ a.p.parent :: ps))
    (distinct : (gone ++ a.p.parent :: ps).Nodup)
    (later : Keeps (final d (a.action xs).writes) e ts
      (gone ++ (a.action xs).releases ++ ps)) :
    Applied e a xs := by
  unfold Applied
  unfold Frame.action at later
  unfold Frame.Fits at fits
  cases eq : (a.routeAt xs).2 with
  | none =>
    rw [eq] at fits later
    have all : Held d (gone ++ [a.p.parent] ++ ps) := by
      rw [List.append_assoc]
      exact reserved
    exact ((branchesFresh fits).publish all later).2
  | some pair =>
    obtain ⟨x, k⟩ := pair
    rw [eq] at fits later
    have access := Repair.reads (Repair.valid pages live)
    let ⟨support, free, base, entry, saved, index, _⟩ := live
    let r := a.redir x
    let ⟨_, _, _, _, swap⟩ := Redirect.law pages r d s support free base
      entry saved (access.1 a.p.i index).1 (ok.1.sound _ (carry eq).1).1
    have written := (swap a.own a.copy.buf fits).2.1
    apply (later _ _ written _).2
    change r.returned a.own ∉
      gone ++ (if r.copied a.own then [a.p.parent] else []) ++ ps
    unfold Redirect.returned
    cases copy : r.copied a.own with
    | true =>
      rw [List.append_assoc]
      exact avoid (fits copy).1 reserved
    | false =>
      have dis := (List.sublist_append_right _ _).nodup distinct
      intro m
      cases List.mem_append.mp m with
      | inl used =>
        rw [ite_eq_right (by decide), List.append_nil] at used
        exact notYet distinct used
      | inr used => exact (List.nodup_cons.mp dis).1 used

theorem sweep {fs path : List Frame} {i : Nat}
    (pages : PageLog.Law) (level : Level.Law)
    (old : Open c d s fs) (distinct : (gone ++ visited fs).Nodup)
    (compact : Repack.Compact c xs) (space : Funded fs xs d)
    (held : Held d gone)
    (later : Keeps (final d (ascendPath path fs i xs).writes) e ts
      (gone ++ (ascendPath path fs i xs).releases)) :
    Keeps d e ((ascendPath path fs i xs).writes ++ ts)
      (gone ++ visited fs) ∧ Published e fs xs := by
  induction fs generalizing gone xs d s i with
  | nil => exact ⟨later, trivial⟩
  | cons a fs ih =>
    let ⟨config, live⟩ := old a (.head _)
    subst c
    let t := a.action xs
    have uniq : (gone ++ a.p.parent :: visited fs).Nodup := distinct
    have rest := (List.sublist_append_right _ _).nodup uniq
    let ⟨_, _, after, checked, shield⟩ :=
      applied pages level live compact space.1
    obtain ⟨db, step⟩ := next checked
    have tail := forward (fun b m => old b (.tail _ m))
      (List.nodup_cons.mp rest).1 step shield
    have unique : (gone ++ t.releases ++ visited fs).Nodup := by
      rw [List.append_assoc]
      exact ((List.Sublist.refl gone).append
        (shield.1.append (List.Sublist.refl _))).nodup uniq
    have saved := retained held live.2.2.2.1 (notYet uniq) shield
    rw [ascendPath] at later ⊢
    dsimp only at later ⊢
    rw [finalApp, ← List.append_assoc] at later
    let ⟨kept, written⟩ := ih (i := i + 1) tail unique after space.2 saved later
    have all : Held d (gone ++ visited (a :: fs)) := by
      intro p m
      exact (List.mem_append.mp m).elim (held p) (older old)
    refine ⟨?_, appliedAt pages live compact space.1 all uniq kept, written⟩
    intro p n loc off
    have first := shield.2 _ _ loc (fun m =>
      False.elim (off (List.mem_append.mpr (.inr
        (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton m)))))))
    have unseen : p ∉ gone ++ t.releases ++ visited fs := by
      rw [List.append_assoc]
      exact fun m => off (((List.Sublist.refl gone).append
        (shield.1.append (List.Sublist.refl _))).subset m)
    let ⟨nextWrites, found⟩ := kept p n ((preserved first).trans loc) unseen
    rw [List.append_assoc]
    exact ⟨untouched first nextWrites, found⟩

theorem published {b : Batch} (pages : PageLog.Law) (level : Level.Law)
    (packing : Packing.ReplacementLaw) (input : b.Inputs d s)
    (supplied : b.SupplyFits d) :
    let db := final d b.log
    Cascade.Protect d b.log (b.removed ++ visited b.below) ∧
    Visible db b.requests ∧ Published db b.below b.made ∧
    Visible db b.crown.writes := by
  intro db
  let ⟨grant, budget, upper⟩ := supplied
  let ⟨_, live, leaves⟩ := compact packing input grant
  obtain ⟨store, ready⟩ := next leaves
  have old := beforePath input grant ready
  have initial := persisted (original input)
    (fun _ _ loc => freshLeaves loc grant)
  have unique := (List.sublist_append_right _ _).nodup input.distinct
  let ⟨_, _, _, shield⟩ := walkAt (fs := b.below) (i := 0) pages level
    input.supported ready.2.2.2 ready.2.2.1 old unique live budget
  have held := pending input old initial shield
  have last : Keeps (final (final (final d b.requests) b.spine.writes)
      b.crown.writes) db (b.releases.map retire) b.releases := by
    unfold db Batch.log
    rw [finalApp, finalApp, finalApp]
    exact releases _ _
  let ⟨spine, crown⟩ := (crownFresh upper).publish held last
  let ⟨prior, wrote⟩ := sweep (path := b.below) (i := 0) pages level old
    input.distinct live budget initial spine
  have all : Held d (b.removed ++ visited b.below) := by
    intro p m
    exact (List.mem_append.mp m).elim (original input p) (older input.openPath)
  let ⟨kept, built⟩ := (leavesFresh grant).publish all prior
  exact ⟨fun p n loc off => (kept p n loc off).1, built, wrote, crown⟩

end TreeEdit.Flush
