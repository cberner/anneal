-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplicePacked
import SpliceWalk

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {p q : Page} {node : Node} {xs : List Arm}
  {x : Arm} {n i : Nat} {gs : Supply} {rs : List Request} {gone : List Page}
  {a : Frame} {sep : Packing.Separator}

-- Every candidate root is present in the current directory. None
-- belongs to the list that will be retired after installing the root.
def Anchored (d : Directory) (xs : List Arm) (gone : List Page) :=
  ∀ x, x ∈ xs → (∃ node, d x.p = some node) ∧ x.p ∉ gone

theorem avoid (fresh : Fresh d p) (held : Held d gone) : p ∉ gone := by
  intro m
  obtain ⟨node, found⟩ := held p m
  exact different fresh found rfl

theorem persisted (held : Held d gone)
    (no : ∀ p node, d p = some node → Untouched rs p) :
    Held (final d rs) gone := by
  intro p m
  obtain ⟨node, found⟩ := held p m
  exact ⟨node, (preserved (no _ _ found)).trans found⟩

theorem onePage {r : Request} {value : Node}
    (created : expected r.op = some value) (fresh : Fresh d r.target)
    (held : Held d gone) (kept : ∀ p node, PageLog.advance d r p = some node →
      Untouched rs p) (eq : x.p = r.target)
    (tail : Held (PageLog.advance d r) gone →
      Anchored (final (PageLog.advance d r) rs) xs gone) :
    Anchored (final d (r :: rs)) (x :: xs) gone := by
  have first : PageLog.advance d r r.target = some value :=
    (here _ _ _).trans created
  have later : Held (PageLog.advance d r) gone := by
    intro q m
    obtain ⟨node, found⟩ := held q m
    exact ⟨node, (away _ _ (different fresh found)).trans found⟩
  intro a m
  cases m with
  | head =>
    rw [eq]
    exact ⟨⟨value, (preserved (kept _ _ first)).trans first⟩, avoid fresh held⟩
  | tail _ more => exact tail later _ more

theorem anchoredLeaves {groups : List (List Entry)} (held : Held d gone)
    (fits : Packing.Grants c gs d i groups) :
    Anchored (final d (Packing.writes gs i groups))
      ((Packing.stamps sep gs i groups).map stem) gone := by
  induction groups generalizing d i with
  | nil => exact fun _ h => nomatch h
  | cons xs tail ih =>
    rw [Packing.writes, Packing.stamps, List.map_cons]
    apply onePage rfl fits.1.1.1 held (fun _ _ h => freshLeaves h fits.2) rfl
    intro later
    exact ih later fits.2

theorem anchoredBranches {groups : List (List Arm)} (held : Held d gone)
    (fits : Level.Grants c gs d i groups) :
    Anchored (final d (Level.writes gs i groups)) (Level.promote gs i groups) gone := by
  induction groups generalizing d i with
  | nil => exact fun _ h => nomatch h
  | cons xs tail ih =>
    rw [Level.writes, Level.promote]
    apply onePage rfl fits.1.1 held (fun _ _ h => freshSteps h fits.2.2) rfl
    intro later
    exact ih later fits.2.2

theorem topAlive {place : Supplies}
    (held : Held d gone) (live : Anchored d xs gone) (space : Space c place n xs d) :
    let stage := climb c place n xs
    Anchored (final d stage.writes) stage.nodes gone := by
  induction n generalizing xs d with
  | zero => exact live
  | succ n ih =>
    rw [climb]
    by_cases more : 1 < xs.length
    · rw [ite_eq_left more]
      dsimp only
      rw [finalApp]
      let ⟨grants, later⟩ := space more
      exact ih (persisted held (fun _ _ h => freshSteps h grants))
        (anchoredBranches held grants) later
    · rw [ite_eq_right more]
      exact live

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {p q : Page} {node : Node} {xs : List Arm}
  {gone : List Page} {a : Frame} {k : Option Bytes} {b : Batch}

theorem heldMore (held : Held d gone) (found : d p = some node) :
    Held d (gone ++ [p]) := by
  intro q m
  cases List.mem_append.mp m with
  | inl h => exact held _ h
  | inr h =>
    cases List.eq_of_mem_singleton h
    exact ⟨node, found⟩

theorem active (r : Redirect) (own : Bool) (buf : Bytes)
    (held : Held d gone) (found : d r.a.p = some node) (ne : r.a.p ∉ gone)
    (fits : r.copied own = true →
      Storage r.a.c d r.q buf (BranchBuild.size r.a.c.keyWidth r.a.ks)) :
    Anchored (final d (r.requests own buf)) [⟨r.returned own, stale, k⟩]
      (gone ++ if r.copied own then [r.a.p] else []) := by
  intro b m
  cases List.eq_of_mem_singleton m
  unfold Redirect.returned Redirect.requests Redirect.copied
  cases skip : r.same with
  | true =>
    have stop : (if !true && !own then [r.a.p] else []) = [] := rfl
    rw [stop, List.append_nil]
    exact ⟨⟨node, found⟩, ne⟩
  | false =>
    cases own with
    | true =>
      have stop : (if !false && !true then [r.a.p] else []) = [] := rfl
      rw [stop, List.append_nil]
      exact ⟨⟨_, here _ _ _⟩, ne⟩
    | false =>
      have grant := fits (by rw [Redirect.copied, skip]; rfl)
      exact ⟨⟨_, here _ _ _⟩, avoid grant.1 (heldMore held found)⟩

theorem alive (held : Held d gone) (entry : d a.p.parent = some node)
    (ne : a.p.parent ∉ gone) (fits : a.Fits d xs) :
    Anchored (final d (a.action xs).writes) (a.action xs).nodes
      (gone ++ (a.action xs).releases) := by
  unfold Frame.action
  unfold Frame.Fits at fits
  cases h : (a.routeAt xs).2 with
  | none =>
    rw [h] at fits
    exact anchoredBranches (heldMore held entry) fits
  | some pair =>
    rw [h] at fits
    exact active (a.redir pair.1) a.own a.copy.buf held entry ne fits

theorem retained {t : Change} (held : Held d gone) (entry : d p = some node)
    (ne : p ∉ gone) (protect : Protect d [p] t) :
    Held (final d t.writes) (gone ++ t.releases) := by
  intro q m
  have h : (∃ node, d q = some node) ∧ (q ∈ [p] → q ∈ t.releases) := by
    cases List.mem_append.mp m with
    | inl h =>
      refine ⟨held _ h, fun mem => False.elim ?_⟩
      exact ne ((List.eq_of_mem_singleton mem) ▸ h)
    | inr h =>
      cases List.eq_of_mem_singleton (protect.1.subset h)
      exact ⟨⟨node, entry⟩, fun _ => h⟩
  let ⟨⟨v, found⟩, yes⟩ := h
  exact ⟨v, (preserved (protect.2 _ _ found yes)).trans found⟩

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {xs : List Arm}
  {i : Nat} {ps : List Page} {rest : List Event} {old : Data} {gone : List Page}
  {a : Frame} {as_ fs : List Frame} {b : Batch}

theorem notYet (fresh : (gone ++ p :: ps).Nodup) : p ∉ gone := by
  induction gone with
  | nil => exact fun m => nomatch m
  | cons q gone ih =>
    let ⟨absent, remaining⟩ := List.nodup_cons.mp fresh
    intro m
    cases m with
    | head => exact absent (List.mem_append.mpr (.inr (.head _)))
    | tail _ m => exact ih remaining m

theorem afterWalk (pages : PageLog.Law) (level : Level.Law)
    (h : Open c d s as_) (distinct : (gone ++ visited as_).Nodup)
    (compact : Compact c xs) (funded : Funded as_ xs d)
    (held : Held d gone) (anchor : Anchored d xs gone) :
    let t := ascendPath fs as_ i xs
    Anchored (final d t.writes) t.nodes (gone ++ t.releases) := by
  induction as_ generalizing d s gone xs i with
  | nil =>
    change Anchored d xs (gone ++ [])
    rw [List.append_nil]
    exact anchor
  | cons a more ih =>
    let ⟨config, live⟩ := h a (.head _)
    subst c
    have found := live.2.2.2.1
    have uniq : (gone ++ a.p.parent :: visited more).Nodup := distinct
    have past := notYet uniq
    have rest : (a.p.parent :: visited more).Nodup :=
      (List.sublist_append_right _ _).nodup uniq
    let ⟨_, _, after, checked, shield⟩ := applied pages level live compact funded.1
    obtain ⟨db, step⟩ := next checked
    have old := forward (fun b m => h b (.tail _ m)) (List.nodup_cons.mp rest).1 step shield
    have unique : (gone ++ (a.action xs).releases ++ visited more).Nodup := by
      rw [List.append_assoc]
      exact ((List.Sublist.refl gone).append
        (shield.1.append (List.Sublist.refl _))).nodup uniq
    have saved := retained held found past shield
    have input := alive held found past funded.1
    have legal := ih (i := i+1) old unique after funded.2 saved input
    dsimp only at legal
    rw [List.append_assoc] at legal
    rw [ascendPath]
    dsimp only
    rw [finalApp]
    exact legal

theorem notReleased (h : p ∉ gone) : Untouched (gone.map retire) p := by
  intro r m
  obtain ⟨q, inside, rfl⟩ := Level.origin m
  intro eq
  have same : p = q := eq
  exact h (same.symm ▸ inside)

end TreeFlow.SpliceRun
