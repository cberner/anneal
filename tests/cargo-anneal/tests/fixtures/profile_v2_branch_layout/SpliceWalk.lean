-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceRunSpec
import SpliceCommit
import RedirectEffect
import RepackLaw
import CursorLoop

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {node : Node}
  {x : Arm} {i : Nat} {ps : List Page} {a : Frame} {k : Option Bytes}

def Protect (d : Directory) (visited : List Page) (t : Change) :=
  t.releases.Sublist visited ∧
  ∀ p node, d p = some node → (p ∈ visited → p ∈ t.releases) →
    Untouched t.writes p

theorem copySafe (r : Redirect) (own : Bool) {buf : Bytes}
    (fits : r.copied own = true →
      Storage r.a.c d r.q buf (BranchBuild.size r.a.c.keyWidth r.a.ks))
    (found : d q = some node)
    (allow : q ∈ [r.a.p] → q ∈ if r.copied own then [r.a.p] else []) :
    Untouched (r.requests own buf) q := by
  unfold Redirect.requests
  cases skip : r.same with
  | true => exact fun _ m => nomatch m
  | false =>
    cases own with
    | false =>
      have grant := fits (by rw [Redirect.copied, skip]; rfl)
      intro b mem
      cases List.eq_of_mem_singleton mem
      exact different grant.1 found
    | true =>
      intro b mem
      cases List.eq_of_mem_singleton mem
      intro eq
      have inside : q ∈ [r.a.p] := List.mem_singleton.mpr eq
      have no := allow inside
      rw [Redirect.copied, skip] at no
      cases no

theorem directOk (pages : PageLog.Law) (live : a.p.Live d s)
    (safe : Level.Suitable a.p.c x) (carry : k = none ∨ k = x.k)
    (fits : (a.redir x).copied a.own = true →
      Storage a.p.c d a.copy.p a.copy.buf (BranchBuild.size a.p.c.keyWidth a.p.a.ks)) :
    let r := a.redir x
    let t := a.direct x k
    r.Call a.own ∧ Compact a.p.c t.nodes ∧ Verified a.p.c d s t.writes ∧
      Protect d [a.p.parent] t := by
  intro r t
  have access := Repair.reads (Repair.valid pages live)
  let ⟨support, free, base, entry, saved, index, _⟩ := live
  let ⟨_, _, _, call, ok⟩ := Redirect.law pages r d s support free base
    entry saved ((access.1 a.p.i index).1) safe.1
  let ⟨writes, found, _⟩ := ok a.own a.copy.buf fits
  obtain ⟨db, _, _, post, _⟩ := next writes
  have image : PageLog.Valid a.p.c db (r.returned a.own)
      (.branch (r.a.ps.set r.i r.child) r.a.ks) := post _ _ found
  let ⟨_, _, _, _, _, _, ⟨valid, _⟩, _⟩ := image
  have short : t.nodes.length = 1 := rfl
  refine ⟨call a.own, ⟨⟨List.cons_ne_nil _ _, by rw [short]; decide,
    ?_, fun _ m => nomatch m⟩, by rw [short]; decide⟩, writes, ?_,
    fun _ _ present => copySafe r a.own fits present⟩
  · intro u mem
    cases List.eq_of_mem_singleton mem
    refine ⟨valid, ?_⟩
    intro key eq
    change k = some key at eq
    cases carry with
    | inl h => rw [h] at eq; cases eq
    | inr h => exact safe.2 key (h.symm.trans eq)
  · change (if r.copied a.own then [a.p.parent] else []).Sublist [a.p.parent]
    cases r.copied a.own with
    | false => exact List.nil_sublist _
    | true => exact .refl _

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {xs ys : List Arm}
  {x : Arm} {old : Data} {a : Frame} {k : Option Bytes}

theorem carry (eq : (a.routeAt xs).2 = some (x,k)) :
    x ∈ xs ∧ (k = none ∨ k = x.k) := by
  match xs with
  | [] => cases eq
  | y :: z :: ys => cases eq
  | [y] =>
    rw [Frame.routeAt, Frame.decideOne] at eq
    cases h : a.stored with
    | none =>
      rw [h] at eq
      cases eq
      exact ⟨.head _, Or.inr rfl⟩
    | some key =>
      rw [h] at eq
      cases e : y.k with
      | none =>
        rw [e] at eq
        cases eq
        exact ⟨.head _, Or.inl rfl⟩
      | some b =>
        rw [e] at eq
        dsimp only at eq
        cases r : a.routes b key with
        | true =>
          rw [r] at eq
          cases eq
          exact ⟨.head _, Or.inl rfl⟩
        | false => rw [r] at eq; cases eq

theorem applied (pages : PageLog.Law) (level : Level.Law)
    (live : a.p.Live d s) (valid : Compact a.p.c xs) (fits : a.Fits d xs) :
    let t := a.action xs
    a.p.Valid ∧ a.Called xs ∧ Compact a.p.c t.nodes ∧
    Verified a.p.c d s t.writes ∧ Protect d [a.p.parent] t := by
  have old := Repair.valid pages live
  refine ⟨old, ?_⟩
  unfold Frame.action Frame.Called
  unfold Frame.Fits at fits
  cases h : (a.routeAt xs).2 with
  | some pair =>
    cases pair with
    | mk y key =>
      rw [h] at fits
      have choice := carry h
      exact directOk pages live (valid.1.sound _ choice.1) choice.2 fits
  | none =>
    rw [h] at fits
    let ⟨safe, many, _, built⟩ := (Repack.law pages level a.p d s live).2.2 xs valid
    let ⟨rebuild, ⟨send, writes, _⟩, compact⟩ := built a.supply fits
    exact ⟨⟨rebuild, Level.inputs safe many, send⟩, compact, writes, .refl _,
      fun _ _ entry _ => freshSteps entry fits⟩

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {node : Node}
  {xs : List Arm} {rs : List Request} {ps : List Page} {old : Data} {a : Frame}
  {fs : List Frame} {db : Store} {t u : Change}

theorem passed {p : Parent} (h : p.Live d s) (config : p.c = c)
    (step : Step c d s rs db) (same : Untouched rs p.parent) :
    p.Live (final d rs) db := by
  subst c
  let ⟨support, _, _, entry, saved, index, size⟩ := h
  let ⟨store, dir⟩ := unchanged step same
  exact ⟨support, step.2.2.2, step.2.2.1, dir.trans entry, store.trans saved, index, size⟩

theorem older (old : Open c d s fs) (m : p ∈ visited fs) : ∃ node, d p = some node := by
  obtain ⟨a, mem, rfl⟩ := Level.origin m
  exact ⟨_, (old a mem).2.2.2.2.1⟩

theorem member {α β} {xs : List α} {y : α} (f : α → β) (h : y ∈ xs) :
    f y ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem forward (prior : Open c d s fs) (absent : p ∉ visited fs)
    (step : Step c d s t.writes db) (keep : Protect d [p] t) :
    Open c (final d t.writes) db fs := by
  intro a mem
  obtain ⟨config, live⟩ := prior a mem
  have found := live.2.2.2.1
  refine ⟨config, passed live config step (keep.2 _ _ found ?_)⟩
  intro inHead
  have eq : a.p.parent = p := List.eq_of_mem_singleton inHead
  have inPath : a.p.parent ∈ visited fs := member (fun f => f.p.parent) mem
  exact False.elim (absent (eq ▸ inPath))

theorem both (absent : p ∉ ps) (first : Protect d [p] t)
    (last : Protect (final d t.writes) ps u) {nodes es} :
    Protect d (p :: ps)
      ⟨⟨nodes, es, t.writes ++ u.writes⟩, t.releases ++ u.releases⟩ := by
  refine ⟨first.1.append last.1, ?_⟩
  intro q node found released
  have l : Untouched t.writes q := by
    apply first.2 _ _ found
    intro entry
    have eq : q = p := List.eq_of_mem_singleton entry
    subst q
    cases List.mem_append.mp (released (.head _)) with
    | inl m => exact m
    | inr m => exact False.elim (absent (last.1.subset m))
  refine untouched l (last.2 _ _ ((preserved l).trans found) ?_)
  intro m
  cases List.mem_append.mp (released (.tail _ m)) with
  | inl h =>
    have eq : q = p := List.eq_of_mem_singleton (first.1.subset h)
    exact False.elim (absent (eq ▸ m))
  | inr h => exact h

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {node : Node}
  {xs : List Arm} {i : Nat} {rest : List Event} {old : Data} {a : Frame}
  {as_ fs : List Frame}

theorem walkAt (pages : PageLog.Law) (level : Level.Law)
    (support : Supported c) (free : Disjoint d) (base : Present c s d)
    (old : Open c d s as_) (unique : (visited as_).Nodup)
    (ok : Compact c xs) (supplied : Funded as_ xs d) :
    let t := ascendPath fs as_ i xs
    Stages c as_ xs ∧ Compact c t.nodes ∧ Verified c d s t.writes ∧
      Protect d (visited as_) t := by
  induction as_ generalizing xs d s i with
  | nil =>
    exact ⟨trivial, ok, verified pages support free base trivial, .slnil,
      fun _ _ _ _ _ h => nomatch h⟩
  | cons a more ih =>
    let ⟨config, entry⟩ := old a (.head _)
    subst c
    let ⟨valid, call, compact, done, protectedLog⟩ :=
      applied pages level entry ok supplied.1
    obtain ⟨db, step⟩ := next done
    have path : (a.p.parent :: visited more).Nodup := unique
    let ⟨absent, rest⟩ := List.nodup_cons.mp path
    have openTail := forward (fun b m => old b (.tail _ m)) absent step protectedLog
    let ⟨calls, out, log, safe⟩ := ih (i := i + 1) step.2.2.2 step.2.2.1
      openTail rest compact supplied.2
    exact ⟨⟨rfl, valid, call, compact, calls⟩, out, verified pages support free base
      (combine done.1 log.1), both absent protectedLog safe⟩

theorem walk (pages : PageLog.Law) (level : Level.Law) : Walk := by
  intro c d s fs xs support free base old unique ok supplied t
  let ⟨calls, out, log, protectedLog⟩ := walkAt (fs := fs) (i := 0) pages level
    support free base old unique ok supplied
  refine ⟨Driver.positions _, calls, out, protectedLog.1, ?_, log⟩
  intro p m
  obtain ⟨node, found⟩ := older old (protectedLog.1.subset m)
  exact ⟨node, (preserved (protectedLog.2 _ _ found (fun _ => m))).trans found⟩

end TreeFlow.SpliceRun
