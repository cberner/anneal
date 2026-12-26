-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PruneStartSpec
import WindowProofs
import SpliceAlive
import RemovePathJoin
import RemovePathAction

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {d : Directory} {s : Store} {p q : Page} {w : Work} {a : Parent}
  {t : Band} {i j n : Nat} {h : Grant}

theorem inRange (a : Parent) {i n : Nat} (m : q ∈ Window.pages a i n) :
    ∃ j, i ≤ j ∧ j < i + n ∧ q = a.number j := by
  induction n generalizing i with
  | zero => cases m
  | succ n ih =>
    rw [Window.pages] at m
    cases m with
    | head => exact ⟨i, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), rfl⟩
    | tail _ m =>
      obtain ⟨j, lo, hi, eq⟩ := ih m
      rw [Nat.add_right_comm] at hi
      exact ⟨j, Nat.le_of_succ_le lo, hi, eq⟩

theorem distinct (src : Source w d s) (bound : i + n ≤ w.p.n) :
    (Window.pages w.p i n).Nodup := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    have enough : i + 1 + n ≤ w.p.n := by rw [Nat.add_right_comm]; exact bound
    rw [Window.pages]
    refine .cons ?_ (ih enough)
    intro p m eq
    obtain ⟨j, lo, hi, num⟩ := inRange w.p m
    have lt := Nat.lt_of_lt_of_le hi enough
    exact Nat.ne_of_lt lo (src.unique _ _ (Nat.lt_trans lo lt) lt (eq.trans num))

theorem upper (range : t.Inside a) : t.lo + t.width = t.hi :=
  Nat.add_sub_of_le (Nat.le_of_lt range.1)

theorem separate (h : w.Inputs d s) (pos : i < w.p.n) :
    w.p.number i ≠ w.p.parent := by
  intro eq
  have found := (h.originals i pos).1
  rw [eq, h.valid.2.2.2.1] at found
  cases found

theorem unique (src : Source w d s) (ok : Window.Bounded w w.selected) :
    w.retire.Nodup := by
  have range := ok.1.1
  have limit : w.selected.lo + w.selected.width ≤ w.p.n := by
    rw [upper range]
    exact range.2
  refine .cons ?_ (distinct src limit)
  intro q m eq
  obtain ⟨i, _, hi, num⟩ := inRange w.p m
  exact separate src.inputs (Nat.lt_of_lt_of_le hi limit) (eq.trans num).symm

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {d e : Directory} {s : Store} {p : Page} {w : Work} {a : Parent}
  {x : Child} {ids : List Page} {i j n : Nat}

theorem outside (src : Source w d s) (range : w.selected.Inside w.p)
    (pos : i < w.p.n) (off : i < w.selected.lo ∨ w.selected.hi ≤ i) :
    w.p.number i ∉ w.retire := by
  intro m
  cases List.mem_cons.mp m with
  | inl eq => exact separate src.inputs pos eq
  | inr m =>
    obtain ⟨j, lo, hi, num⟩ := inRange w.p m
    rw [upper range] at hi
    have eq := src.unique _ _ pos (Nat.lt_of_lt_of_le hi range.2) num
    subst j
    exact off.elim (Nat.not_lt_of_ge lo) (Nat.not_le_of_gt hi)

theorem keep {ids : List Page}
    (inRange : ∀ j, i ≤ j → j < i + n → Remains e ids (a.number j)) :
    SpliceRun.Anchored e (Repack.keepNodes a i n) ids := by
  induction n generalizing i with
  | zero => exact fun _ m => nomatch m
  | succ n ih =>
    intro x m
    rw [Repack.keepNodes] at m
    cases m with
    | head => exact inRange i (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    | tail _ m =>
      refine ih ?_ _ m
      intro j lo hi
      rw [Nat.add_right_comm] at hi
      exact inRange j (Nat.le_of_succ_le lo) hi

theorem anchored (src : Source w d s) (ok : Window.Bounded w w.selected)
    (held : SpliceRun.Held d w.retire) :
    SpliceRun.Anchored (final d w.requests) w.nodes w.retire := by
  have range := ok.1.1
  have kept : ∀ i, i < w.p.n → (i < w.selected.lo ∨ w.selected.hi ≤ i) →
      Remains (final d w.requests) w.retire (w.p.number i) := by
    intro i pos off
    have found := (src.inputs.originals i pos).1
    exact ⟨⟨_, (SpliceRun.preserved (SpliceRun.freshLeaves found
      src.grants)).trans found⟩, outside src range pos off⟩
  have before : SpliceRun.Anchored (final d w.requests)
      (Repack.keepNodes w.p 0 w.selected.lo) w.retire := by
    apply keep
    intro i _ hi
    rw [Nat.zero_add] at hi
    exact kept i (Nat.lt_trans hi (Nat.lt_of_lt_of_le range.1 range.2)) (.inl hi)
  have after : SpliceRun.Anchored (final d w.requests)
      (Repack.keepNodes w.p w.selected.hi (w.selected.remaining w.p)) w.retire := by
    apply keep
    intro i lo hi
    rw [Window.Band.remaining, Nat.add_sub_of_le range.2] at hi
    exact kept i hi (.inr lo)
  have new := SpliceRun.anchoredLeaves (sep := w.sep) held src.grants
  intro x m
  cases List.mem_append.mp m with
  | inl m => exact (List.mem_append.mp m).elim (before x) (new x)
  | inr m => exact after x m

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {w : Work} {a : Parent} {t : Band}
  {n : Nat}

theorem whole (range : t.Inside a) (size : a.n ≤ t.width) :
    t.lo = 0 ∧ t.width = a.n := by
  have more := upper range
  have lo := Nat.le_trans range.2 size
  rw [← more] at lo
  have none : t.lo = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_add_le_add_right (by rw [Nat.zero_add]; exact lo))
  rw [none, Nat.zero_add] at more
  exact ⟨none, Nat.le_antisymm (more.symm ▸ range.2) size⟩

theorem removed (law : Packing.ReplacementLaw)
    (ok : Window.Bounded w w.selected) (out : Window.Output w d) (nil : w.nodes = []) :
    w.removed = w.all.length := by
  have eq := out.2.2.2.2.1
  rw [nil, List.length_nil, Window.Band.total] at eq
  obtain ⟨zero, empty⟩ := Nat.add_eq_zero_iff.mp eq.symm
  obtain ⟨front, total⟩ := whole ok.1.1 (Nat.sub_eq_zero_iff_le.mp zero)
  obtain ⟨flat, _, packed⟩ := law w.c w.selected.rows ok.2.2.2.1
  have none : w.plan = [] := List.length_eq_zero_iff.mp
    ((packed w.grants w.sep).2.1.symm.trans empty)
  have noRows : w.selected.rows = [] := by
    rw [← flat, show Packing.batches w.c w.selected.rows = [] from none]
    rfl
  have count := ok.1.2.2
  rw [noRows, List.length_nil, Nat.zero_add, front, total] at count
  exact count

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {q : Page} {w : Work}
  {a : Parent} {r : Reply} {x : Child} {ts : List Request} {g : Grant}

theorem initial (src : Source w d s) : Inputs w.c d s :=
  ⟨src.inputs.valid.1, src.inputs.valid.2.1, src.inputs.valid.2.2.1⟩

theorem surviving (placed : SpliceRun.Anchored e w.nodes w.retire)
    (only : (Window.parts w.nodes).nodes = [x]) : Remains e w.retire x.1 := by
  have m : x ∈ (Window.parts w.nodes).nodes := by rw [only]; exact .head _
  obtain ⟨a, inside, eq⟩ := Level.origin m
  subst x
  exact placed a inside

theorem away (placed : SpliceRun.Anchored e w.nodes w.retire)
    (held : SpliceRun.Held e w.retire)
    (made : Finalize w.c e (Window.parts w.nodes) r ts) :
    Avoid w.retire r ∧ r ≠ .empty := by
  cases made with
  | child x only => exact ⟨(surviving placed only).2, fun eq => nomatch eq⟩
  | save => exact ⟨trivial, fun eq => nomatch eq⟩
  | build more large g space =>
    exact ⟨SpliceRun.avoid space.1.1 held, fun eq => nomatch eq⟩

theorem prepared (pages : PageLog.Law) (endCall : FinalLaw)
    (src : Source w d s) (ok : Window.Bounded w w.selected)
    (out : Window.Output w d) (held : SpliceRun.Held d w.retire)
    (packed : Produced w.c d s w.requests) (finalized : Finalized w.c (Window.parts w.nodes))
    (ne : w.nodes ≠ [])
    (made : Finalize w.c (final d w.requests) (Window.parts w.nodes) r ts) :
    Initial w d s r (w.requests ++ ts) := by
  have placed := anchored src ok held
  have alive : SpliceRun.Held (final d w.requests) w.retire :=
    fun q m => stays packed.2 (held q m)
  obtain ⟨distinct, nonempty⟩ := away placed alive made
  obtain ⟨db, _, inputs⟩ := next (initial src) packed.1
  have child : ∀ x, (Window.parts w.nodes).nodes = [x] →
      Remains (final d w.requests) [] x.1 :=
    fun _ eq => ⟨(surviving placed eq).1, fun m => nomatch m⟩
  obtain ⟨_, run⟩ := endCall _ _ _ _ [] _ _ inputs finalized
    (fun _ m => nomatch m) .nil child made
  rw [show releases [] = [] from rfl, List.append_nil] at run
  have done := combine pages (initial src) packed run
  have trace := Window.ran src.inputs ok out (returned r) (fun nil => False.elim (ne nil))
  exact ⟨trace, ⟨done.1, done.2.1⟩, distinct,
    (fun eq => False.elim (nonempty eq)), fun _ => done.2.2⟩

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s : Store} {w : Work} {r : Reply}
  {rs : List Request}

theorem startLaw (pages : PageLog.Law) (window : Window.Law)
    (replace : Packing.ReplacementLaw) : StartLaw := by
  intro w d s r rs src start
  obtain ⟨_, _, bounds, prepare⟩ := window w d s src.inputs
  obtain ⟨leaves, out, _, counts, outcomes⟩ := prepare src.grants
  have held := Window.held src.inputs out
  have build : Produced w.c d s w.requests :=
    ⟨leaves.2.2.2, fun _ _ found _ => SpliceRun.freshLeaves found src.grants⟩
  refine ⟨held, unique src bounds, removed replace bounds out, ?_⟩
  cases start with
  | empty none =>
    exact ⟨(outcomes.1 none).1, build, trivial, (fun _ => ⟨rfl, none⟩),
      fun ne => False.elim (ne rfl)⟩
  | branch some made =>
    have size := counts.2.2 src.publicSize src.casts
    exact prepared pages (finalLaw pages) src bounds out held build
      (outcomes.2 some size).1 some made

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {p q : Page} {b : Parts} {r u : Reply}
  {x : Child} {rs ts : List Request} {g h : Grant} {z : Joined}

theorem avoids {delayed : List Page} (live : SpliceRun.Held d delayed)
    (one : ∀ x, b.nodes = [x] → x.1 ∉ delayed)
    (action : Finalize c d b u rs) : Avoid delayed u := by
  cases action with
  | child x only => exact one x only
  | save => trivial
  | build _ _ _ grant => exact SpliceRun.avoid grant.1.1 live

-- The original branch and selected leaves are all still live. A
-- rebuilt sibling of an ancestor cannot reuse a pending release.
theorem higher {delayed : List Page} (live : SpliceRun.Held d delayed)
    (grants : BranchGrants c d b z rs) :
    SpliceRun.Held (final d rs) delayed ∧ ∀ x, x ∈ z.nodes → x.1 ∉ delayed := by
  cases grants with
  | one _ g space =>
    have only : Protect d [Lift.single b g] [] := Cascade.freshOnly space.1.1
    refine ⟨fun q m => stays only (live q m), ?_⟩
    intro x m
    change x ∈ [(g.p, stale)] at m
    cases List.eq_of_mem_singleton m
    exact SpliceRun.avoid space.1.1 live
  | two _ g h first second =>
    have left : Protect d [Lift.left b g] [] := Cascade.freshOnly first.1.1
    have later : SpliceRun.Held (PageLog.advance d (Lift.left b g)) delayed :=
      fun q m => stays left (live q m)
    have right : Protect (PageLog.advance d (Lift.left b g))
        [Lift.right b h] [] := Cascade.freshOnly second.1.1
    refine ⟨fun q m => stays (rs := [Lift.right b h]) right (later q m), ?_⟩
    intro x m
    change x ∈ [(g.p, stale), (h.p, stale)] at m
    cases m with
    | head => exact SpliceRun.avoid first.1.1 live
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      exact SpliceRun.avoid second.1.1 later

theorem changed {delayed : List Page} {pair : Pair} (live : SpliceRun.Held e delayed)
    (act : Inner pair e r u ts) :
    Avoid delayed u := by
  cases act with
  | child _ grants final =>
    obtain ⟨kept, new⟩ := higher live grants
    exact avoids kept (fun x eq => new x (onlyJoined eq)) final
  | branch _ grants final =>
    obtain ⟨kept, new⟩ := higher live grants
    exact avoids kept (fun x eq => new x (onlyJoined eq)) final

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {w : Work}
  {a : Parent} {r u : Reply} {x : Child} {rs ts : List Request}
  {ids ps : List Page} {hs : List Driver.Hop} {i j : Nat} {g h : Grant}

theorem other {delayed : List Page} (frame : Frame a d s p ids)
    (prior : ∀ q, q ∈ delayed → q ∈ ids) (eq : a.without.nodes = [x]) :
    x.1 ∉ delayed := by
  have inside : x ∈ a.without.nodes := by rw [eq]; exact .head _
  have h : Remains d ids x.1 := by
    refine offIndex (i := 0) (ps := a.a.ps) ?_ inside
    intro i q ne found
    rw [Nat.zero_add] at ne
    obtain ⟨held, _, off⟩ := frame.other i q ne found
    exact ⟨held, off⟩
  exact fun m => h.2 (prior _ m)

theorem localAvoid {delayed : List Page} (frame : Frame a d s p ids)
    (prior : ∀ q, q ∈ delayed → q ∈ ids)
    (live : SpliceRun.Held e delayed) (act : Local a p e r u ts) :
    Avoid delayed u := by
  cases act with
  | drop made => exact avoids live (fun _ eq => other frame prior eq) made
  | redirect q g own space =>
    change (patch a p q g).returned own ∉ delayed
    unfold Redirect.returned
    by_cases copied : (patch a p q g).copied own = true
    · rw [ite_eq_left copied]
      exact SpliceRun.avoid (space copied).1 live
    · rw [ite_eq_right copied]
      exact fun m => frame.off (prior _ m)

theorem noLeaf (safe : Safe w e hs r) (j : Job) : r ≠ .leaf j := by
  intro eq
  subst r
  obtain ⟨_, _, _, op, _⟩ := safe.2.2 (fun eq => nomatch eq)
    (fun _ => none) (fun _ => none) 0 j.a.p
  cases op.whereAt

theorem notEmpty (p : Page) (run : Changed c e db rs ids u) : u ≠ .empty := by
  intro eq
  subst u
  obtain ⟨_, h, _⟩ := run.2.2 (fun _ => none) db 0 p
  cases h

theorem avoidStep (frame : Frame a d s p ids)
    (prior : ∀ q, q ∈ w.retire → q ∈ ids) (live : SpliceRun.Held e w.retire)
    (safe : Safe w e hs r) (act : Action a p d s e r u ts ps) :
    Avoid w.retire u := by
  cases act with
  | simple act => exact localAvoid frame prior live act
  | inner _ _ _ _ _ _ act => exact changed live act
  | near j => exact False.elim (noLeaf safe j rfl)

end TreeFlow.Prune
