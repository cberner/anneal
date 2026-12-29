-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateMerge

namespace Direct.Example.Pages
open Spec TreeFlow TreeFlow.Cascade TreeEdit PageLog Dispatch
open Tree.Sample (page zeros)

-- Reinserting the missing key at the front needs 68 bytes. The
-- builder must split the rows and publish an additional branch.
def before (w : Bool) : View := ⟨page 3, [], survivor w⟩
noncomputable def input (w : Bool) :=
  Spec.image (config w) 0 (survivor w) ++ zeros 12
def directory (w : Bool) := PageLog.put dir (page 3) (some (.leaf (survivor w)))
noncomputable def pages (w : Bool) := PageLog.put store (page 3) (some (input w))

private theorem only {w p n} (loc : directory w p = some n) :
    p = page 3 ∧ n = .leaf (survivor w) := by
  unfold directory PageLog.put at loc
  split at loc
  · rename_i atP
    obtain ⟨a, b, c⟩ := atP
    cases loc
    exact ⟨by cases p; cases a; cases b; cases c; rfl, rfl⟩
  · cases loc

private theorem initial (w : Bool) :
    Starts (config w) (directory w) (pages w) 0 (before w) := by
  have good : leaf (config w) (pages w) (page 3) (survivor w) := by
    refine ⟨(fun h => by cases h), (by change 3 < 65536; decide),
      (List.pairwise_cons.mp (sequence w)).2, ?_, ?_, 0,
      Tree.Sample.valid 3 (by decide), ?_, zeros 12, rfl, ?_, ?_⟩
    · cases w
      · exact (show 31 < 4294967296 by decide)
      · intro k mem
        change k ∈ [key true 2, key true 3, key true 4] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> rfl
    · cases w
      · exact (show 52 < 4294967296 by decide)
      · intro v mem
        change v ∈ [little 8 12, little 8 13, little 8 14] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> rfl
    · cases w <;> decide
    · cases w <;> rfl
    · cases w <;> decide
  refine ⟨⟨supported w, ?_, ?_⟩, ⟨rfl, good⟩, ?_⟩
  · intro p q a b first second ne
    exact False.elim (ne ((only first).1.trans (only second).1.symm))
  · intro p n loc
    obtain ⟨rfl, rfl⟩ := only loc
    exact good
  · intro p mem
    cases List.eq_of_mem_singleton mem
    exact ⟨_, rfl⟩

def grant (n : Nat) : Rebuild.Grant := ⟨page n, zeros 64⟩

noncomputable def insertAt (w : Bool) : Tip :=
  ⟨⟨config w, page 3, input w, 999, 3, key w 1, (row w 1).2⟩, true, false,
    false, LeafCall.miss, [], survivor w⟩

noncomputable def descent (w : Bool) :=
  Reads.Path.leaf (insertAt w) (.split (grant 1) (grant 2) (key w 2))

-- The reservations are pairwise disjoint at every allocator call.
private theorem free {i : Nat} (w : Bool) (small : i < 3) :
    Fresh (directory w) (page i) := by
  intro _ _ loc
  obtain ⟨rfl, _⟩ := only loc
  exact Tree.Sample.separated _ _ small

private theorem retain {d : Directory} {p q : Page} {op : Op} (space : Fresh d p)
    (diff : separate p q) : Fresh (advance d ⟨q, op⟩) p := by
  intro r n loc
  change (if r.region = q.region ∧ r.index = q.index ∧ r.order = q.order
    then expected op else d r) = some n at loc
  split at loc
  · rename_i same
    obtain ⟨a, b, c⟩ := same
    cases r
    cases q
    cases a
    cases b
    cases c
    exact diff
  · exact space _ _ loc

private theorem splitAtMiddle (w : Bool) :
    (insertAt w).left = (left w).rows ∧
      (insertAt w).rightRows = (right w).rows := by
  cases w <;> exact ⟨rfl, rfl⟩

private theorem room (w : Bool) (d : Directory) (i n : Nat)
    (valid : i < 1048576) (fresh : Fresh d (page i)) :
    (grant i).Fits (config w) d (leafAt w i n).rows := by
  have len : leafSize (config w) (leafAt w i n).rows = 36 := by cases w <;> rfl
  refine ⟨⟨fresh, ⟨Tree.Sample.valid i valid, ?_, ?_,
    (by change 64 < 2 ^ 63; decide), ?_⟩⟩, ?_⟩
  · cases w <;> decide
  · cases w <;> rfl
  · rw [len]
    exact (show 36 ≤ 64 by decide)
  · intro _ large
    rw [len] at large
    have small : 36 ≤ (config w).pageSize := by cases w <;> decide
    exact False.elim (Nat.not_lt_of_ge small large)

private theorem separator (w : Bool) : TreeEdit.Boundary (pick w)
    (insertAt w).left (insertAt w).rightRows (key w 2) := by
  rw [(splitAtMiddle w).1, (splitAtMiddle w).2]
  intro x y hx hy
  cases hx
  cases hy
  cases w <;> rfl

theorem splitActions (w : Bool) :
    Update.Service.Insertion (cmp w) (pick w) (directory w) (pages w)
      (descent w).up (insertAt w) (descent w).base.2 := by
  have typed : Grow.Input (config w) (key w 1) (row w 1).2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n eq
      cases w <;> cases eq
      rfl
    · intro n eq
      cases w <;> cases eq
      rfl
    · cases w <;> decide
    · cases w <;> decide
  have below : BuilderBudget.Pairs (survivor w) := by
    intro x mem
    unfold survivor at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact rowBound w _
  refine .leaf (insertAt w) ⟨rfl, rfl, typed, below, ?_, fun _ => rfl⟩
    (.inr ⟨?_, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_,
      .inl ⟨?_, grant 1, ?_, grant 2, ?_, key w 2, ?_, separator w, rfl⟩⟩⟩⟩⟩)
  · cases w <;> rfl
  · intro early
    cases w <;> cases early.2.1
  · intro owned
    cases owned.1
  · intro hit
    cases hit.1
  · intro last
    cases w <;> cases last.2.2.1
  · cases w <;> exact ⟨by decide, .inl (by decide)⟩
  · rw [(splitAtMiddle w).1]
    exact room w _ 1 1 (by decide) (free w (by decide))
  · rw [(splitAtMiddle w).2]
    exact room w _ 2 3 (by decide)
      (retain (free w (by decide)) (PageLog.other (Tree.Sample.separated 1 2 (by decide))))
  · refine ⟨?_, ?_⟩
    · intro n eq
      cases w <;> cases eq
      rfl
    · cases w <;> decide

def nextRoot : Child := (page 0, stale)
noncomputable def parentWrite (w : Bool) : Request :=
  ⟨page 0, (Grow.fork (page 1, stale) (key w 2) (page 2, stale)).build (zeros 64)⟩

theorem reserve (w : Bool) : Update.Service.splitRoot (config w) (directory w)
    (descent w).up (fun q rs => q = nextRoot ∧ rs = [parentWrite w]) := by
  refine ⟨grant 0, ⟨?_, ⟨Tree.Sample.valid 0 (by decide), ?_, ?_, by decide, ?_⟩⟩,
    rfl, rfl⟩
  · exact retain (retain (retain (free w (by decide))
      (Tree.Sample.separated 0 1 (by decide))) (Tree.Sample.separated 0 2 (by decide)))
      (Tree.Sample.separated 0 3 (by decide))
  · cases w <;> decide
  · cases w <;> rfl
  · cases w <;> decide

noncomputable def reserved (w : Bool) : Cache :=
  ⟨pages w, fun p => mark (directory w p), false⟩

noncomputable def creation (w : Bool) :=
  [(grant 1).make (left w).rows, (grant 2).make (right w).rows,
    ⟨page 3, .retire⟩, parentWrite w]

-- Reconstruct the two leaf builds, release and root write from
-- the calls. The manifest that retains the old leaf is impossible.
def Recorded (w : Bool) :=
  ∃ page buf ps ctx,
    let accepts := Update.Call.inserting w (ins w) 3 (descent w).up.a page ps
    (∃ obs, accepts obs) ∧
    ∀ obs, accepts obs →
      Update.Call.publications ctx ps buf obs = some (creation w) ∧
      Update.Call.publications ctx ps buf obs ≠
        some [(grant 1).make (left w).rows, (grant 2).make (right w).rows,
          parentWrite w]

def Forked (w : Bool) :=
  Recorded w ∧
  Update.Public.Insert w (config w) (ins w) (present (header (page 3) 999 3))
    (present (header (page 0) 999 4)) (key w 1) (row w 1).2 absent ∧
    ∃ y, Run backend (config w) (reserved w) (creation w) y ∧
      Update.Output w (config w) (cmp w) (pages w) 0 (some (before w)) (key w 1)
        (some (row w 1).2) none y.read (some nextRoot) 4 ∧
      Contains w y.read (page 0) (root w).rows

theorem forkOne (proof : Update.Native) (w : Bool) : Forked w := by
  have live : backend.Tracks (reserved w) (directory w) := fun _ => rfl
  obtain ⟨_, _, sent, traced, ⟨y, ran⟩, result⟩ := (tests proof w).1.2.1.2.1 Cache backend
    (reserved w) (directory w) (validBackend w) live 0 (before w) _ _ _ _ _
    (initial w) rfl rfl rfl (splitActions w) (reserve w)
  have out := (result y ran).2
  have eq : (descent w).up.rs ++ [parentWrite w] = creation w := by cases w <;> rfl
  rw [eq] at ran
  refine ⟨?_, sent.2.2.2, y, ran, out, contains out ?_⟩
  · obtain ⟨path, g, up, _, _, install, ps, _, _, _, built,
      ⟨⟨visit, requests, after⟩, seen, _⟩, _⟩ := traced
    rw [up] at seen built
    rw [install] at built
    refine ⟨g.p, g.buf, ps, Update.Publish.context path, ⟨visit, seen⟩, ?_⟩
    intro obs valid
    have actual := (built obs valid).2
    change _ = some ((descent w).up.rs ++ [parentWrite w]) at actual
    rw [eq] at actual
    refine ⟨actual, ?_⟩
    intro wrong
    have count := congrArg List.length (Option.some.inj (actual.symm.trans wrong))
    cases count
  · cases w <;> rfl

end Direct.Example.Pages
