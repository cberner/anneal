-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdatePages
import FrameDelete

namespace Direct.Example.Pages
open Spec TreeFlow TreeFlow.RemovePath TreeEdit PageLog Dispatch
open Tree.Sample (page zeros)
open Update.Service (baseCut deleting)

noncomputable def parentOf (w : Bool) : Repair.Parent :=
  ⟨⟨config w, page 0, head w ++ pad w, [page 1, page 2], [key w 2]⟩, 0⟩

-- Delete the first entry. A single survivor occupies twenty bytes,
-- so the right sibling joins it and the old branch can be retired.
noncomputable def removal (w : Bool) :=
  deleting (config w) (page 1) (block w (left w)) (left w).rows 0 fresh.p false []

def survivor (w : Bool) := [row w 2, row w 3, row w 4]
def promoted : Child := (fresh.p, stale)

noncomputable def combine (w : Bool) : Cuts.Read :=
  .merge (removal w) (block w (right w)) (right w).rows (.one fresh) []
    (.child promoted)

noncomputable def merged (w : Bool) :=
  (Cuts.Path.branch (parentOf w) (combine w) .leaf).up (removal w)

private theorem frame (w : Bool) :
    Frame (parentOf w) (table w) (db w) (page 1) [page 1] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro k mem
    cases List.eq_of_mem_singleton mem
    cases w <;> decide
  · intro mem
    cases List.eq_of_mem_singleton mem
  · intro i q ne atQ
    cases i with
    | zero => exact False.elim (ne rfl)
    | succ i =>
      cases i with
      | zero =>
        cases atQ
        refine ⟨⟨_, rfl⟩, ?_, ?_⟩
        · intro h
          cases h
        · intro m
          cases List.eq_of_mem_singleton m
      | succ => cases atQ

theorem rowBound (w : Bool) (n : Nat) :
    (row w n).1.length + (row w n).2.length ≤ BuilderBudget.storedLimit := by
  cases w
  · exact (show 8 ≤ BuilderBudget.storedLimit by decide)
  · exact (show 16 ≤ BuilderBudget.storedLimit by decide)

private theorem rowsFit (w : Bool) (n : Nat) :
    BuilderBudget.Pairs (leafAt w n n).rows := by
  intro x mem
  change x ∈ [row w n, row w (n + 1)] at mem
  cases mem with
  | head => exact rowBound w _
  | tail _ h =>
    cases List.eq_of_mem_singleton h
    exact rowBound w _

private theorem fit (w : Bool) :
    fresh.Fits (config w) (final (table w) (removal w).immediate) (survivor w) := by
  have fits : leafSize (config w) (survivor w) ≤ (config w).pageSize := by
    cases w <;> decide
  refine ⟨⟨?_, ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, by decide, ?_⟩⟩,
    fun _ bad => False.elim (Nat.not_lt_of_ge fits bad)⟩
  · intro q node loc
    have one : (removal w).immediate = [⟨page 1, .retire⟩] := by cases w <;> rfl
    rw [one] at loc
    change (if q.region = (page 1).region ∧ q.index = (page 1).index ∧
      q.order = (page 1).order then none else table w q) = some node at loc
    split at loc
    · cases loc
    · obtain ⟨_, before⟩ := inSample loc
      rcases TreeEdit.Example.entries before with rfl | rfl | rfl <;>
        exact Or.inl (by decide)
  · cases w <;> decide
  · cases w <;> rfl
  · cases w <;> decide

private theorem measured (w : Bool) :
    (removal w).a.choice = Disposition.merge := by
  cases w <;> rfl

theorem sequence (w : Bool) : ordered (config w) (root w).rows := by
  have trans : Transitive (config w) := by
    cases w
    · exact (ByteKeys.total cfg).trans
    · exact fun _ _ _ => Nat.lt_trans
  exact (Tree.tree_laws _ _ _ _ (starts w).2.1).2.1 trans

-- The probe and the measured page sizes select the merge. No
-- deletion path, repair plan or expected output is passed in.
theorem actions (w : Bool) :
    Update.Service.Deletion (cmp w) (pick w) (table w) (db w) (config w) (key w 1)
      (removal w) (merged w) := by
  have read : Update.Service.Deletion (cmp w) (pick w) (table w) (db w)
      (config w) (key w 1) (removal w) (baseCut (removal w)) := by
    refine .hit _ _ _ _ _ _ _ rfl rfl ?_ ?_
    · cases w <;> rfl
    · intro eq
      cases (measured w).symm.trans eq
  have seq := sequence w
  refine .rise (parentOf w) rfl (frame w) ⟨false, ?_⟩ read
    ((combine w).apply (parentOf w) (page 1)) ?_
  · cases w <;> rfl
  · have answer : (baseCut (removal w)).r = .leaf (removal w) := by cases w <;> rfl
    rw [answer]
    refine ⟨block w (right w), (right w).rows, rfl, rfl, .inr ⟨?_,
      rowsFit w 1, rowsFit w 3, seq, .inr ⟨?_, fresh, fit w,
        .inl ⟨rfl, promoted, rfl, rfl⟩⟩⟩⟩
    · intro bad
      cases w <;> cases bad.1
    · intro bad
      change Rebuild.divide (config w) (survivor w) at bad
      unfold Rebuild.divide at bad
      cases w <;> revert bad <;> decide

noncomputable def ins (w : Bool) :=
  if w then Calls.insertWord else Calls.insertBytes
noncomputable def del (w : Bool) :=
  if w then Calls.deleteWord else Calls.deleteBytes

theorem tests (proof : Update.Native) (w : Bool) :
    Update.Runs w (config w) (cmp w) (pick w) (ins w) (del w)
      (Update.Output w (config w) (cmp w)) := by
  cases w
  · exact proof.2 cfg _ (fun _ _ _ _ _ _ _ _ _ out => out)
  · exact proof.1 cfg _ (fun _ _ _ _ _ _ _ _ _ out => out)

theorem validBackend (w : Bool) : backend.Contract (config w) := by
  intro x _ p out _ _
  exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩

noncomputable def start (w : Bool) : Cache :=
  ⟨db w, fun p => mark (table w p), true⟩

def writes (w : Bool) : List Request :=
  [⟨page 1, .retire⟩, fresh.make (survivor w), ⟨page 2, .retire⟩,
    ⟨page 0, .retire⟩]

def Contains (w : Bool) (s : Store) (p : Page) (xs : List Entry) :=
  ∃ level t, WellFormedTree (config w) s level t ∧ t.root = p ∧ t.rows = xs

theorem contains {w : Bool} {s h t k v old db p n xs}
    (out : Update.Output w (config w) (cmp w) s h t k v old db (some p) n)
    (rows : edit (cmp w) k v (Update.rows t) = xs) :
    Contains w db p.1 xs := by
  obtain ⟨level, next, eq, _, _, _, ok⟩ := out
  cases next with
  | none => cases eq
  | some tree =>
    have stored := ok.exactRows.trans rows
    rw [Update.singleton] at stored
    exact ⟨level, tree, ok.valid, Option.some.inj eq, stored⟩

-- The branch receives its leaf result through the third stack
-- position. Replay the calls with the replies observed at each level.
-- Substituting a successful miss must make the replay impossible.
def Forwarded (w : Bool) (g : Data) :=
  let run := Update.Frame.forwarded (!w) true (config w) (key w 1)
    g (merged w).t
  (∃ ys, run ys) ∧
    ∀ a b r ys, ¬run (a :: b :: success (.fields [r, absent]) :: ys)

private theorem forwarded {w : Bool} {g out : Data}
    (ran : Update.Frame.Deletion (!w) true (config w) (key w 1)
      g (merged w).t out) : Forwarded w g := by
  obtain ⟨ps, sent, ⟨progress, _⟩⟩ := ran
  obtain ⟨xs, ok⟩ := progress
  have agree := Update.Frame.connected sent
  refine ⟨⟨xs, (agree _).mp ok⟩, ?_⟩
  intro a b r ys reported
  have actual := (agree _).mpr reported
  obtain ⟨child, _, answers, layer, value, lower, _, top⟩ := sent
  subst ps
  subst layer
  have bad := answers.2 _ actual.2.2
  cases bad

-- Each successful replay of the calls must release both
-- siblings and the old root. Dropping the release of page 2 fails.
def Repaired (w : Bool) :=
  ∃ guard route,
    let run := Update.Publish.charged (!w) (config w) (key w 1) guard route
    (∃ ys, run ys (writes w)) ∧
    (∀ ys rs, run ys rs ↔
      Update.Frame.forwarded (!w) true (config w) (key w 1) guard (merged w).t ys ∧
        rs = writes w) ∧
    ∀ ys rs, run ys rs →
      Update.Publish.reconstructed (!w) (config w) (key w 1) guard route ys rs ∧
      rs = writes w ∧
      rs ≠ [⟨page 1, .retire⟩, fresh.make [row w 3, row w 4, row w 2],
        ⟨page 2, .retire⟩, ⟨page 0, .retire⟩] ∧
      rs ≠ [⟨page 1, .retire⟩, fresh.make (survivor w), ⟨page 0, .retire⟩]

def Merged (w : Bool) :=
  Repaired w ∧
  ∃ z y g, Run backend (config w) (start w) (writes w) z ∧
    Release backend (config w) z (removal w) y ∧
    Update.Public.Remove w (config w) (del w) (present (header (page 0) 999 4))
      (present (header fresh.p 999 3)) (key w 1) (present g) ∧
    Update.Guard.value z.read g = some (row w 1).2 ∧ Forwarded w g ∧
    Update.Output w (config w) (cmp w) (db w) 1 (some (root w)) (key w 1)
      none (some (row w 1).2) y.read (some promoted) 3 ∧
    Contains w y.read fresh.p (survivor w)

theorem mergeOne (proof : Update.Native) (w : Bool) : Merged w := by
  have live : backend.Tracks (start w) (table w) := fun _ => rfl
  have typed : Point.typed w (key w 1) := by
    intro eq
    cases eq
    rfl
  have collapse : Update.Service.collapse (config w)
      (final (table w) (merged w).rs) (merged w).r
        (fun q rs => q = some promoted ∧ rs = []) := by
    cases w <;> exact ⟨rfl, rfl⟩
  obtain ⟨⟨grant, _, _, ⟨path, up, traced⟩, _⟩, ⟨z, ran⟩, done⟩ :=
    (tests proof w).1.2.1.2.2 Cache backend
      (start w) (table w) (validBackend w) live 1 (root w) _ 999 _ _ _ _
      (starts w) typed rfl (actions w) collapse
  obtain ⟨guard, ⟨y, freed⟩, post⟩ := done z ran
  have read := (post y freed).2.2.2.2
  obtain ⟨i, v, _, _, old, _, _, trace, _, returned, _, value, _⟩ := guard
  have found : lookup (key w 1) (root w).rows = some (row w 1).2 := by
    change lookup (key w 1) (row w 1 :: _) = _
    rw [lookup, ite_eq_left (show key w 1 = (row w 1).1 from rfl)]
  have eq := Option.some.inj (old.symm.trans found)
  rw [found] at read
  subst v
  have log : (merged w).rs ++ [] = writes w := by cases w <;> rfl
  rw [log] at ran
  refine ⟨?_, z, y, _, ran, freed, returned, value, forwarded trace, read,
    contains read ?_⟩
  · obtain ⟨_, _, atSlot, prior, ps, route, _, _, sent, cost, all,
      ⟨obs, active, _⟩, _⟩ := traced
    have actual := active.1
    have ledger : (merged w).rs = writes w := by cases w <;> rfl
    have charges := cost.charges _ sent
    rw [up, ledger] at all charges
    let saved := Update.Guard.payload (config w) (removal w).a.p
      (removal w).a.page atSlot prior (Update.Guard.source (removal w))
    refine ⟨saved, route,
      ⟨obs.visit.reply :: obs.visit.children, ?_⟩, fun ys rs => (charges ys rs).1, ?_⟩
    · rw [← (all _ _ actual).1.2]
      exact actual
    · intro ys rs replayed
      have registered := (all ys rs replayed).1.2
      refine ⟨(all ys rs replayed).2, registered, ?_, ?_⟩
      · rw [registered]
        intro wrong
        have entry := congrArg (fun rs => rs[1]?) wrong
        cases w <;> cases entry
      intro wrong
      have count := congrArg List.length (registered.symm.trans wrong)
      cases count
  · cases w <;> rfl

end Direct.Example.Pages
