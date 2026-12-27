-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCheckSpec
import EntryPrimitiveRunSpec
import LeafEraseProofs

namespace Direct.Example
open Spec TreeEdit TreeFlow PageLog Dispatch TreeFlow.RemovePath

def store : Store := fun _ => none
def dir : Directory := fun _ => none

def cfg : Config := ⟨64, none, none, fun _ _ => False⟩
noncomputable def bc := slices cfg
def far : Page := ⟨1, 0, 1⟩
def region := List.replicate 128 (0 : BitVec 8)
def content := List.replicate 53 (1 : BitVec 8)
def rows : List Entry := [([], content)]
noncomputable def image := Grow.written bc region [] content
def log := [Grow.singleton far region [] content]
def current := final dir log
noncomputable def job : Job :=
  ⟨⟨bc, far, image, [0], far⟩, rows, true, true, false, []⟩

-- Two stores can agree on every byte while retaining different private
-- states. A successful publication in this example leaves the flag free.
structure Cache where
  read : Store
  live : Page → Option Unit
  flag : Bool

def backend : Backend Cache :=
  ⟨Cache.read, Cache.live, fun x p out y =>
    y.read = put x.read p out ∧ y.live = put x.live p (mark out)⟩

def initialCache : Cache := ⟨store, fun _ => none, false⟩

theorem lawful : backend.Contract bc := by
  intro x _ p out _ _
  exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩

-- Dropping an authorized publication would leave the first page absent.
-- Keep the old flags and bytes to check that the contract detects this.
def discards : Backend Cache :=
  ⟨Cache.read, Cache.live, fun x _ _ y => y = x⟩

theorem losesWrite : ¬discards.Contract bc := by
  intro law
  have grant : Permitted bc dir far (some region) :=
    ⟨.inr (fun _ _ h => by cases h), ⟨by decide, by decide, by decide⟩,
      List.length_replicate⟩
  have eq := (law initialCache dir far _ (fun _ => rfl) grant).2 initialCache rfl
  have bad : none = some region := congrArg (fun s => s far) eq.1
  cases bad

-- A 65-byte leaf needs a double-sized allocation. Hand that page to
-- delete_key, which must release the last leaf and clear the header.
def RoundTrip :=
  cfg.pageSize < leafSize bc rows ∧
  create Calls.insertBytes bc far [] content image ∧
  ∃ s, PageLog.execute bc store log = some s ∧
    Stored bc current s 0 far rows ∧
    CutPath.Hit true ⟨bc, far, image, 0, far⟩ true false ∧
    remove Calls.deleteBytes bc far image [] 999 1 true gone absent ∧
    Publish.Writes true bc 0 .empty none ∧
    ∃ db, PageLog.execute bc s job.requests = some db ∧ db far = none ∧
      ∃ x y, Run backend bc initialCache log x ∧ x.read far = some image ∧
        x.live far = some () ∧ Run backend bc x job.requests y ∧
        y.read far = none ∧ y.live far = none

theorem choice : job.a.choice = Disposition.delete := by
  have n : job.a.kept = 0 := by rfl
  unfold Cut.choice
  rw [n]
  rfl

theorem roundTrip (law : Production) : RoundTrip := by
  have input : Inputs bc dir store :=
    ⟨⟨by decide, fun _ h => (by cases h), fun _ h => by cases h⟩,
     fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  have kv : Grow.Input bc [] content :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), by decide, by decide⟩
  have len : region.length = 128 := List.length_replicate
  have space : Storage bc dir far region (leafSize bc rows) :=
    ⟨fun _ _ h => (by cases h), ⟨⟨by decide, by decide, by decide⟩,
      by decide, len, by rw [len]; decide, by rw [len]; decide⟩⟩
  let ⟨run, _, _, s, wrote, known, free, _, first, root⟩ :=
    (law.2.2 cfg).2.2.1.1 dir store far region [] content input kv space
  refine ⟨by decide, run, s, wrote, root, ?_⟩
  have saved : s far = some image := by
    rw [← Option.some.inj wrote]
    rfl
  have op : job.Open current s := by
    refine ⟨rfl, saved, List.cons_ne_nil _ _, LeafErase.legal_single (by decide),
      fun _ => ⟨0, rfl⟩, ?_⟩
    intro build
    rw [choice] at build
    cases build
  let ⟨t, id, items, tree, _, _, tracked, _⟩ := root
  have base : Starts bc current s 0 t := ⟨⟨input.1, free, known⟩, tree, tracked⟩
  have start : Erase (byteSeparator none) job current s job.start [] job.reply
      job.requests [far] := .start op
  have empty : job.reply = .empty := by
    unfold Job.reply
    rw [choice]
  have install : Install bc (final current job.requests) job.reply none [] := by
    rw [empty]
    exact .empty
  let ⟨_, _, _, trace, _, hit, clear, _, _, _, _, db, ran, _, _, _, last, _⟩ :=
    (law.2.2 cfg).2.2.2.2.2 job current s 0 t job.start _ _ _ _ 999 _ _
      [] base
      rfl id.symm (by decide) rfl
      ⟨0, content, rfl, rfl⟩ start install
  rw [items, empty] at hit clear
  rw [List.append_nil] at ran
  have released : db far = none := by
    rw [← Option.some.inj ran]
    rfl
  obtain ⟨can, all⟩ := first Cache backend lawful initialCache rfl (fun _ => rfl)
  obtain ⟨x, added⟩ := can
  obtain ⟨read, live⟩ := all x added
  rw [List.append_nil] at last
  obtain ⟨can, all⟩ := last Cache backend lawful x read live
  obtain ⟨y, removed⟩ := can
  obtain ⟨bytes, pages⟩ := all y removed
  refine ⟨trace, hit, clear, db, ran, released, x, y, added, ?_,
    live far, removed, ?_, pages far⟩
  · exact (congrArg (fun m => m far) read).trans saved
  · exact (congrArg (fun m => m far) bytes).trans released

-- No valid allocation is available in these feeds. Replacement on
-- an owned leaf, a miss and deletion of the only entry need none.
-- The same replacement on a committed page must fail if the caller
-- tries to pass the still-live original page off as a new grant.
def feed (i : Nat) (hit own : Bool) : Primitive.Feed where
  seek := fun _ _ _ _ => some (i, hit)
  owns := fun _ => own
  reserve := fun _ _ => ⟨far, region⟩

def Progress :=
  ∃ s, Stored bc current s 0 far rows ∧
    Primitive.Success (Primitive.insert (feed 0 true true)
      (byteSeparator none) current s bc 0 far 999 [] content) ∧
    Primitive.Success (Primitive.miss (feed 1 false false) current s bc 0 far [1]) ∧
    Primitive.Success (Primitive.delete (feed 0 true false)
      (byteSeparator none) current s bc 0 far [] true) ∧
    ¬Primitive.Success (Primitive.delete (feed 1 true true)
      (byteSeparator none) current s bc 0 far [] true) ∧
    ¬Primitive.Success (Primitive.insert (feed 0 true false)
      (byteSeparator none) current s bc 0 far 999 [] content)

theorem progress (law : Production) : Progress := by
  obtain ⟨_, _, s, wrote, root, _⟩ := roundTrip law
  have saved : s far = some image := by
    rw [← Option.some.inj wrote]
    rfl
  refine ⟨s, root, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Primitive.Success, Primitive.insert, saved]
    have input : Grow.Input bc [] content :=
      ⟨fun _ h => (by cases h), fun _ h => (by cases h), by decide, by decide⟩
    have pairs : BuilderBudget.Pairs rows := by
      intro e mem
      rw [List.mem_singleton.mp mem]
      decide
    have gap : LeafEdit.gap bc [] [] [] :=
      ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
    have space : LeafEdit.sufficientReplace bc 0 content image :=
      ⟨by decide, by decide⟩
    refine ⟨Nat.zero_le _, ⟨input, pairs, gap, fun _ => rfl⟩,
      Or.inr ⟨fun big => (by cases big.1), Or.inl ⟨⟨rfl, ?_⟩, trivial⟩⟩⟩
    change LeafCall.Slot.Permission ⟨0, true, true, true⟩
      ⟨bc, far, image, 999, 0, [], content⟩
    unfold LeafCall.Slot.Permission
    dsimp only
    exact space
  · rw [Primitive.Success, Primitive.miss, saved]
    exact ⟨⟨rfl, Nat.le_refl _⟩, trivial⟩
  · rw [Primitive.Success, Primitive.delete, Primitive.pull, saved]
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · intro h
      have clash : job.a.choice = .rebuild := h
      rw [choice] at clash
      cases clash
    · exact trivial
  · rw [Primitive.Success, Primitive.delete, Primitive.pull, saved]
    exact fun h => h
  · rw [Primitive.Success, Primitive.insert, saved]
    intro ran
    obtain ⟨_, _, step⟩ := ran
    cases step with
    | inl big => cases big.1.1
    | inr rest =>
      cases rest.2 with
      | inl edit => cases edit.1.1
      | inr next =>
        cases next.2 with
        | inl copy =>
          have clash : ¬separate far far := by unfold separate; decide
          exact clash (copy.2.1.1.1 far (.leaf rows) rfl)
        | inr other => exact other.1 ⟨rfl, rfl⟩

end Direct.Example
