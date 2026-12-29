-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateCheckSpec
import UpdateBuild
import Lex
import Map
import UpdateClient
import EntryRoundTrip

namespace Direct.Example
open Spec TreeFlow TreeFlow.RemovePath TreeEdit PageLog Dispatch

-- Reuse the two-page allocation from the controller test. The examples
-- below follow the typed API through the same publication and deletion.
def Created (s : Store) :=
  Present bc s current ∧ Disjoint current ∧ s far = some image ∧
  ∃ t : View, t.root = far ∧ t.rows = rows ∧ Starts bc current s 0 t

def First :=
  Update.Inserted false bc absent [] content absent ∧
  Update.Count false (present (header far 999 1)) 1 ∧
  Update.Public.Insert false bc Calls.insertBytes absent
    (present (header far 999 1)) [] content absent ∧
  ∃ s, Created s ∧ ∀ x,
    readKey bc s compareBytes 1 (some far) x =
      some (if x = [] then some content else none)

theorem createOne (direct : Production) (proof : Update.Production) : First := by
  have input : Inputs bc dir store :=
    ⟨⟨by decide, fun _ h => (by cases h), fun _ h => by cases h⟩,
     fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  have kv : Grow.Input bc [] content :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), by decide, by decide⟩
  have len : region.length = 128 := List.length_replicate
  have space : Storage bc dir far region (leafSize bc rows) :=
    ⟨fun _ _ h => (by cases h), ⟨⟨by decide, by decide, by decide⟩,
      by decide, len, by rw [len]; decide, by rw [len]; decide⟩⟩
  obtain ⟨_, _, call, enter, _, _, s, done, known, free, _, _, result⟩ :=
    (proof.2.2.2.2 cfg).2.1.1 dir store far region [] content input kv space
  obtain ⟨_, _, x, same, root, _⟩ := roundTrip direct
  have eq : x = s := Option.some.inj (same.symm.trans done)
  subst x
  obtain ⟨t, name, items, tree, _, _, tracked, _⟩ := root
  have stored : s far = some image := by rw [← Option.some.inj done]; rfl
  obtain ⟨_, _, _, _, _, count, _⟩ := result
  refine ⟨call, count, enter, s, ⟨known, free, stored, t, name, items,
    ⟨input.1, free, known⟩, tree, tracked⟩, ?_⟩
  intro k
  have h := (MapProof.access_law bc compareBytes (ByteKeys.total cfg) s 0 t tree).1 k
  rw [name, View.get, items] at h
  exact h

-- After the table has changed, the prior value comes from a real
-- guard constructor on the old page.
def OldValue (s : Store) :=
  ∃ original i, s far = some original ∧
    Update.Returned false bc far original i content

-- This reachable leaf needs no assumption about other tables in
-- the directory. Its key and value passed the public length checks.
theorem atLimit (proof : Update.Production) {s} {t : View}
    (name : t.root = far) (items : t.rows = rows) (base : Starts bc current s 0 t) :
    Update.Reach.Limits current t := by
  have kv : Update.Reach.Accepted bc [] content :=
    ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h), by decide, by decide⟩,
      by decide⟩
  have hist : Update.Reach.History bc compareBytes rows rows := .write .empty kv
  have source : Update.Reach.Sources bc (fun a _ => a) rows current t := by
    intro p page ps ks loc
    rw [View.pages, base.2.1.1, name] at page
    cases List.eq_of_mem_singleton page
    cases loc
  have sep : Separates bc (fun a _ => a) :=
    fun _ _ lt => ⟨Or.inl rfl, lt, Nat.le_refl _, fun _ => rfl⟩
  exact proof.1.2.2.2.1.1.2.2 _ compareBytes _ _ _ _ _ _ base sep
    (by rw [items]; exact hist) source

theorem limits (proof : Update.Production) {s} (ok : Created s) :
    ∃ t : View, t.rows = rows ∧ Update.Reach.Limits current t := by
  obtain ⟨_, _, _, t, name, items, base⟩ := ok
  exact ⟨t, items, atLimit proof name items base⟩

theorem oldValue (proof : Update.Production) {s save}
    (path : Update.Path false bc compareBytes current s []
      (some content) save far [far]) : OldValue s := by
  let ⟨p, buf, i, member, page, _, returned⟩ :=
    (proof.2.2.2.2 cfg).1.2.1 _ _ _ _ _ _ _ path
  have eq := List.mem_singleton.mp member
  subst p
  exact ⟨buf, i, page, returned⟩

def Last (s : Store) :=
  OldValue s ∧
  Update.Removed false bc (present (header far 999 1)) []
    (Update.saved (some content)) ∧ Update.Count false absent 0 ∧
  ∃ (g : Data) (t : View) (db : Store), t.rows = rows ∧ db far = none ∧
    Update.Public.Remove false bc Calls.deleteBytes
      (present (header far 999 1)) absent [] (present g) ∧
    Update.Guard.Reads false g content ∧ Update.Guard.value db g = some content ∧
    Update.Change bc compareBytes s 0 (some t) [] none (some content) db 0 none

theorem ready {s : Store} (stored : s far = some image) : job.Open current s := by
  refine ⟨rfl, stored, List.cons_ne_nil _ _, LeafErase.legal_single (by decide),
    fun _ => ⟨0, rfl⟩, ?_⟩
  intro build
  rw [choice] at build
  cases build

theorem removeOne (proof : Update.Production) {s} (ok : Created s) : Last s := by
  obtain ⟨_, _, stored, t, name, items, base⟩ := ok
  have op := ready stored
  have start : Erase (byteSeparator none) job current s job.start [] job.reply
      job.requests [far] := .start op
  have install : Install bc (final current job.requests) job.reply none [] := by
    unfold Job.reply
    rw [choice]
    exact .empty
  obtain ⟨_, _, _, _, _, path, _, _, _, call, _, _, _, _, db, run, _, _, _, _, _, observe, result⟩ :=
    (proof.2.2.2.2 cfg).2.2.2.2 job current s 0 t job.start _ _ _ _ 999 _ _
      [] base (fun h => by cases h) rfl name.symm rfl rfl rfl start install
  rw [items] at path call result observe
  obtain ⟨_, _, _, _, old, _, _, _, _, _, _, returned, reads, _, bytes⟩ :=
    observe rfl (proof.1.2.2.2.2 cfg).2.2.2
  have same := Option.some.inj (show some content = _ from old)
  cases same
  obtain ⟨h, root, _, _, _, count, change⟩ := result
  have one : Update.rows (some t) = [([], content)] :=
    (Update.singleton t).trans items
  obtain ⟨_, rfl⟩ := Update.last change one
  have zero : h = 0 := change.valid
  subst h
  refine ⟨oldValue proof path, call, count, _, t, db, items, ?_, returned, reads,
    bytes db (fun bad => by cases bad), change⟩
  rw [← Option.some.inj run]
  rfl

-- A wrong old value and an absent root carrying a nonzero count must
-- both be rejected, even for the empty byte string as a key.
theorem wrongOld {s db h root} {t : View} (items : t.rows = rows) :
    ¬Update.Change bc compareBytes s 0 (some t) [] none none db h root := by
  intro change
  have bad := change.old
  rw [Update.singleton, items] at bad
  cases bad

theorem staleCount : ¬Update.Count false absent 1 := by
  intro count
  rcases count with ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ <;> cases bad

theorem staleReceiver {b pc s t reply}
    (exit : Dispatch.step b pc s = some (t, .done reply)) (lost : t 1000 = some absent) :
    ¬Update.Public.ExitAt b (Update.account bc) (present (header far 999 1))
      reply pc s := by
  intro stale
  obtain ⟨u, endAt, _, after⟩ := stale
  have same := congrArg Prod.fst (Option.some.inj (exit.symm.trans endAt))
  change t = u at same
  subst u
  change (t 1000).map (Update.account bc) = _ at after
  rw [lost] at after
  cases after

end Direct.Example
