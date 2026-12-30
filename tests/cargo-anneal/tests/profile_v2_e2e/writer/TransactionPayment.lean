-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionReplace
import RedbKernel

namespace TransactionReplace
open MVCC Update Update.Machine TreeFlow
open TransactionDirectory (page image key)
open TransactionInsert (file)
open TransactionCreate (view contents)

noncomputable def cache : Spec.Store := PageLog.put (fun _ => none) page (some image)
def dir : PageLog.Directory := PageLog.put (fun _ => none) page (some (.leaf contents))
def source : TableCaller.Snapshot := ⟨[], dir, 0, some view, 999⟩
def supply : Feed.Supply := ⟨fun p => PageScope.key p == PageScope.key page,
  fun _ _ => ⟨page, []⟩⟩

noncomputable def update : FiniteTable.Input :=
  ⟨cache, source, supply, file.name, some (TableBytes.decode value), _, test, budget,
    [⟨page, some result⟩]⟩

theorem ready : plan.q.requests.length = 1 ∧
    update.log.accepts update.db file.format plan.q = true := by
  constructor <;> redb_kernel_refl

theorem paid (ran : check = true) :
    update.trial.adding false file.format Direct.Calls.insertBytes before key value plan =
      true := by
  rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
  exact ⟨ready.2, ran⟩

theorem fits : tip.x.CanEdit tip.a := by
  have sizes : (LeafEdit.total file.format image, LeafEdit.valueAt file.format image 1,
      LeafEdit.valueAt file.format image 0, value.length, image.length) =
      (89, 89, 13, 76, 128) := by redb_kernel_refl
  simp only [Prod.mk.injEq] at sizes
  obtain ⟨used, high, low, size, cap⟩ := sizes
  have space : LeafEdit.sufficientReplace file.format 0 value image := by
    simp only [LeafEdit.sufficientReplace, Nat.zero_add, used, high, low, size, cap]
    constructor <;> decide
  have same : tip.x.Permission tip.a =
      LeafEdit.sufficientReplace file.format 0 value image := by redb_kernel_refl
  exact ⟨rfl, same.symm ▸ space⟩

-- Decode the index and hit flag from the directory image in this
-- transaction. No reservation is needed on an in-place replacement.
theorem enough : Update.Table.Space false file.format Spec.compareBytes
    (Spec.byteSeparator none) update.db source supply key (some value) := by
  refine ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h), by decide, by decide⟩, ?_⟩
  intro bytes atPage
  have eq : image = bytes := Option.some.inj atPage
  subst bytes
  intro rows atLeaf index atSlot
  have same : contents = rows := Option.some.inj atLeaf
  have seek : (supply.input file.format Spec.compareBytes).seek page image key false =
      some (0, true) := by redb_kernel_refl
  have pick := Option.some.inj (seek.symm.trans atSlot)
  subst rows index
  change ∀ kv, some (key, TransactionDirectory.value) = some kv → _
  intro kv cell
  cases Option.some.inj cell
  exact .inr ⟨(fun h => by cases h.1), .inl ⟨fits, trivial⟩⟩

noncomputable def action :=
  Direct.Primitive.insert (supply.input file.format Spec.compareBytes)
    (Spec.byteSeparator none) dir cache file.format 0 page 999 key value

noncomputable def path := Direct.Reads.Path.leaf tip .edit
def grant : Rebuild.Grant := ⟨page, []⟩

theorem bytes : BuilderBudget.Pairs contents := by
  intro pair hit
  cases List.eq_of_mem_singleton hit
  decide

theorem issue (post : Direct.Reads.Path × Rebuild.Grant → Prop)
    (ok : post (path, grant)) : action post := by
  have seek : (supply.input file.format Spec.compareBytes).seek page image key false =
      some (0, true) := by redb_kernel_refl
  unfold action Direct.Primitive.insert
  rw [show cache page = some image from rfl]
  simp only [Direct.Primitive.fetch, Direct.Primitive.nextWith, Direct.Primitive.push, seek]
  have gap : LeafEdit.gap file.format [] [] key :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have sized : Grow.Input file.format key value := enough.1
  refine ⟨Nat.zero_le _, ⟨sized, bytes, gap, fun _ => rfl⟩,
    Or.inr ⟨?_, Or.inl ⟨fits, ok⟩⟩⟩
  intro large
  have bad : true = false := large.1
  cases bad

end TransactionReplace
