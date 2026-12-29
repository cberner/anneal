-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyClient
import FirstInsertClient

namespace EmptyEdit
open Trusted.MirSemantics Update Update.Machine Spec Dispatch

variable {σ : Type} (t : EditCheck.Case σ)

noncomputable def trial : Plan.Trial σ Unit := ⟨t, emptyStore, still, 200⟩

def FromService (cmp : Compare) :=
  (trial t).Ran t.c Plan.idle fun out =>
    (trial t).held = (trial t).before ∧ (trial t).Seen none none 0 none out ∧
    Output t.fixed t.c cmp (trial t).initial 0 none bytes none none
      ((trial t).db.read (trial t).held) none 0

private theorem fromService {b cmp} (law : Plan.Empty t.fixed t.c cmp b)
    (machine : Plan.Installed (removeId t.fixed) t.e)
    (index : t.id = removeId t.fixed) (key : Point.typed t.fixed bytes)
    (ok : check t b = true) : FromService t cmp := by
  have run := law σ Unit (trial t) bytes
    ⟨machine, index, rfl, rfl, fun _ _ _ h => by cases h⟩ key (by
      rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
      exact ⟨rfl, ok⟩)
  exact run

theorem exercised :
    (FromService word compareWords ∧ FromService wordTb compareWords) ∧
      (FromService slice compareBytes ∧ FromService sliceTb compareBytes) :=
  ⟨⟨fromService word (plans.1 base).1 .ordinary rfl (fun _ => rfl) wordCheck,
    fromService wordTb (plans.1 base).1 .tagged rfl (fun _ => rfl) wordTbCheck⟩,
   ⟨fromService slice (plans.2 base).1 .ordinary rfl (fun _ => rfl) sliceCheck,
    fromService sliceTb (plans.2 base).1 .tagged rfl (fun _ => rfl) sliceTbCheck⟩⟩

end EmptyEdit

namespace FirstInsert
open Trusted.MirSemantics Update Update.Machine Spec Dispatch
open Direct.Example (Cache backend dir cfg)
open WriterPage (page)

variable (fixed : Bool)

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test fixed, backend, history fixed, 3600⟩

def FromService :=
  let a := trial fixed
  let root := some (page, BitVec.ofNat 128 999)
  a.Ran (c fixed) (Plan.spawn (c fixed) page spare (key fixed) (value fixed))
    fun out => a.Seen none root 1 none out ∧
      Output fixed (c fixed) (Direct.Example.Pages.cmp fixed) a.initial 0 none
        (key fixed) (some (value fixed)) none (a.db.read a.held) root 1

private theorem fromService
    (law : Plan.Create fixed (c fixed) (Direct.Example.Pages.cmp fixed) (body fixed))
    (ok : check fixed = true) : FromService fixed := by
  obtain ⟨valid, bytes, vacant⟩ := available fixed
  apply law State Cache (trial fixed) dir page spare (key fixed) (value fixed)
    ⟨.ordinary, rfl, rfl, rfl, (prepared fixed).physical⟩
    (Direct.Example.Pages.validBackend fixed) (fun _ => rfl) valid bytes vacant
  rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
  refine ⟨(prepared fixed).checked, ?_⟩
  cases fixed <;> exact ok

theorem exercised : FromService true ∧ FromService false :=
  ⟨fromService true (EmptyEdit.plans.1 cfg).2.1 checkedWord,
    fromService false (EmptyEdit.plans.2 cfg).2.1 checkedSlices⟩

end FirstInsert
