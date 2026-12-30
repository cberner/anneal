-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImageClient
import ReplayDeviceProof

namespace MVCC.DeviceImage
open MirView ControllerPath MirEval

variable {M D : Type} {b : Body} {m : Machine M} {d : Device D}
  {v : View M D} {pc : Nat} {code : Block} {x y : M}

theorem statements (localStep : Local b m d v) (here : fetch b pc = some code)
    {ss} (part : ∀ s, s ∈ ss → s ∈ code.statements) (valid : v.valid x)
    (ops : Statements m pc x ss y) :
    Statements d.machine pc (v.read x) ss (v.read y) ∧ v.valid y := by
  induction ops with
  | nil => exact ⟨.nil, valid⟩
  | cons head _ ih =>
    obtain ⟨first, good⟩ := localStep.effect _ _ (.statement _) _ _ here
      (part _ List.mem_cons_self) valid head
    obtain ⟨rest, final⟩ := ih (fun s h => part s (List.mem_cons_of_mem _ h)) good
    exact ⟨.cons first rest, final⟩

theorem successor {e n next} (go : Successor m x e n next)
    (read : ∀ i k, test e i → m.scalar x i = some k → d.scalar (v.read x) i = some k) :
    Successor d.machine (v.read x) e n next := by
  cases go with
  | jump => exact .jump
  | call => exact .call
  | drop => exact .drop
  | check ok => exact .check (read _ _ rfl ok)
  | branch arg => exact .branch (read _ _ rfl arg)
  | done => exact .done

theorem project (localStep : Local b m d v) {entry vs} (valid : v.valid x)
    (r : Run b m entry x vs y) : Run b d.machine entry (v.read x) vs (v.read y) ∧
      v.valid y := by
  induction r with
  | endAt => exact ⟨.endAt, valid⟩
  | block here body go edge _ ih =>
    obtain ⟨ops, mid⟩ := statements localStep here (fun _ h => h) valid body
    obtain ⟨move, good⟩ := localStep.effect _ _ (.edge _) _ _ here rfl mid edge
    obtain ⟨rest, final⟩ := ih good
    exact ⟨.block here ops (successor go (fun _ _ arg =>
      localStep.scalar _ _ _ _ _ _ here arg mid edge)) move rest, final⟩

theorem image {u} {a : TypedPath.Input M} (start : Starts b d u a v) :
    Image b d u a v := by
  obtain ⟨observed, valid⟩ := project start.steps start.valid start.admitted.run
  rw [← start.initial]
  refine ⟨valid, observed, ?_, fun n enough =>
    ((MirEval.law _ d).2 b n _ _ _ _).mpr ⟨observed, enough⟩⟩
  intro ws z r
  exact TypedPath.samePath (MirEval.law _ d).1 (project start.steps start.valid r).1 observed

theorem law : Law := by
  refine ⟨fun _ _ _ _ _ _ _ => image, ?_⟩
  intro D S inst d read act b n u vs y ran
  refine ⟨⟨ReplayDevice.model, rfl, (MirEval.sound ran).1⟩, ⟨?_, ?_⟩, trivial, rfl⟩
  · intro pc code op x y here issued valid step
    exact ⟨(ReplayDevice.performed (d := d) (read := read) (act := act) step).1, trivial⟩
  · intro pc code i x y n here arg valid step value
    exact (ReplayDevice.value (d := d) (x := x) value).1

end MVCC.DeviceImage
