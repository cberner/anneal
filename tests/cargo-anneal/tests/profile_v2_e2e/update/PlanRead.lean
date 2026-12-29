-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanRun
import PlanDeleteSpec

namespace Update.Plan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type} {a : Trial σ τ} {c : Config} {fixed : Bool}
    {out : Out} {cmp : Compare}

-- In the absence of a header, the resulting tree must actually be
-- empty. In particular the count cannot be inferred from the caller's
-- input count alone when the last leaf disappears.
theorem measured {s height t k v prior store root n}
    (effect : Output fixed c cmp s height t k v prior store root n) :
    Memory.size (Trial.headerAt root n) = n := by
  cases root with
  | some => rfl
  | none =>
    obtain ⟨_, tree, eq, len, _⟩ := effect
    cases tree with
    | none => exact len
    | some => cases eq

theorem Trial.seen {old root n owed}
    (observed : a.Observed fixed out)
    (saved : (a.result out).Reads fixed (a.db.read a.held) old)
    (head : (a.result out).header = some (RemovePath.endRoot n root))
    (size : Memory.size (Trial.headerAt root n) = n)
    (due : Memory.owed a.raw.pages out = some owed) :
    a.Seen old root n owed out := by
  have eq : RemovePath.endRoot n root = Memory.encode (Trial.headerAt root n) := by
    cases root <;> rfl
  rw [eq] at head
  obtain ⟨read, count⟩ := observed.2.1 _ head
  exact ⟨observed.1 _ saved, read, count.trans (congrArg some size), due⟩

theorem noRemoval {old stock pages} {w : Direct.Reads.Path} {r : Machine.Result}
    (releases : Memory.Releases pages r) (saved : r.Reads fixed stock old)
    (passive : Replaced fixed w old r) :
    Memory.owed pages r.out = some none := by
  cases old with
  | none => exact releases.1 saved
  | some v =>
    obtain ⟨got, _, quiet⟩ := passive v rfl
    let t := w.tip
    let kind := Guard.which t.own w.base.2
    have eq := releases.2 t.a.c t.a.p t.a.page t.x.i v kind got
    have clear : Memory.due t.a.c t.a.p t.x.i kind = none := by
      cases h : kind with
      | pending => exact False.elim (quiet h)
      | _ => rfl
    exact eq.trans (congrArg some clear)

theorem Trial.noDebt {old} {w : Direct.Reads.Path}
    (observed : a.Observed fixed out)
    (saved : (a.result out).Reads fixed (a.db.read a.held) old)
    (passive : Replaced fixed w old (a.result out)) :
    Memory.owed a.raw.pages out = some none :=
  noRemoval observed.2.2 saved passive

end Update.Plan
