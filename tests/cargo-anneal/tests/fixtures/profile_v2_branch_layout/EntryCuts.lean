-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCutsSpec

namespace Direct.Cuts
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget
open TreeFlow.Rebuild (Grant)

variable {c : Config} {pick : Separator} {d e : Directory} {s : Store}

theorem Size.checked {b : Parts} {f : Size} (ok : f.Allowed c e b) :
    Finalize c e b (f.finish b).1 (f.finish b).2 := by
  cases f with
  | child x => exact .child x ok
  | short => exact .save ok
  | full g => exact .build ok.1 ok.2.1 g ok.2.2

theorem Buffers.checkedBranch {b : Parts} {gs : Buffers} (ok : gs.Branch c e b) :
    BranchGrants c e b (gs.branch b).1 (gs.branch b).2 := by
  cases gs with
  | one g => exact .one ok.1 g ok.2
  | two g h => exact .two ok.1 g h ok.2.1 ok.2.2

theorem Buffers.checkedLeaf {xs k} {gs : Buffers} (ok : gs.Leaf pick c e xs k) :
    LeafGrants c e xs (gs.leaf xs k).1 (gs.leaf xs k).2 ∧
      JoinedKeys pick xs (gs.leaf xs k).1 := by
  cases gs with
  | one g => exact ⟨.one ok.1 g ok.2, trivial⟩
  | two g h =>
    obtain ⟨big, first, second, key, between⟩ := ok
    exact ⟨.two big g h first second k key, between⟩

theorem Read.checked {w : Parent} {p : Page} {r : Reply} {a : Read}
    (ok : a.Allowed pick w p d s e r) :
    let v := a.apply w p
    Apply pick w p d s e r v.r v.rs v.ids := by
  cases a with
  | redirect q own g =>
    obtain ⟨eq, room⟩ := ok
    subst r
    exact .simple (.redirect q g own room)
  | drop f =>
    obtain ⟨eq, room⟩ := ok
    subst r
    exact .simple (.drop (Size.checked room))
  | inner page ps ks group gs f =>
    obtain ⟨eq, loc, image, keys, space, room⟩ := ok
    subst r
    cases group with
    | child x =>
      exact .inner page ps ks loc image keys
        (.child x (Buffers.checkedBranch space) (Size.checked room))
    | branch b =>
      exact .inner page ps ks loc image keys
        (.branch b (Buffers.checkedBranch space) (Size.checked room))
  | spare j page ys buf f =>
    obtain ⟨eq, loc, image, big, space, room⟩ := ok
    subst r
    exact .near j page ys loc image (.spare big buf space (Size.checked room))
  | merge j page ys gs k f =>
    obtain ⟨eq, loc, image, small, first, second, order, space, room⟩ := ok
    subst r
    obtain ⟨grants, key⟩ := Buffers.checkedLeaf space
    exact .near j page ys loc image
      (.merge small first second order grants key (Size.checked room))

theorem Path.checked {j : Job} {w : Path} (ok : w.Allowed pick j d s) :
    let v := w.up j
    j.Open d s ∧ Erase pick j d s v.t v.hs v.r v.rs v.ids := by
  induction w with
  | leaf => exact ⟨ok, .start ok⟩
  | branch w e lower ih =>
    obtain ⟨config, op, descent, reply⟩ := ok
    obtain ⟨base, erase⟩ := ih descent
    exact ⟨base, .step w config op erase (Read.checked reply)⟩

-- A buffer for a different page cannot discharge this allocation,
-- even when the extents and initial bytes happen to be identical.
theorem wrongPage {j : Job} {g : Grant} (different : g.p ≠ j.a.q) :
    ¬Space c e g (.leaf j) :=
  fun room => different room.1

theorem installed {r : Reply} {g : Grant} (room : Space c e g r) :
    Install c e r (install g r).1 (install g r).2 := by
  cases r with
  | empty => exact .empty
  | tree p => exact .tree p
  | child x => exact .child x
  | leaf j =>
    obtain ⟨equal, storage⟩ := room
    rw [equal] at storage
    rw [install, equal]
    exact .leaf j g.buf storage
  | branch b => exact .branch b g room

end Direct.Cuts
