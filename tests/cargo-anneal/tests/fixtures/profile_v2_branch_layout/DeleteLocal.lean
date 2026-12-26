-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteSlot

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

variable {f : Slot} {w : Parent} {p q : Page} {t : View}
  {d e : Directory} {pins : List Page} {h : Nat}
  {xs : List Entry} {g : Rebuild.Grant} {own : Bool}
  {r u : Reply} {ts : List Request}

theorem Context.redirect (a : Context f w p d e pins h t)
    (tr : Transitive w.c) (sub : xs.Sublist f.v.rows)
    (put : At w.c e (w.parent :: pins) h q xs) :
    Forest w.c e (w.parent :: pins) h (w.a.ps.set w.i q) w.a.ks
      (f.surround xs) := by
  rw [← a.link.pages, ← a.link.index, ← a.link.keys]
  exact a.opened.redirect tr a.kept put (fun _ m => .inl (sub.subset m))

private theorem applyRedirect (a : Context f w p d e pins h t)
    (tr : Transitive w.c) (sub : xs.Sublist f.v.rows)
    (put : At w.c e (w.parent :: pins) h q xs)
    (space : copied (patch w p q g) e own g.buf) :
    At w.c (final e (updates (patch w p q g) own g.buf)) pins (h + 1)
      ((patch w p q g).returned own) (f.surround xs) := by
  have changed := a.redirect tr sub put
  unfold updates Redirect.returned Redirect.requests Redirect.copied
  cases same : (patch w p q g).same with
  | true =>
    have eq : q = p := ((patch w p q g).skip.mp same).1
    rw [eq, ← a.link.pages, ← a.link.index, ← a.link.child, a.opened.unchanged,
      a.link.pages] at changed
    exact changed.forget.branch a.old a.off
  | false =>
    cases own with
    | true => exact changed.overwrite a.off
    | false =>
      have store := space (by rw [Redirect.copied, same]; rfl)
      exact (changed.allocate a.held store.1).unpin

theorem Context.simple (a : Context f w p d e pins h t)
    (tr : Transitive w.c) (sub : xs.Sublist f.v.rows)
    (result : Returned w.c e (peer w :: w.parent :: pins) h xs r)
    (act : Local w p e r u ts) :
    Returned w.c (final e ts) pins (h + 1) (f.surround xs) u := by
  cases act with
  | redirect q g own space =>
    have installed : At w.c e (w.parent :: pins) h q xs :=
      (At.single result).forget.only
    exact applyRedirect (g := g) (own := own) a tr sub installed space
  | drop action =>
    rw [SpliceRun.finalApp, result.2]
    exact (Returned.finish a.held (a.without tr) action).unpin

end TreeEdit
