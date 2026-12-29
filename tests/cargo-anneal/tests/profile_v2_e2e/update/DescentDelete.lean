-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentReports
import FrameDelete

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {b : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes} {g : Rebuild.Grant} {post : Post}

theorem missed {p : Driver.Search}
    (ret : Returns (Direct.Primitive.miss (f.input c cmp) d (db.read x)
      c h t.root k) p)
    (obs : Call.Missed db fixed b c post x h t k sum p) :
    Derived fixed c cmp pick db ⟨x, d, h, some t, sum⟩ f k none
      (Plan.missed c k p).q := by
  obtain ⟨ps, cut, ⟨⟨i, ran⟩, all⟩⟩ := obs
  refine ⟨.miss p, ret, ?_⟩
  apply sole (id := Site.descendDelete)
    (v := Driver.answer (subtree p.p) false) rfl rfl
  · exact ⟨i.1.reply :: i.1.children, ran.1.1, rfl⟩
  · intro ys rs path
    obtain ⟨forward, paid⟩ := path
    refine ⟨?_, paid⟩
    have same := answers ((Frame.connected cut _).mpr forward)
      ((Frame.connected cut _).mpr ran.1.1)
    rw [same, List.head?_cons, (all i ran).1.1]

theorem removed {j : RemovePath.Job} {w : Direct.Cuts.Path} {i : Nat}
    (ret : Returns (Direct.Primitive.delete (f.input c cmp) pick d (db.read x)
      c h t.root k true) (j, w, g))
    (obs : Call.Deleted db fixed b c pick post x d h t k sum j w g)
    (ids : j.a.ids = [i]) (row : j.xs[i]? = some (k, v)) :
    Derived fixed c cmp pick db ⟨x, d, h, some t, sum⟩ f k none
      (Plan.removed fixed c k (t.rows.length - 1) j w g i v).q := by
  obtain ⟨_, _, u, old, _, route, one, item, cut, acct, charges,
    ⟨⟨r, ran⟩, all⟩⟩ := obs
  obtain ⟨rfl, _⟩ := List.cons.inj (one.symm.trans ids)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (item.symm.trans row))
  let saved := Guard.payload c j.a.p j.a.page u old (Guard.source j)
  refine ⟨.cut saved route, ⟨j, w, g, u, old, ret, one, item, rfl, ⟨_, cut⟩, acct⟩, ?_⟩
  apply sole (id := Site.descendDelete)
    (v := Guard.reply (w.up j).r.arg saved) rfl rfl
  · refine ⟨r.visit.reply :: r.visit.children, ?_⟩
    have log := ran.1.1
    rw [(all r ran).1] at log
    exact log
  · exact fun ys rs path => (charges ys rs path).1

end Update.Descent
