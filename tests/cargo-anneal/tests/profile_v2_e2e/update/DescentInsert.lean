-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentReports
import PublishInsert

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {b : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes} {g : Rebuild.Grant} {post : Post}

theorem insert {w : Direct.Reads.Path}
    (ret : Returns (Direct.Primitive.insert (f.input c cmp) pick d (db.read x)
      c h t.root sum k v) (w, g))
    (obs : Call.Inserted db fixed b c post x d h t w g) :
    Derived fixed c cmp pick db ⟨x, d, h, some t, sum⟩ f k (some v)
      (Plan.insert t.rows.length w g).q := by
  obtain ⟨ps, sent, layers, _, _, ⟨⟨i, ran⟩, all⟩⟩ := obs
  obtain ⟨es, entered, full⟩ := Frame.fromRoot sent
  refine ⟨.put (Publish.context w) ps es, ?_, ?_⟩
  · exact ⟨w, g, ret, rfl, sent, layers, entered⟩
  apply sole (insertEvent _ _ _) rfl
  · exact ⟨i.visit.reply :: i.visit.children,
      (entered.nested _).mpr ((full _).mpr ran.1.1),
      Publish.issued sent layers _ ran.1.1⟩
  · intro ys rs path
    obtain ⟨nested, payments⟩ := path
    have report := (entered.nested _).mp nested
    have actual := Publish.issued sent layers _ ((full _).mp report)
    obtain ⟨_, ret, value, _⟩ := all i ran
    refine ⟨?_, Option.some.inj (payments.symm.trans actual)⟩
    rw [answers report ((full _).mpr ran.1.1), List.head?_cons, ret.1, value]

end Update.Descent
