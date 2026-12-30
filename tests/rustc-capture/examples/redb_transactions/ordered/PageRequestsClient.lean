-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRequests
import TableProof
import FeedObserved
import PageSequence
import Lex
import PlanErase

namespace MVCC.PageRequests
open Spec PageLog TreeEdit TreeFlow Update.Machine
open Direct.Primitive (Returns)

variable {c : Config} {db : Direct.Backend PageEvents.Version} {x : PageEvents.Version}
  {d : Directory} {h : Nat} {t : View} {sum : BitVec 128}
  {a : Update.Feed.Supply} {k v : Bytes} {q : Schedule}

theorem insert (law : Direct.InsertBytes Direct.Calls.insertBytes c (byteSeparator none))
    (ready : Update.Table.Ready db c ⟨x, d, h, some t, sum⟩)
    (answer : Returns (Update.Table.respond false c compareBytes (byteSeparator none)
      db ⟨x, d, h, some t, sum⟩ a k (some v)) q) : Prepared c d q.requests := by
  have success : Direct.Primitive.Success (Direct.Primitive.insert (a.input c compareBytes)
      (byteSeparator none) d (db.read x) c h t.root sum k v) :=
    (answer (fun _ => True)).mpr trivial
  obtain ⟨w, g, returned, allowed, space, cfg, root, last, _⟩ :=
    Direct.Primitive.ofInsert _ _ _ _ _ _ _ _ _ _ success
  have base := (ready.start (t := t) rfl).1
  have put := (Direct.Reads.Path.checked true PageLog.law (cfg.symm ▸ base.1) allowed).1
  rw [last] at put
  obtain ⟨_, _, _, _, _, verified⟩ :=
    law.2 _ _ _ _ _ _ _ _ _ _ base cfg root put (Direct.Reads.Up.checked space)
  apply (answer (fun r => Prepared c d r.requests)).mp
  exact (returned (fun z =>
    Prepared c d (Update.Plan.insert t.rows.length z.1 z.2).q.requests)).mpr verified.1.1

theorem remove (law : Direct.DeleteKey Direct.Calls.deleteBytes c (byteSeparator none))
    (order : KeyOrder c compareBytes)
    (ready : Update.Table.Ready db c ⟨x, d, h, some t, sum⟩)
    (space : Update.Table.Space false c compareBytes (byteSeparator none)
      db ⟨x, d, h, some t, sum⟩ a k none)
    (answer : Returns (Update.Table.respond false c compareBytes (byteSeparator none)
      db ⟨x, d, h, some t, sum⟩ a k none) q) : Prepared c d q.requests := by
  obtain ⟨base, limits⟩ := ready.start (t := t) rfl
  apply (answer (fun r => Prepared c d r.requests)).mp
  by_cases gone : lookup k t.rows = none
  · obtain ⟨path, ret, _⟩ := Direct.Primitive.ofMiss (a.input c compareBytes) _ _ _ _ _ _
      (Update.Feed.misses order base.1.2.2 base.image gone)
    exact Or.inl ((ret (fun p => Prepared c d (Update.Plan.missed c k p).q.requests)).mpr trivial)
  obtain ⟨_, reserve⟩ := space
  obtain ⟨j, w, g, ret, allowed, room, cfg, root, single, _, _, slot, _⟩ :=
    Direct.Primitive.ofDelete _ _ _ _ _ _ _ _ _
      (Update.Feed.shrinks order base limits gone (reserve gone))
  obtain ⟨_, _, _, _, _, _, _, verified, _⟩ :=
    law.2.2 j _ _ _ _ _ _ _ _ _ sum.toNat _ _ k base cfg root (Update.small base)
      single slot (Direct.Cuts.Path.checked allowed).2 (Direct.Cuts.installed room)
  obtain ⟨i, value, pos, row⟩ := slot
  refine Or.inr ((ret (fun z => ∃ plan,
    Update.Plan.delete false c k t.rows.length z.1 z.2.1 z.2.2 = some plan ∧
    Prepared c d plan.q.requests)).mpr ?_)
  exact ⟨_, Update.Plan.selected pos row, verified.1⟩

end MVCC.PageRequests
