-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRangeSpec
import ScanUnique

namespace Scan
open Spec

variable {w : World} {v : Data} {log : History} {ds : List Side}
variable {rs : List Reply} {raw : List Data} {source : Option View} {a b : Endpoint Bytes}

theorem deterministic (w : World) : Deterministic w := by
  intro _ _ _ _ _ _ _ _ _ one two
  exact Reached.unique one two

theorem Backed.observation {g : Guard} {e : Entry} (backed : Backed w g e) :
    observeReply w (returnedItem g) = some (.item e) := by
  let ⟨page, _, _, stored, _, _, _, key, value⟩ := backed
  unfold returnedItem present ok Guard.data Guard.key Guard.value unit
  rw [observeReply, stored]
  have bounds : g.keyLo ≤ g.keyHi ∧ g.keyHi ≤ page.length ∧
      g.valueLo ≤ g.valueHi ∧ g.valueHi ≤ page.length :=
    ⟨key.start_le_stop, key.bound, value.start_le_stop, value.bound⟩
  change (if g.keyLo ≤ g.keyHi ∧ g.keyHi ≤ page.length ∧
      g.valueLo ≤ g.valueHi ∧ g.valueHi ≤ page.length then
    some (Reply.item ((page.drop g.keyLo).take (g.keyHi - g.keyLo),
      (page.drop g.valueLo).take (g.valueHi - g.valueLo))) else none) = _
  rw [ite_eq_left bounds, key.bytes, value.bytes]

private theorem actual (run : Executes w v log ds rs) :
    ∃ raw, Calls w v log ds raw ∧ raw.map (observeReply w) = rs.map some := by
  induction run with
  | stop => exact ⟨[], .stop, rfl⟩
  | item backed call _ ih =>
    let ⟨raw, calls, rows⟩ := ih
    refine ⟨_, .more call.1 calls, ?_⟩
    rw [List.map_cons, backed.observation, rows, List.map_cons]
  | done call _ ih | failed _ call _ ih | previousIo call _ ih =>
    let ⟨raw, calls, rows⟩ := ih
    refine ⟨_, .more call.1 calls, ?_⟩
    rw [List.map_cons, rows]
    rfl

private theorem unique (run : Calls w v log ds raw) :
    ∀ {other}, Calls w v log ds other → other = raw := by
  induction run with
  | stop => intro _ other; cases other; rfl
  | more call _ ih =>
    intro _ other
    cases other with
    | more call' rest =>
      let ⟨value, writes, history⟩ := deterministic w call call'
      cases value
      cases history
      cases (List.cons.inj writes).1
      rw [ih rest]

theorem Executes.observed (run : Executes w v (.live []) ds rs)
    (start : Starts w source a b v) :
    ∃ raw, raw.map (observeReply w) = rs.map some ∧
      ∀ u results, Starts w source a b u →
        (Calls w u (.live []) ds results ↔ results = raw) := by
  let ⟨raw, calls, replies⟩ := actual run
  refine ⟨raw, replies, ?_⟩
  intro u results start'
  have eq := (deterministic w start start').1
  cases eq
  exact ⟨unique calls, fun same => by rw [same]; exact calls⟩

end Scan
