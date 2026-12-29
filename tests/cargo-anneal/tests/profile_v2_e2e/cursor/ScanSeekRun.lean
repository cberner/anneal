-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanDescend

namespace Scan
open Spec

variable {w : World} {p : Page} {g : Gap Bytes} {x : Focus}

private def bodyTrace (w : World) (past : List Page) (p : Page) (old : Data)
    (g : Gap Bytes) (after : History) (out : Data) (path : List Frame) (leaf : Data) :=
  Trace w .seekBody (seekArgs p old g) (.live past) after out
    [.frames path, leaf, .resolver, .hint]

private theorem seek_body (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w g p x) (depth : x.path.length ≤ 128)
    (past : List Page) (old : Data) :
    (∃ done, bodyTrace w past p old g (.live done) (ok unit)
      x.path (present (leafValue x.tip))) ∨
    ∃ done q path, w.allow done q = false ∧
      bodyTrace w past p old g (.failed done q) (err (.failure q)) path old := by
  cases permit : w.allow past p with
  | false =>
    exact .inr ⟨past, p, [], permit, .fail permit (.done rfl)⟩
  | true =>
    let ⟨page, stored⟩ := down.stored
    have small : ([] : List Frame).length + x.path.length ≤ 128 := by
      rw [List.length_nil, Nat.zero_add]; exact depth
    cases descend width down [] (p :: past) small with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      exact .inl ⟨done, .fetch permit stored (.call proof rfl (.done rfl))⟩
    | inr fail =>
      let ⟨done, q, path, no, proof⟩ := fail
      exact .inr ⟨done, q, path, no,
        .fetch permit stored (.call proof rfl (.done rfl))⟩

-- Seek clears the previous error and path before invoking its closure.
-- On success even a previously failed cursor has the exact new focus.
theorem seek_to (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w g p x) (depth : x.path.length ≤ 128)
    (past : List Page) (pre : List Frame) (old : Data) (failed : Bool) :
    let args := [Data.mutable (cursorValue p pre old failed), gap g]
    (∃ done, Trace w .seek args (.live past) (.live done) (ok unit) [cursor p x]) ∨
    ∃ done q path, w.allow done q = false ∧
      Trace w .seek args (.live past) (.failed done q)
        (err (.failure q)) [cursorValue p path old true] := by
  cases seek_body width down depth past old with
  | inl ok =>
    let ⟨done, body⟩ := ok
    exact .inl ⟨done, .call body rfl
      (.call (latch_ok (cursor p x) unit) rfl (.done rfl))⟩
  | inr fail =>
    let ⟨done, q, path, no, body⟩ := fail
    exact .inr ⟨done, q, path, no, .call body rfl
      (.call (latch_failure p q path old) rfl (.done rfl))⟩

end Scan
