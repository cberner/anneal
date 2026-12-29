-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanBasic
import FieldBounds

namespace Scan
open Spec

variable {w : World} {log : History} {g : Guard} {e : Entry}

theorem bounds (a b : Endpoint Bytes) :
    Trace w .boundsEmpty [.shared (bound a), .shared (bound b)] log log
      (flag (inverted w.cmp a b)) [] := by
  cases a <;> cases b <;> exact .done rfl

theorem key_bytes (backed : Backed w g e) :
    Trace w .keyBytes [.shared g.data] log log (query e.1) [] := by
  let ⟨page, xs, i, stored, fields, _, _, key, _⟩ := backed
  rw [← key.bytes]
  exact .memory stored fields.header.kind
    (.check ⟨key.start_le_stop, key.bound⟩ (.done rfl))

theorem within_front (root lo left right : Data) (b : Endpoint Bytes) (backed : Backed w g e) :
    Trace w .within [.shared (range root lo (bound b) left right false),
      .shared g.data, side .front] log log
      (flag (earlier w.cmp e (upper b))) [] := by
  cases b with
  | unbounded => exact .call (key_bytes backed) rfl (.done rfl)
  | included k =>
    have same : earlier w.cmp e (upper (.included k)) = isLe (w.cmp e.1 k) := by
      dsimp only [upper, earlier]
      cases w.cmp e.1 k <;> rfl
    rw [same]
    exact .call (key_bytes backed) rfl (.done rfl)
  | excluded k =>
    have same : earlier w.cmp e (upper (.excluded k)) = isLt (w.cmp e.1 k) := by
      dsimp only [upper, earlier]
      cases w.cmp e.1 k <;> rfl
    rw [same]
    exact .call (key_bytes backed) rfl (.done rfl)

theorem within_back (root hi left right : Data) (a : Endpoint Bytes) (backed : Backed w g e) :
    Trace w .within [.shared (range root (bound a) hi left right false),
      .shared g.data, side .back] log log
      (flag (!earlier w.cmp e (lower a))) [] := by
  cases a with
  | unbounded => exact .call (key_bytes backed) rfl (.done rfl)
  | included k =>
    have same : (!earlier w.cmp e (lower (.included k))) = isGe (w.cmp e.1 k) := by
      dsimp only [lower, earlier]
      cases w.cmp e.1 k <;> rfl
    rw [same]
    exact .call (key_bytes backed) rfl (.done rfl)
  | excluded k =>
    have same : (!earlier w.cmp e (lower (.excluded k))) = isGt (w.cmp e.1 k) := by
      dsimp only [lower, earlier]
      cases w.cmp e.1 k <;> rfl
    rw [same]
    exact .call (key_bytes backed) rfl (.done rfl)

theorem pick_root (p : Page) :
    Trace w .pickRoot [.closure .pickRoot [], header p] log log (.number p) [] :=
  .done rfl

private theorem from_absent (a b : Endpoint Bytes) :
    Trace w .fromBounds [bound a, bound b, absent, .resolver, .hint]
      log log (ok empty) [] :=
  .call empty_range rfl (.done rfl)

theorem absent_root (a b : Endpoint Bytes) :
    Trace w .rangeBounds [table none, bound a, bound b]
      log log (ok empty) [] := by
  exact .call (from_absent a b) rfl (.done rfl)

private theorem from_present (p : Page) (a b : Endpoint Bytes) :
    Trace w .fromBounds [bound a, bound b, present (.number p), .resolver, .hint]
      log log (ok (if inverted w.cmp a b then empty else opened p a b .pending .pending))
      [] := by
  have test := bounds (w := w) (log := log) a b
  cases eq : inverted w.cmp a b with
  | false =>
    rw [eq] at test
    exact .call test rfl (.done rfl)
  | true =>
    rw [eq] at test
    exact .call test rfl (.call empty_range rfl (.done rfl))

theorem range_bounds (p : Page) (a b : Endpoint Bytes) :
    Trace w .rangeBounds [table (some p), bound a, bound b]
      log log (ok (if inverted w.cmp a b then empty else opened p a b .pending .pending))
      [] := by
  exact .call (pick_root p) rfl
    (.call (from_present p a b) rfl (.done rfl))

end Scan
