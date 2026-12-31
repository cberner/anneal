-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushSeekSpec
import WalkProgressLaws
import LookupHeight

namespace TableProgress.Flush
open Spec Point TableApi
open Dispatch (Data unit)

private theorem get (p t sum g e) :
    Seek p (rootAt t sum) g [seekFetch p t.root (err e)] (err e) absent :=
  ⟨rfl, .more 11 rfl (.done 13 rfl rfl)⟩

private theorem fail (p t sum g raw e) :
    Seek p (rootAt t sum) g (seekFetch p t.root (ok raw) :: seekDown p raw g (err e))
      (err e) absent := by
  refine ⟨rfl, .more 11 rfl ?_⟩
  refine .more 6 rfl ?_
  exact .done 18 rfl rfl

private theorem found (p t sum g raw leaf) :
    Seek p (rootAt t sum) g (seekFetch p t.root (ok raw) :: seekDown p raw g (ok leaf))
      (ok unit) (present (Pop.atLeaf leaf)) := by
  refine ⟨rfl, .more 11 rfl ?_⟩
  refine .more 6 rfl ?_
  exact .done 15 rfl rfl

private theorem seen {w g q x} (down : Scan.Down w g q x) :
    ∃ leaf, w.store x.tip.page = some leaf := by
  induction down with
  | tip stored _ _ => exact ⟨_, stored⟩
  | step _ _ _ _ _ _ ih => exact ih

-- A retry does not receive a completed seek, a resolver trace or fuel.
-- The new tree determines the path; its row count bounds the depth.
theorem refocus {w : Scan.World} {h t} (ord : KeyOrder w.cfg w.cmp)
    (route : Scan.Routing w.cfg w.cmp w.search) (base : WellFormedTree w.cfg w.store h t)
    (small : t.rows.length < 2 ^ 64) (g : Gap Bytes) (legal : Scan.LegalGap w.cfg g)
    (p sum fault) : ∃ z, Refocus w p h t sum g fault z := by
  have height := Nat.le_of_lt (Point.height base small)
  obtain ⟨x, l, r, contents, cut, atGap, down, _⟩ :=
    (WalkProgress.law w ord route).1 h t height base g legal [] none false []
  have depth := atGap.depth (w := w) height
  cases allowed : w.allow [] t.root with
  | false =>
    exact ⟨.denied (fault t.root), rfl, rfl, x, l, r, contents, cut, atGap, down, depth,
      .refused allowed (Scan.fetch_error allowed) (get ..)⟩
  | true =>
    obtain ⟨page, stored⟩ := down.stored
    have openPage := Scan.fetch_page allowed stored
    have room : ([] : List Scan.Frame).length + x.path.length ≤ 128 := by
      rw [List.length_nil, Nat.zero_add]; exact depth
    cases Scan.descend down [] [t.root] room with
    | inl ok =>
      obtain ⟨done, step⟩ := ok
      obtain ⟨leaf, load⟩ := seen down
      exact ⟨.moved (Pop.atLeaf (located x leaf)), rfl, rfl, x, l, r, contents, cut, atGap, down, depth,
        .positioned stored load openPage step (found ..)⟩
    | inr bad =>
      obtain ⟨done, q, path, no, step⟩ := bad
      exact ⟨.denied (fault q), rfl, rfl, x, l, r, contents, cut, atGap, down, depth,
        .interrupted stored openPage no step (fail ..)⟩

end TableProgress.Flush
