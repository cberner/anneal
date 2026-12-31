-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRangeSpec

namespace WalkProgress
open Spec Scan

-- Count calls, not time. There is one successful call per selected row,
-- not per key between the bounds or per page visited. A caller may stop
-- anywhere. After a denial, even an opposite-side call sees PreviousIo.
def Budget (w : World) (rows calls : Nat) (rs : List Reply) : Prop :=
  ∃ items : List Entry, ∃ tail : Nat, items.length + tail = calls ∧
    ((items.length ≤ rows ∧ (tail = 0 ∨ items.length = rows) ∧
      rs = items.map Reply.item ++ List.replicate tail .done) ∨
     (∃ past p n, w.allow past p = false ∧ items.length ≤ rows ∧ tail = n + 1 ∧
       rs = items.map Reply.item ++ .error p :: List.replicate n .previousIo))

-- The budget applies to the actual observed outputs. Neither successful
-- reads nor existence of a terminating execution are premises.
def Ranges (w : World) : Prop :=
  ∀ h source, Snapshot w h source → ∀ a b, Legal w.cfg a → Legal w.cfg b →
    ∀ ds : List Side, let xs := selectedRows w.cmp a b source
    ∃ v rs, ∃ raw : List Data, Starts w source a b v ∧ Executes w v (.live []) ds rs ∧
      Answers xs ds rs ∧ Budget w xs.length ds.length rs ∧
      (Reliable w → rs = normal xs ds) ∧
      raw.map (observeReply w) = rs.map some ∧
      ∀ u results, Starts w source a b u →
        (Calls w u (.live []) ds results ↔ results = raw)

-- A cursor is not an iterator. Advancing shortens the suffix but grows
-- the prefix, so reversing direction can visit the very same row again.
-- At an edge, None leaves the cursor in place. On error the path need
-- not remain valid and may not be reused as a successful continuation.
def Returns (w : World) (m : Method) (root : Page) (x : Focus)
    (past : List Page) (answer : Data) (y : Focus) : Prop :=
  (∃ done, Trace w m [.mutable (cursor root x)] (.live past) (.live done)
    (ok answer) [cursor root y]) ∨
  ∃ done q path, w.allow done q = false ∧
    Trace w m [.mutable (cursor root x)] (.live past) (.failed done q)
      (err (.failure q)) [cursorValue root path (present (leafValue x.tip)) true]

def Cursors (w : World) : Prop :=
  ∀ h t x l r, h ≤ 128 → AtGap w.cfg w.store h t x l r →
    x.path.length = h ∧ ∀ past,
    ((r = [] ∧ Returns w .forward t.root x past absent x) ∨
      ∃ e tail y g, r = e :: tail ∧ AtGap w.cfg w.store h t y (l ++ [e]) tail ∧
        Backed w g e ∧ Returns w .forward t.root x past (present g.data) y) ∧
    ((l = [] ∧ Returns w .backward t.root x past absent x) ∨
      ∃ e pre y g, l = pre ++ [e] ∧ AtGap w.cfg w.store h t y pre (e :: r) ∧
        Backed w g e ∧ Returns w .backward t.root x past (present g.data) y)

-- The reverse search can inspect at most h saved frames. At the pivot
-- it keeps a nonempty prefix, then descends strictly fewer than h more
-- branch levels. Crossing a leaf does not consume a row.
def Crossing (w : World) : Prop :=
  ∀ h t x l r, h ≤ 128 → AtGap w.cfg w.store h t x l r → ∀ (d : Side) past,
    ¬ (match d with | Side.front => x.tip.pos < x.tip.len | .back => 0 < x.tip.pos) →
    let args := [Data.mutable (.frames x.path), side d, .mutable fetcher]
    ((match d with | .front => r = [] | .back => l = []) ∧
      Swing w d x.path none ∧
      Trace w .moveLeaf args (.live past) (.live past) (ok absent) [.frames x.path, fetcher]) ∨
    ∃ a p y, Swing w d x.path (some (a, p)) ∧ Down w (edge d) p y ∧
      a.length + y.path.length = h ∧ y.path.length < h ∧
      AtGap w.cfg w.store h t (prepend a y) l r ∧
      ((∃ done, Trace w .moveLeaf args (.live past) (.live done)
        (ok (present (leafValue y.tip))) [.frames (a ++ y.path), fetcher]) ∨
       ∃ done q path, w.allow done q = false ∧
         Trace w .moveLeaf args (.live past) (.failed done q) (err (.failure q))
           [.frames path, fetcher])

def Law : Prop :=
  ∀ w : World, KeyOrder w.cfg w.cmp → Routing w.cfg w.cmp w.search →
    SeekLaw w ∧ Crossing w ∧ Cursors w ∧ Ranges w

end WalkProgress
