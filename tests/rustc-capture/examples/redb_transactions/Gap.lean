-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Lifetime
import GapCode

namespace MVCC.Isolation
open GapCode

variable {M : Type}

-- Nearest entry first on each side. The two lists partition the
-- in-order map. A bound before k includes equivalent keys on the
-- right, while one after k includes them on the left.
structure Gap where
  left : List Entry
  right : List Entry

namespace Gap

structure Seek where
  upper : Bool
  bound : Bound

-- A missing side is empty. An unbounded scan covers that whole side.
def bounds : Seek → Option Bound × Option Bound
  | ⟨false, .unbounded⟩ => (none, some .unbounded)
  | ⟨true, .unbounded⟩ => (some .unbounded, none)
  | ⟨false, .included k⟩ | ⟨true, .excluded k⟩ =>
    (some (.excluded k), some (.included k))
  | ⟨false, .excluded k⟩ | ⟨true, .included k⟩ =>
    (some (.included k), some (.excluded k))

def start (a : Api M) (m : M) (s : Seek) : Gap :=
  let limits := bounds s
  ⟨(limits.1.map fun b => a.scan m .unbounded b true).getD [],
   (limits.2.map fun b => a.scan m b .unbounded false).getD []⟩

-- The current traversal uses the retained root. M3 supplies the
-- initial positioning, the two directions including adjacent-leaf
-- normalization, and the entry bytes at the selected leaf offset.
def read (a : Api M) (store : Store) (r : Root) (s : Seek) (g : Gap) :=
  let limits := bounds s
  (match limits.1 with
   | none => g.left = []
   | some b => a.read store r (.scan .unbounded b true) (.rows g.left)) ∧
  (match limits.2 with
   | none => g.right = []
   | some b => a.read store r (.scan b .unbounded false) (.rows g.right))

def entry (g : Gap) (m : Motion) :=
  if m.back then g.left.head? else g.right.head?

def move (g : Gap) (m : Motion) : Gap :=
  match m, g.left, g.right with
  | .next, l, x :: r => ⟨x :: l, r⟩
  | .prev, x :: l, r => ⟨l, x :: r⟩
  | _, _, _ => g

def run (g : Gap) (m : Motion) :=
  (decode m).map (fun op => (g.entry op, g.move op))

def play (g : Gap) : List Motion → List (Option Entry)
  | [] => []
  | m :: ms => g.entry m :: play (g.move m) ms

def rows (g : Gap) := g.left.reverse ++ g.right

def Local :=
  (∀ g m, run g m = some (g.entry m, g.move m) ∧ (g.move m).rows = g.rows ∧
    (g.entry m = none ∨ m.moves = false → g.move m = g)) ∧
  ∀ (g : Gap), (g.entry .next ≠ none →
      (g.move .next).entry .prev = g.entry .next ∧ (g.move .next).move .prev = g) ∧
    (g.entry .prev ≠ none →
      (g.move .prev).entry .next = g.entry .prev ∧ (g.move .prev).move .next = g)

-- A single cursor has a stable name. Prior motions describe its
-- logical position, including changes of direction and peeks. Each
-- observation is through the store at its own boundary. An error
-- ends this sequence and gives no successful result or continuation.
inductive Tour (a : Api M) (x : World M) (i : Nat) (cursor : Handle) (s : Seek) :
    List Motion → List (Option Entry) → World M → Prop where
  | begin : Tour a x i cursor s [] [] x
  | call {ms out y es z t g result next} (m : Motion)
      (earlier : Tour a x i cursor s ms out y)
      (between : History a y es z) (has : z.owns i cursor t)
      (kind : cursor.kind = .cursor) (current : read a z.store t.root s g)
      (exec : run (ms.foldl move g) m = some (result, next)) :
      Tour a x i cursor s (ms ++ [m]) (out ++ [result]) z

def Law :=
  GapCode.Law ∧ Local ∧
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
    let visible := (replay a x es).visible
    ∀ cursor seek ms out z,
      Tour a y.acquire y.db.readers.next cursor seek ms out z →
      (∃ fs, History a y.acquire fs z) ∧
      out = play (start a visible.data seek) ms

end Gap
end MVCC.Isolation
