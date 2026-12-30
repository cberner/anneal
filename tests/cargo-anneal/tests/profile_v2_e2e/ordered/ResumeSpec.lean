-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapSpec
import ScanSpec
import SpliceTreeSpec

namespace InsertRun.Resume
open Spec Dispatch TreeEdit PageLog TreeFlow SpliceRun Trusted.MirAst

-- The saved leaf contributes only the local suffix to the splice.
-- The live upper bound can be in a different leaf.
def live (descending : Bool) (g : Flush.Gap) : State :=
  ⟨descending, g.earlier, g.left, g.run, g.right ++ g.later⟩

-- Model the choice in flush_insert_run when reseek is requested.
-- Take the key from the captured buffered_next reply, never the
-- opening successor. Otherwise use the receiver's previous_key.
noncomputable def target (p : Program) (r : Data) : Option (Gap Bytes) := do
  let .fields [_, _, previous, _, _] := r | none
  match ← call p ends 1 [r] with
  | .tagged 1 [.fields [.bytes k, _]] => some (.before k)
  | .tagged 0 [] =>
    let .tagged 1 [.bytes k] := previous | none
    some (.afterKey k)
  | _ => none

-- Any legal cut of the new tree at this key recovers precisely
-- the two visible sequences, even if a split moved the boundary.
def Restores (tb fixed : Bool) (c : Config) (db : Store) (h : Nat)
    (t : View) (s : State) :=
  let w : Scan.World :=
    ⟨c, db, cmp fixed, Scan.probes fixed c (cmp fixed), fun _ _ => true⟩
  ∃ atKey, target (program tb) s.repr = some atKey ∧
    Scan.LegalGap c atKey ∧ Scan.Cut w.cmp atKey s.before s.after ∧
    (∀ l r, t.rows = l ++ r → Scan.Cut w.cmp atKey l r →
      l = s.before ∧ r = s.after) ∧
    ∃ x, Scan.AtGap c db h t x s.before s.after ∧ Scan.Down w atKey t.root x

-- The splice and the new search use the same stored bytes, root
-- and height. Down checks the point probes on each page. The
-- mutable wrapper, allocation and failure paths remain external.
def Published (b : Batch) (fixed : Bool) (db : Store) (p : Page)
    (g : Flush.Gap) :=
  ∃ t, t.root = p ∧ readTree b.c db (Flush.height b + 1) p = some t ∧
    WellFormedTree b.c db (Flush.height b) t ∧
    t.rows.length = g.original.length + g.run.length ∧
    ∀ descending,
      let s := live descending g
      t.rows = s.rows ∧ ∀ tb, Restores tb fixed b.c db (Flush.height b) t s

def Law : Prop :=
  ∀ fixed (b : Batch) d db g, KeyOrder b.c (cmp fixed) → Point.Types fixed b.c →
    Separates b.c b.sep → b.Inputs d db → Flush.Cursor b d db g → b.SupplyFits d →
    ∃ x, b.crown.nodes = [x] ∧ b.Installed x.p ∧
      Commit b.c d db b.log (b.removed ++ visited b.below) fun after =>
        Stored b.c (final d b.log) after (Flush.height b) x.p g.result ∧
        Published b fixed after x.p g

end InsertRun.Resume
