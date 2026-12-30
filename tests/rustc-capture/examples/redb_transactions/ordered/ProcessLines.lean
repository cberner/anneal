-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimFrames
import SweepPlan

namespace MVCC.ProcessLines
open TypedCalls Unpersisted MirEvidenceUnpersistedMir

-- The snapshot contains one copied vector for each id, in key order.
-- A filter can change the allocation index for the next page, even
-- though the vector itself is independent of that index.
abbrev Rows := List (Nat × List Nat)

def collect (s : State) : List Nat → Callbacks.RowResult
  | [] => ⟨[], [], s⟩
  | p :: ps =>
    let r := collect (ClaimFrames.after s p) ps
    if s.pages p then { r with freed := p :: r.freed }
    else { r with kept := p :: r.kept }

def selected (lo hi : Nat) : List Isolation.Driver.Row → Rows
  | [] => []
  | r :: rs =>
    if r.key.id < hi ∧ decide (lo ≤ r.key.id) = true then
      (r.key.id, r.pages) :: selected lo hi rs
    else selected lo hi rs

def batch (rows : Rows) : Isolation.Driver.Loops.Batch :=
  ⟨rows.map Prod.snd, rows.map Prod.fst⟩

def result (s : State) : Rows → SweepPlan.Output
  | [] => ⟨[], [], s⟩
  | (_, ps) :: rows =>
    let r := collect s ps
    let t := result r.state rows
    ⟨r.freed ++ t.released, r.kept :: t.kept, t.state⟩

def append (x y : SweepPlan.Output) : SweepPlan.Output :=
  ⟨x.released ++ y.released, x.kept ++ y.kept, y.state⟩

structure Line where
  copy : Call
  visits : List ClaimFrames.Visit
  replace : Call

def path (keep : List Nat) := [Slots.bit keep.isEmpty, Slots.bit keep.isEmpty]

def Visits (s : State) : List Nat → List ClaimFrames.Visit → Prop
  | [], [] => True
  | p :: ps, t :: ts => ClaimFrames.Filter s p t ∧ Visits (ClaimFrames.after s p) ps ts
  | _, _ => False

def Bound (s : State) : Rows → List Line → Prop
  | [], [] => True
  | (_, ps) :: rows, a :: rest =>
    let r := collect s ps
    Uses body_copyData [] a.copy ∧ Visits s ps a.visits ∧
    Uses body_replaceData (path r.kept) a.replace ∧ Bound r.state rows rest
  | _, _ => False

def Tested (s : State) : List Nat → List ClaimFrames.Visit → Prop
  | [], [] => True
  | p :: ps, t :: ts => ClaimFrames.Applied s p t ∧ Tested (ClaimFrames.after s p) ps ts
  | _, _ => False

-- An empty vector removes the key from the map.
def update (keep : List Nat) : MirView.Service (Option (List Nat))
  | _, .call 2 _ [.field (.input 1) 3, .input 2] => some none
  | _, .call 5 _ [.field (.input 1) 3, .input 2, .input 3] => some (some keep)
  | x, _ => some x

def replacement (keep : List Nat) := if keep.isEmpty then none else some keep

def Seen (s : State) : Rows → List Line → Prop
  | [], [] => True
  | (_, ps) :: rows, a :: rest =>
    let r := collect s ps
    MirView.trace body_copyData [] = some a.copy.events ∧ Tested s ps a.visits ∧
    ReaderFrames.Completed a.replace (update r.kept) (some ps) (replacement r.kept) ∧
    Seen r.state rows rest
  | _, _ => False

def Law :=
  ∀ s, (∀ ps, Callbacks.row .deferred .data s ps = some (collect s ps)) ∧
    ∀ rows, (∃ ts, Bound s rows ts) ∧ (∀ ts, Bound s rows ts → Seen s rows ts) ∧
    ∀ tail, let out := result s rows
      SweepPlan.perform .deferred s (SweepPlan.tag .data (batch rows) ++ tail) =
        (SweepPlan.perform .deferred out.state tail).map (append out)

end MVCC.ProcessLines
