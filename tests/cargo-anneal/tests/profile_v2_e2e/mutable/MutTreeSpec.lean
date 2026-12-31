-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSeekSpec
import ScanSpec
import GapSpec

namespace MutCursor
open Spec
open Scan (Data absent ok)

structure Profile where
  fixed : Bool
  cfg : Config
  types : Point.Types fixed cfg
  order : KeyOrder cfg (InsertRun.cmp fixed)

noncomputable def Profile.cmp (a : Profile) := InsertRun.cmp a.fixed

structure Image where
  db : Store
  height : Nat
  view : Option View

def Image.rows (i : Image) := match i.view with
  | none => []
  | some t => t.rows

def Image.root (i : Image) := match i.view with
  | none => absent
  | some t => header t.root t.rows.length

def Valid (a : Profile) (i : Image) := match i.view with
  | none => True
  | some t => WellFormedTree a.cfg i.db i.height t ∧ t.rows.length < 2 ^ 64

abbrev Permit := List Page → Page → Bool

def reliable : Permit := fun _ _ => true

noncomputable def Profile.world (a : Profile) (db : Store) (allow : Permit) :
    Scan.World :=
  ⟨a.cfg, db, a.cmp, Scan.probes a.fixed a.cfg a.cmp, allow⟩

-- Complete paths index the two sides of the gap even at a page
-- boundary. Removing a row can invalidate the path, so a delayed seek
-- must establish this relation again before the next access.
inductive At (a : Profile) : Image → Data → List Entry → List Entry → Prop where
  | empty {db h} : At a ⟨db, h, none⟩ absent [] []
  | live {db h t x l r} (path : Scan.AtGap a.cfg db h t x l r) :
    At a ⟨db, h, some t⟩ (position x) l r

-- Reuse the projected descent on the same pages and gap. Its read-only
-- fetch closure carries a hint, while the mutable one supplies
-- PageHint::None. Both use the same resolver decisions and payloads.
def Path (w : Scan.World) (p : Page) (g : Gap Bytes) (after : Scan.History)
    (out : Data) (path : List Scan.Frame) :=
  Scan.Trace w .descend
    [.page p, Scan.gap g, .mutable (.frames []), .mutable Scan.fetcher]
    (.live [p]) after out [.frames path, Scan.fetcher]

inductive Arrived (a : Profile) (allow : Permit) (g : Gap Bytes) :
    Image → Data → List Event → Prop where
  | empty {db h} : Arrived a allow g ⟨db, h, none⟩ absent []
  | live {db h t x done} (root : allow [] t.root = true)
      (down : Scan.Down (a.world db allow) g t.root x)
      (trace : Path (a.world db allow) t.root g (.live done)
        (ok (Scan.leafValue x.tip)) x.path) :
    Arrived a allow g ⟨db, h, some t⟩ (position x) (descent t.root g x)

inductive Denied (a : Profile) (allow : Permit) (g : Gap Bytes) (e : Error) :
    Image → List Event → Prop where
  | root {db h} {t : View} (fail : allow [] t.root = false) :
    Denied a allow g e ⟨db, h, some t⟩ [get t.root e.result]
  | below {db h} {t : View} {past q path} (root : allow [] t.root = true)
      (fail : allow past q = false)
      (trace : Path (a.world db allow) t.root g (.failed past q)
        (Scan.err (.failure q)) path) :
    Denied a allow g e ⟨db, h, some t⟩
      [get t.root (ok (.page t.root)), descend t.root g e.result path]

def Split (a : Profile) (i : Image) (g : Gap Bytes) (l r : List Entry) :=
  i.rows = l ++ r ∧ Scan.Cut a.cmp g l r ∧
    ∀ u v, i.rows = u ++ v → Scan.Cut a.cmp g u v → u = l ∧ v = r

def Starts (a : Profile) (i : Image) (high : Bool) (b : Endpoint Bytes)
    (allow : Permit) :=
  ∃ pos l r log, Arrived a allow (boundary high b) i pos log ∧ At a i pos l r ∧
    Split a i (boundary high b) l r ∧ Open high i.root b (ok (clean i.root pos).live) log

structure Opening : Prop where
  -- Descent borrows the closure mutably for FnMut. The resolved body
  -- receives a shared reborrow of the closure.
  fetch : ∀ p v, Returns .fetch [.shared reader, .number p] v [] [get p v]
  success : ∀ a i, Valid a i → ∀ high b, Scan.Legal a.cfg b → Starts a i high b reliable
  progress : ∀ a i, Valid a i → ∀ high b, Scan.Legal a.cfg b → ∀ allow e,
    Starts a i high b allow ∨
      ∃ log, Denied a allow (boundary high b) e i log ∧ Open high i.root b e.result log

end MutCursor
