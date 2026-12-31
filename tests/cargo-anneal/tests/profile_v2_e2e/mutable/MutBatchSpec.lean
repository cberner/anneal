-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHomeSpec
import MutDeleteSpec
import ResumeSpec

namespace MutCursor
open Spec TreeFlow SpliceRun
open Scan (Data ok absent present unit flag)

-- A run leaves the old tree and focus in place. Before flushing,
-- only the logical rows include the inserted entries.
structure Pending (a : Profile) (i : Image) (h : Home)
    (desc : Bool) (xs : List Entry) : Prop where
  valid : Valid a i
  anchored : Anchored a i h
  nonempty : xs ≠ []
  sorted : ordered a.cfg (h.live desc xs).rows

def frame (f : Frame) : Scan.Frame := ⟨f.p.parent, f.p.i⟩

-- The storage plan gives each saved page and index in bottom-up
-- order. Its directory must describe the tree at the start of the
-- run. Neither the split of the rows nor the child links are assumed.
def Original (a : Profile) (i : Image) (h : Home) (d : PageLog.Directory)
    (b : Batch) :=
  match h.focus, b.source with
  | none, none => True
  | some x, some o =>
    ∃ t, i.view = some t ∧ TreeEdit.Tracked d t ∧ o.root = t.root ∧
      o.count = t.rows.length ∧ o.leaf = x.tip.page ∧
      x.path = o.frames.reverse.map frame ∧
      ∀ f, f ∈ o.frames → ∀ k j, f.routes k j = true ↔ k = j ∨ a.cfg.lt k j
  | _, _ => False

structure Supply (a : Profile) (i : Image) (h : Home)
    (xs : List Entry) (b : Batch) (d : PageLog.Directory) : Prop where
  config : b.c = a.cfg
  sep : Separates b.c b.sep
  add : b.add = xs.length
  entries : b.entries = (h.gap xs).buffer
  source : Original a i h d b
  input : b.Inputs d i.db
  fits : b.SupplyFits d

-- Include the actual installation and the resulting readback. The
-- header and the resume search must use that root and that count,
-- even if a split has added levels above the saved path.
def Spliced (a : Profile) (i j : Image) (h : Home) (desc : Bool) (xs : List Entry)
    (b : Batch) (d : PageLog.Directory) :=
  TreeEdit.Flush.Cursor b d i.db (h.gap xs) ∧ b.Audit ∧ TreeEdit.Flush.Packed b ∧
  (∃ x t, b.crown.nodes = [x] ∧ b.Installed x.p ∧ j.view = some t ∧ t.root = x.p) ∧
  TreeEdit.Commit b.c d i.db b.log (b.removed ++ visited b.below) (fun db => db = j.db) ∧
  j.height = TreeEdit.Flush.height b ∧ Valid a j ∧ Installed a j (PageLog.final d b.log) ∧
  j.rows = (h.live desc xs).rows ∧ j.rows.length = i.rows.length + xs.length

end MutCursor
