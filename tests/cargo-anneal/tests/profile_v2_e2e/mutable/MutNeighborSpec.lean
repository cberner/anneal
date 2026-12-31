-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHomeSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

def keyBytes (g : Scan.Guard) (e : Entry) : Event :=
  ⟨.keyBytes, [.shared (ref g)], Scan.query e.1, []⟩

def neighbor : Side → List Entry → List Entry → Option Entry
  | .right, _, r => r.head?
  | .left, l, _ => l.getLast?

-- open_insert_run first reads the successor and then the predecessor.
-- The second peek leaves a nonempty local prefix whenever one exists
-- anywhere in the tree. This is essential for a later peek_prev.
inductive Sample (a : Profile) (i : Image) (allow : Permit) (side : Side)
    (pos : Data) (l r : List Entry) : Data → List Event → Prop where
  | endTree {log} (spent : side.spent l r)
      (visit : Visit a i allow side pos pos (ok (flag false)) log) :
    Sample a i allow side pos l r pos log
  | row {x e g log} (visit : Visit a i allow side pos (position x) (ok (flag true)) log)
      (has : side.has x) (fits : x.tip.len < 65536)
      (matchRow : neighbor side l r = some e)
      (read : Reads a i x (side.slot x) g e) :
    Sample a i allow side pos l r (position x)
      (log ++ [entryRef x (side.slot x) g, keyBytes g e])

def OpenedRun (a : Profile) (i : Image) (allow : Permit) (pos : Data)
    (l r : List Entry) (desc : Bool) (h : Home) (log : List Event) :=
  Anchored a i h ∧ h.front = l ∧ h.back = r ∧
  ∃ mid first second, Sample a i allow .right pos l r mid first ∧
    Sample a i allow .left mid l r h.pos second ∧
    log = first ++ (second ++ prefixLog a h desc)

inductive OpenFault (a : Profile) (i : Image) (allow : Permit) (pos : Data)
    (l r : List Entry) (e : Error) : Data → List Event → Prop where
  | right {next log} (fail : Visit a i allow .right pos next e.result log) :
    OpenFault a i allow pos l r e next log
  | left {mid first next log} (peek : Sample a i allow .right pos l r mid first)
      (fail : Visit a i allow .left mid next e.result log) :
    OpenFault a i allow pos l r e next (first ++ log)

def Normalizing : Prop :=
  ∀ a i, Valid a i → ∀ pos l r, At a i pos l r → ∀ allow desc (e : Error),
    (∃ h log, OpenedRun a i allow pos l r desc h log ∧
      Returns .openRun [.mutable (clean i.root pos).cursor, direction desc] accepted
        [(h.cursor i desc []).cursor] log) ∨
    ∃ next log, OpenFault a i allow pos l r e next log ∧
      Returns .openRun [.mutable (clean i.root pos).cursor, direction desc] e.result
        [(clean i.root next).cursor] log

end MutCursor
