-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutReadSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

-- Removing either neighbor leaves the same split once the guard is
-- released. A later seek uses the copied key in the new tree.
inductive Remove : Side → List Entry → List Entry → Entry →
    List Entry → List Entry → Prop where
  | next {l e r} : Remove .right l (e :: r) e l r
  | prev {l e r} : Remove .left (l ++ [e]) r e l r

def reseeking (root : Data) (key : Bytes) : State :=
  ⟨root, absent, absent, present (.vector key), false⟩

def copied (x : Scan.Focus) (n : Nat) (key : Bytes) : Event :=
  ⟨.keyData, [.shared (Scan.leafValue x.tip), .bits n], .vector key, []⟩

def pop (root : Data) (x : Scan.Focus) (n : Nat) (reply next : Data) : Event :=
  ⟨.pop, [.mutable (.shared root), .page x.tip.page, .frames x.path, .bits n],
    reply, [.shared next]⟩

def popLog (i : Image) (x : Scan.Focus) (n : Nat) (e : Entry)
    (reply next : Data) :=
  [copied x n e.1, pop i.root x n reply next]

-- Everything up to the actual page edit. The chosen row comes from
-- the tip and index used by both key_data and pop_leaf_entry.
structure Selected (a : Profile) (i : Image) (allow : Permit) (d : Side)
    (pos : Data) (l r : List Entry) (t : View) (x : Scan.Focus) (e : Entry)
    (u v : List Entry) (log : List Event) : Prop where
  view : i.view = some t
  visit : Visit a i allow d pos (position x) (ok (flag true)) log
  here : Scan.AtGap a.cfg i.db i.height t x l r
  has : d.has x
  step : Remove d l r e u v
  row : Scan.ReadsRow a.cfg i.db x.tip (d.slot x) e

end MutCursor
