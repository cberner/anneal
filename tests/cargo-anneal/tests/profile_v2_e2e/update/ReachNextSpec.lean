-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachSpec
import EntryCheckSpec

namespace Update.Reach
open Spec TreeFlow TreeEdit PageLog

-- Continue in the real directory, including any unrelated trees.
-- The page backend must reach these bytes and track this directory
-- on every successful replay. With an empty root the next operation
-- can start with the same input contract as a new table.
def Ready (c : Config) (d : Directory) (s : Store) (writes : List Request)
    (root : Option Child) :=
  let e := final d writes
  ∃ db, PageLog.execute c s writes = some db ∧ Direct.Settles c d s writes db ∧
    RemovePath.Inputs c e db ∧
    ∀ x, root = some x → ∃ h t, t.root = x.1 ∧
      readTree c db (h + 1) x.1 = some t ∧ Starts c e db h t ∧ Limits e t

def AfterFirst (c : Config) :=
  ∀ d s q buf k v, RemovePath.Inputs c d s → Grow.Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    Ready c d s [Grow.singleton q buf k v] (some (q, stale))

def AfterInsert (c : Config) (pick : Separator) :=
  ∀ d s h t (a : Grow.Source) r rs ids x ts,
    Starts c d s h t → Limits d t → a.c = c → a.p = t.root →
    Put pick d s a true r rs ids → Cascade.Root c r (final d rs) x ts →
    Ready c d s (rs ++ ts) (some x)

def AfterDelete (c : Config) (pick : Separator) :=
  ∀ (j : RemovePath.Job) d s h v (t : Driver.Search) hs r rs ids root ts,
    Starts c d s h v → Limits d v → j.a.c = c → t.p = v.root → h < 2 ^ 64 →
    Erase pick j d s t hs r rs ids → RemovePath.Install c (final d rs) r root ts →
    Ready c d s ((rs ++ ts) ++ j.pending) root

-- No assumption on the provenance of the new separators. Once the
-- initial pages meet the bounds, each successful edit preserves them.
def Continues : Prop :=
  ∀ c cmp, KeyOrder c cmp → ∀ pick, Separates c pick →
    AfterFirst c ∧ AfterInsert c pick ∧ AfterDelete c pick

end Update.Reach
