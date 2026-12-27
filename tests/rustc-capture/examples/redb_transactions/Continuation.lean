-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Extraction

namespace MVCC.Isolation.Driver
open Reclaim

-- The iterator groups consecutive pagination keys before reporting
-- processed transaction ids. Even an empty page list contributes an id.
def reportedIds (group : Bool) (hi : Nat) (last : Option Nat) : List Row → List Nat
  | [] => []
  | r :: rs =>
    if r.key.id < hi then
      let rest := reportedIds group hi (some r.key.id) rs
      if last = some r.key.id ∧ group = true then rest else r.key.id :: rest
    else reportedIds group hi last rs

def ids := reportedIds true

def transactions (w : Window) (purge : Nat) (rows : List Row) :=
  ids (high w (.after purge)) none rows

variable {M : Type}

-- The primary is already visible. A failed service keeps every
-- effect up to that point. It cannot roll back the primary.
def interrupted (x : World M) (j : Work) :=
  discard x (Writers.start x.db) (.before .deferred) j.disk

def PartialWork (a : Api M) (x : World M) (purge : Nat) (j : Work) (xs : List Nat) :=
  ∃ present, Cleanup a.config
    (prepare x (Writers.start x.db) a (.epilogue purge) present) x.work j xs

inductive Failure : Outcome.Job → Prop where
  | flush : Failure .flush
  | store : Failure .store
  | checksum : Failure .checksum
  | barrier (system : Root) (stored : Bool) (pin : ReturnCode.Pin) :
      Failure (.save system true stored pin)

-- Service replies following a successful extraction. The caller can
-- supply an arbitrary unused continuation on the empty path. The page
-- list here is the one computed by the scan, in callback order.
inductive Continue (a : Api M) (x : World M) (purge : Nat) (processed : List Nat) :
    List Nat → Outcome.Job → World M → Prop where
  | idle (job) : Continue a x purge processed [] job x
  | error {j p ps job} (stop : Failure job)
      (ops : PartialWork a x purge j (p :: ps)) :
      Continue a x purge processed (p :: ps) job (interrupted x j)
  | save (b : Flush) (pin : ReturnCode.Pin) (idsMatch : b.processed = processed)
      (ready : Prepared a x.start (Writers.start x.db) (.epilogue purge) b) :
      Continue a x purge processed b.extracted
        (.save b.system false b.stored.system pin)
        (install x.start (Writers.start x.db) (.epilogue purge) b pin.failed)

-- Extraction can fail between rows. The callback loop itself is
-- infallible once pages() has succeeded. Use the post-publication pins
-- and the pre-publication savepoint horizon. An absent table supplies
-- the empty row sequence.
inductive Post (a : Api M) (x : World M) (purge : Nat) :
    Outcome.Sweep → World M → Prop where
  | failed {rows j xs} (table : Decoded x.disk rows)
      (part : ∃ before rest, rows = before ++ rest ∧ xs = pages x.window purge before)
      (ops : PartialWork a x purge j xs) :
      Post a x purge (.extract (bounded purge)) (interrupted x j)
  | scanned {rows job y} (table : Decoded x.disk rows)
      (services : Continue a x purge (transactions x.window purge rows)
        (pages x.window purge rows) job y) :
      Post a x purge (select purge job (pages x.window purge rows)) y

def primary (x : World M) (w : Draft M) (b : Flush) :=
  complete x (.normal .immediate) b false (install x w (.normal .immediate) b false)

def Chosen (x : World M) (purge : Nat) (e : Writers.End) :=
  let required := Needs x.window purge x.disk
  (∀ system failed, e = .epilogue system failed → required) ∧
  (Writers.invalidate e = false →
    (e = .installed .immediate false ↔ ¬required) ∧
    ((∃ system, e = .epilogue system false) ↔ required))

-- This law concerns the second call even on an otherwise failing
-- commit. A successful first memory call on an ordinary writer has no
-- service reply that simply disables the post-commit pass.
def PostLaw :=
  ∀ M (a : Api M) x w b cfg sweep z, x.active w →
    Prepared a x w (.normal .immediate) b →
    let y := primary x w b
    fits (fresh y.db) → Post a y x.tracker.saves.horizon sweep z →
    let e := (Outcome.Request.write cfg sweep).expected
    Chosen y x.tracker.saves.horizon e ∧ Exit a x (b.close w) e z

end MVCC.Isolation.Driver
