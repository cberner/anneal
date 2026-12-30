-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPoolProof
import GrantFrames
import ReservationClient
import RegionScanClient

namespace MVCC.GrantFrames.Client
open Reservation.Client (empty allocated)
open BitmapPool.Client (full)

def begin := Reclaim.Work.start ⟨⟨empty, []⟩, fun _ => none⟩ 1
def init : MemoryOps.State := ⟨full, [], Shards.empty, .track [], [], [], []⟩

open BitmapOps TakePlan
open TakePlan.Client (flat small)

def extend (p : M1.Page) := BitmapOps.put full p false

theorem only {p q} (free : used (extend p) q = false) : q = p := by
  rcases BitmapPool.comparePage q p with eq | eq
  · exact eq
  rw [extend, different _ _ _ _ eq] at free
  cases free

-- One growth with a single fresh extent. Compute both searches
-- from the same free bit, including the optimistic region plane.
theorem singleRetry {n} {r : MergePlan.Region} (policy : Bool)
    (length : r.pages ≤ 64) (region : (Pages.page n).region < 64)
    (size : MergePlan.Fits r (Pages.page n))
    (highest : policy = true → r.top = (Pages.page n).order) :
    ∃ hints, Retry (extend (Pages.page n)) policy (Pages.page n)
      (BitmapOps.put (extend (Pages.page n)) (Pages.page n) true) [] hints r := by
  let p := Pages.page n
  let a := extend p
  have valid : Input r a p.region flat := by
    apply small length size.2.2.1
    intro q _ free
    rw [only free]
    exact size
  have hints := RegionScan.Client.only (a := a) (d := p.order) region
  have rest : ∀ z, z ≠ p.region → Full a z p.order := by
    intro z ne k _ i
    apply RegionScan.busy
    intro free
    exact ne (congrArg M1.Page.region (only (q := ⟨z, i, k⟩) free))
  have all : BitmapPool.Lists full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  refine ⟨_, hints rest, ?_, MemoryOps.Client.mark
    (all.clear _), .nil⟩
  have le : p.order ≤ r.top := size.2.2.2.2.2.1
  have first : probe a p.region p.order flat = some p.index := by
    apply ((BitmapSearch.law _ _ (valid.complete p.order le)).2.2.2.2 _).mpr
    refine ⟨BitmapOps.same full p false, ?_⟩
    intro i free
    have eq := only (p := p) (q := ⟨p.region, i, p.order⟩) free
    exact Nat.le_of_eq (congrArg M1.Page.index eq.symm)
  have picked : take r a p.region p.order flat = TakePlan.hit a p.region p.order p.index := by
    rw [take, Nat.succ_sub le, run, first]
  have got : (take r a p.region p.order flat).index = some p.index := by rw [picked]; rfl
  have change : (take r a p.region p.order flat).grid = BitmapOps.put a p true := by
    rw [picked]; rfl
  rw [← change]
  cases policy with
  | false => exact .normal valid got
  | true =>
    have race : LowestPlan.Race r a p.region p.order p.order p
        (take r a p.region p.order flat).grid [⟨a, p.order, flat, .first, none⟩] :=
      .first valid got
    exact .lowest (by rw [highest rfl]; exact race) .done

theorem single {s n} {r : MergePlan.Region} (policy : Bool)
    (grew : Reservation.Grow s full true (extend (Pages.page n)))
    (length : r.pages ≤ 64) (region : (Pages.page n).region < 64)
    (size : MergePlan.Fits r (Pages.page n))
    (highest : policy = true → r.top = (Pages.page n).order) :
    Ready s full true policy n (BitmapOps.put (extend (Pages.page n)) (Pages.page n) true) [] := by
  obtain ⟨hints, retry⟩ := singleRetry (n := n) policy length region size highest
  exact ⟨fun _ _ _ _ _ => rfl, _, hints, grew, r, retry⟩

theorem grown (law : Law) (method : PoolFrames.Method) :
    Grant method begin init 0 allocated [] (.track [0]) := by
  have ready := single (n := 0) (r := ⟨1, 1, 0⟩) (low method) Reservation.Client.extension
    (by decide) (by decide) (by unfold MergePlan.Fits; decide) (fun _ => rfl)
  obtain ⟨a, run, selected, _, tracked⟩ :=
    (law begin init 0 allocated []).2.2 method true (.track [0]) ready rfl
  exact ⟨a, run, selected, tracked⟩

-- Even a freshly constructed stack for an immediate hit cannot
-- obtain page zero from an initially full bitmap.
theorem noImmediate (law : Law) (reservation : Reservation.Law) {a : Stack}
    (bound : Bound begin init 0 allocated [] a) : a.allocation.grow ≠ false := by
  intro immediate
  have issue := ((law _ _ _ _ _).1 a bound).bitmap
  rw [immediate] at issue
  exact Reservation.Client.withoutGrowth reservation _ issue

-- A real free extent also disallows a fresh log with a spurious
-- growth request, even if a different region could satisfy it.
theorem unnecessary (law : Law) {h x p b pool a} (bound : Bound h x p b pool a)
    (q : M1.Page) (large : (Pages.page p).order ≤ q.order)
    (available : used x.bitmap q = false) : a.allocation.grow ≠ true := by
  intro growth
  have full := ((law _ _ _ _ _).1 a bound).needed growth q.region q.order large q.index
  exact Bool.noConfusion (available.symm.trans full)

end MVCC.GrantFrames.Client
