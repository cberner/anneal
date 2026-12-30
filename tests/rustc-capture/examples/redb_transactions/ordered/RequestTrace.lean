-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RequestAction

namespace MVCC.PageRoutes
open PublicMap PageEvents Reclaim
open MemoryOps (State)
open PageLog (Directory Request advance)

variable {f : File} {s base : Spec.Store} {h j : Work} {x y : State}
  {rs : List Request} {d : Directory} {now id : Nat}
  {v start stop : PageEvents.Version}

-- The service records a growing prefix. Peel the first delivery
-- to match the order in which the caller consumes its requests.
def Head (f : File) (s : Spec.Store) (h : Work) (x : State) (j : Work) (y : State) :
    PageEvents.Version → Prop
  | [] => h = j ∧ x = y
  | e :: rest => ∃ i z, Apply f s h x e i z ∧ PageEvents.Run f (applyOne s e) i z rest j y

theorem head (run : PageEvents.Run f s h x v j y) : Head f s h x j y v := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | @step u i z k t e _ call ih =>
    cases u with
    | nil =>
      obtain ⟨rfl, rfl⟩ := ih
      exact ⟨_, _, call, .nil⟩
    | cons first rest =>
      obtain ⟨_, _, earlier, tail⟩ := ih
      exact ⟨_, _, earlier, .step tail call⟩

theorem prefixOf (run : Direct.Run (backend base) f.format start rs stop) :
    ∃ tail, stop = start ++ tail := by
  induction run with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | @step u i _ r _ out _ sent _ ih =>
    have next : i = u ++ [⟨r.target, out⟩] := sent
    obtain ⟨tail, rfl⟩ := ih
    exact ⟨⟨r.target, out⟩ :: tail, by rw [next, List.append_assoc]; rfl⟩

theorem trace (run : Direct.Run (backend base) f.format start rs stop)
    (suffix : stop = start ++ v)
    (calls : PageEvents.Run f (readAt base start) h x v j y)
    (sound : Sound (api f).config now id h) (aligned : MemoryOps.Aligned (api f).config h x)
    (cache : Consistent h.disk.arena.store (readAt base start))
    (track : Tracks (readAt base start) d) (fresh : Grants d rs) :
    Trace f (readAt base start) h x rs v j y := by
  induction run generalizing h x v d with
  | nil u =>
    have nil : v = [] := List.append_cancel_left (suffix.symm.trans (List.append_nil u).symm)
    subst v
    obtain ⟨rfl, rfl⟩ := head calls
    exact .nil
  | @step u i stop r rs out image sent rest ih =>
    have next : i = u ++ [⟨r.target, out⟩] := sent
    obtain ⟨tail, last⟩ := prefixOf rest
    have list : v = ⟨r.target, out⟩ :: tail := by
      rw [next, List.append_assoc] at last
      exact List.append_cancel_left (suffix.symm.trans last)
    subst v
    obtain ⟨k, t, first, more⟩ := head calls
    obtain ⟨step, attached⟩ := action sound aligned track fresh.1 image first
    obtain ⟨⟨_, op⟩, cached⟩ := first.refine cache
    obtain ⟨_, kept, consistent⟩ :=
      (MemoryOps.law _ _ _ _ _ sound aligned).2.1 k t (.step .nil op)
    refine .step image step attached ?_
    have same : readAt base i = applyOne (readAt base u) ⟨r.target, out⟩ := by
      rw [next, snoc]
    rw [← same] at more cached
    have held := updated track image
    change readAt base i = PageLog.put (readAt base u) r.target out at same
    rw [← same]
    apply ih (d := advance d r) last more kept.1 consistent cached _ fresh.2
    rw [same]
    exact held

end MVCC.PageRoutes
