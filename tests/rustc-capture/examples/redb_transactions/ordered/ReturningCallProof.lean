-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturningCallClient
import OpenImageProof
import ReleaseImageProof
import EarlyImageProof
import CancelImageProof
import DurableImageProof
import PostImageProof
import SweepStopProof

namespace MVCC.ReturningCall
open GuardOps (State)

theorem effects {f x a ps p y t} (h k) (service : DurableLive.Effects f x a ps p y t) :
    DurableLive.Effects f x (SweepHandoff.attach a h k) ps p y t := by
  cases service with
  | disk e => exact .disk e
  | write cfg drain room scan => exact .write cfg drain room scan

theorem law (live : LiveDriver.Law) (writes : WriteDirectory.Law) : Law := by
  intro f x s y t op ready admitted
  have check := ((live f).2 x s ready).1
  suffices ∃ z, LiveDriver.input x z = input x op ∧ Linked f x s y t z op ∧
      LiveDriver.Invoke f x s y t z by
    obtain ⟨z, input, link, call⟩ := this
    exact ⟨z, input, link, call, check _ _ _ call⟩
  cases op with
  | service e => exact ⟨.service e, rfl, rfl, admitted⟩
  | acquire i r =>
    obtain ⟨start, rfl, rfl⟩ := admitted
    obtain ⟨v, got⟩ := ((OpenImage.law live).2 _ _ _ _ i r start).2.2 f _ ready
    have bound := (ReadService.law.1 _ _ _).mpr got.checked.1
    exact ⟨.acquire v (r.attempt x), rfl, ⟨v, rfl, got⟩, bound, rfl, rfl⟩
  | shared j g h =>
    exact ⟨.release j g h none, rfl, rfl, admitted⟩
  | release j g h i =>
    obtain ⟨owned, member, rfl, rfl, last, start⟩ := admitted
    obtain ⟨u, used⟩ := (ReleaseLive.release
      (ReleaseLive.active (ReleaseLive.released x j g h) g.snap.id)
        ((GuardOps.others x).persistent g.snap.id)).1
    exact ⟨.release j g h (some u), rfl, ⟨u, rfl, ReleaseImage.bound start used⟩,
      owned, member, rfl, rfl, last, used⟩
  | early i a m q n stage scan =>
    obtain ⟨start, inputs⟩ := admitted
    obtain ⟨service, calls⟩ := SweepStop.records writes ready.publicState inputs
    obtain ⟨u, got⟩ := ((EarlyImage.law live).2 _ _ _ _ _ _ _ _ start).1
    exact ⟨.early ⟨a, m, q, u⟩ stage, rfl, ⟨calls, u, rfl, got⟩,
      (got.live _ _ _ _ _ ready service).1⟩
  | deferred i a q r scan =>
    obtain ⟨start, user, mode, system, settle, rfl⟩ := admitted
    obtain ⟨h, p, record, batch, _⟩ := SweepHandoff.close writes ready.publicState user system
    let b := SweepHandoff.attach a h p
    obtain ⟨u, got⟩ := ((DeferredImage.law live).2 b x q r _ _ _ i
      ⟨start.submit, start.returning, start.barrier, start.pin⟩).1
    exact ⟨.deferred ⟨b, q, u⟩ r, rfl, ⟨h, p, u, record, rfl, got⟩,
      (got.live _ _ _ ready user mode batch settle).1⟩
  | durable i a ps p scan =>
    obtain ⟨submit, worker, memory, later, user, system, transfer, service⟩ := admitted
    obtain ⟨post, seen⟩ := (PostImage.law.2 _ _ _ _ _ _ _ later).1
    obtain ⟨h, k, record, batch, _⟩ := SweepHandoff.close writes ready.publicState user system
    let b := SweepHandoff.attach a h k
    have start : DurableImage.Started b x ps p (i.attach post) :=
      ⟨submit, worker, memory, seen.calls⟩
    obtain ⟨u, got⟩ := ((DurableImage.law live).2 _ _ _ _ _ _ _ start).1
    have same : u.post = post := got.post.1
    subst post
    exact ⟨.durable ⟨b, u⟩ ps p, rfl, ⟨h, k, u, record, rfl, got, seen⟩,
      (got.live _ _ _ _ ready user batch transfer (effects h k service)).1⟩
  | cancel i a why q =>
    obtain ⟨start, w, service, rfl, rfl⟩ := admitted
    obtain ⟨u, got, called, _⟩ := ((CancelImage.law live).2 _ i _ _ why q start).2.2
      _ _ _ a _ ready rfl rfl service
    exact ⟨.cancel (a.attach u) (CancelImage.input why q), rfl, ⟨u, rfl, got⟩, called⟩

end MVCC.ReturningCall
