-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineSupplyClient
import MachineSnapshotProof

namespace MVCC.MachineSupply
open PublicMap Isolation
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}

theorem replies {a} (ok : ReaderLive.Possible x a) :
    ∃ r : ReadService.Replies, r.attempt x = a := by
  cases a with
  | early why =>
    cases why with
    | tracker => exact ⟨⟨true, false, false⟩, rfl⟩
    | snapshot => exact ⟨⟨false, true, false⟩, rfl⟩
    | _ => cases ok
  | build success =>
    refine ⟨⟨false, false, !success⟩, ?_⟩
    change x.current.user.root.isSome = true ∨ success = true at ok
    cases success with
    | true => unfold ReadService.Replies.attempt; cases x.current.user.root <;> rfl
    | false =>
      have found := ok.resolve_right (by intro h; cases h)
      unfold ReadService.Replies.attempt
      rw [found]
      rfl

theorem turns {n a m stage}
    (h : EarlyLive.Service f x s n a m stage y t) : EarlyImage.Fits m n stage := by
  cases h with
  | directory => rfl
  | record => exact ⟨rfl, rfl⟩
  | prepare b e user allowed stop ops =>
    refine ⟨?_, rfl⟩
    cases e with
    | pending | firstFlush => exact ops.2.symm
    | _ => rfl

theorem pages {a ps p} (h : DurableLive.Effects f x a ps p y t) :
    PostCalls.pages ps p.post = ps := by
  cases h with
  | disk => rfl
  | write cfg drain room scan =>
    cases scan with
    | interrupted => rfl
    | scanned => cases ps <;> rfl

-- Only the comparison of the lengths is observed here. SavedAbort
-- separately checks the lengths against the actual two file layouts.
theorem query (r : Cancellation.Input) (ok : r.io = true → r.resize = none) :
    ∃ q, CancelImage.input r.cause q = r := by
  obtain ⟨why, io, resize⟩ := r
  cases io with
  | true =>
    cases ok rfl
    exact ⟨⟨true, 0, 0, false⟩, rfl⟩
  | false =>
    cases resize with
    | none => exact ⟨⟨false, 0, 0, false⟩, rfl⟩
    | some err => exact ⟨⟨false, 1, 0, err⟩, rfl⟩

theorem step (live : LiveDriver.Law) {op}
    (h : LiveDriver.Invoke f x s y t op) (room : Fits x y op) : Step f x s y t op := by
  cases op with
  | service e => exact ⟨.service e, rfl, h⟩
  | acquire u a =>
    obtain ⟨bound, after, services⟩ := h
    have possible := (ReaderLive.identified bound).2.2
    obtain ⟨r, rfl⟩ := replies possible
    obtain ⟨i, opened⟩ := ((OpenImage.law live).1 _ _).mpr ⟨possible, room⟩
    exact ⟨.acquire i r, rfl, opened, after, services⟩
  | release j g owner u =>
    cases u with
    | none => exact ⟨.shared j g owner, rfl, h⟩
    | some u =>
      obtain ⟨found, mem, same, service, last, _⟩ := h
      obtain ⟨i, released⟩ := ((ReleaseImage.law live).1
        (ReleaseLive.active y g.snap.id) ((GuardOps.others x).persistent g.snap.id)).mpr room
      exact ⟨.release j g owner i, rfl, found, mem, same, service, last, released⟩
  | early a stage =>
    obtain ⟨service, bound⟩ := h
    obtain ⟨i, run⟩ := ((EarlyImage.law live).1 x _ a.quick _ _).mpr
      ⟨turns service, bound.possible⟩
    obtain ⟨scan, started⟩ := SweepStop.supplyService service
    exact ⟨.early i a.offer a.mode a.quick a.stack.turns stage scan, rfl, run, started⟩
  | deferred a r =>
    obtain ⟨ok, decoded, same⟩ := h
    obtain ⟨i, run⟩ := (DeferredImage.law live).1 a.flush x a.quick r
    have drain := ok.drain
    rw [DeferredLive.Input.handoff, decoded] at drain
    obtain ⟨scan, started⟩ := SweepHandoff.supply ok.system
    exact ⟨.deferred i a.flush a.quick r scan, rfl, run, ok.user, ok.mode, started, drain, same⟩
  | durable a ps p =>
    obtain ⟨user, system, transfer, service, _⟩ := h
    obtain ⟨i, run⟩ := (DurableImage.law live).1 a.flush x ps p
    obtain ⟨post, later⟩ := (PostImage.law.1 _ _).mpr (pages service)
    obtain ⟨scan, started⟩ := SweepHandoff.supply system
    exact ⟨.durable ⟨i.submit, i.worker, i.memory, post⟩ a.flush ps p scan, rfl, run.submit,
      run.returning, run.memory, later, user, started, transfer, service⟩
  | cancel a r =>
    obtain ⟨u, ok, after, services⟩ := h
    obtain ⟨q, eq⟩ := query r room
    obtain ⟨i, ran⟩ := (CancelImage.law live).1 x.db.leak x.db.repair r.cause q
    let job : CancelImage.Job := ⟨a.writer, a.work, a.alloc, a.order⟩
    refine ⟨.cancel i job r.cause q, ?_, ran, u, ?_⟩
    · rw [ReturningCall.input, eq]
      rfl
    · rw [eq]
      exact ⟨⟨ok.live, ok.before, ok.unwind⟩, after, services⟩

theorem law (live : LiveDriver.Law) : Law := by
  refine ⟨fun _ _ _ _ _ _ => step live, ?_⟩
  intro f x s xs y t c d run fits
  induction run with
  | nil => exact ⟨[], rfl, .nil⟩
  | @snoc xs y t op z u c d r _ call tick ih =>
    obtain ⟨ops, same, past⟩ := ih (fun v mem => fits v (List.mem_append_left _ mem))
    obtain ⟨p, eq, valid⟩ := step live call
      (fits _ (List.mem_append_right _ List.mem_cons_self))
    rw [← eq] at tick
    refine ⟨_, ?_, past.snoc valid tick⟩
    rw [List.map_append, List.map_append, same]
    exact congrArg (fun i => xs.map LiveDriver.Item.op ++ [i]) eq

end MVCC.MachineSupply
