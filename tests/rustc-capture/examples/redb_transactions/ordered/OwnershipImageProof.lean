-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OwnershipImageClient
import ShardDeviceProof
import WriteGateProof

namespace MVCC.OwnershipImage
open DeviceCall TypedCalls
open ShardDevice (reply)
open AllocCells (Geometry)
open MemoryOps (State)

theorem record {D} {q : Request D} {t : Call}
    (ok : Valid q) (used : Uses q.body q.path t) : Recorded q t :=
  ⟨ok.available, fun _ _ start => ok.bound _ _ start _ used⟩

theorem mutable (g low x p site fit s)
    (fits : WriteGate.Fits g p .writable) (frames : EditFrames.Bound x p site fit s) :
    Write g low x p site fit s := by
  have ready := WriteGate.law g low p .writable fits
  have page := PageDevice.law g low p
  have range := SpanRun.law g.layout p fits.1 fits.2
  refine ⟨(EditFrames.law.2 _ _ _ _).2 s frames,
    record (ShardDevice.law _ _).1 frames.test, record (page.2.2 true).1 frames.query,
    record range.range frames.address, record ready.1 frames.write,
    record (page.2.1 _) frames.edit, ?_⟩
  intro M i start
  exact ⟨(page.2.1 _).bound M _ start.2 _ frames.edit, (ready.2.2 M i start).answer⟩

theorem sample (g low) (x : State) (p : Nat) :
    ∃ i : SampleChain, ∃ a b, Input g low x p i a b := by
  let b := (Shards.remove x.privateSet p).1
  have inner := (ShardDevice.law x.privateSet p).2.1
  have page := PageDevice.law g low p
  have pair := (page.2.2 b).2
  obtain ⟨i, a⟩ := inner.available
  obtain ⟨j, c⟩ := pair.1.available
  obtain ⟨k, d⟩ := pair.2.available
  obtain ⟨l, e⟩ := page.1.available
  exact ⟨⟨i, j, k, l⟩, b, b, a, (DeviceCall.Client.outcome inner a).1,
    c, (DeviceCall.Client.outcome pair.1 c).1, d, e⟩

theorem bit {a b} (same : Slots.bit a = Slots.bit b) : a = b := by
  cases a <;> cases b <;> cases same <;> rfl

theorem predicate (g low x p) : Predicate g low x p := by
  have test := (ShardDevice.law x.privateSet p).1
  have wrapper := (PageDevice.law g low p).2.2
  constructor
  · obtain ⟨i, a⟩ := test.available
    obtain ⟨j, b⟩ := (wrapper (Shards.contains x.privateSet p)).1.available
    exact ⟨i, j, _, a, (DeviceCall.Client.outcome test a).1, b⟩
  intro M N i j b ok
  have same : b = Shards.contains x.privateSet p :=
    bit (ShardDevice.Cell.number.inj
      (ok.scalar.symm.trans (DeviceCall.Client.outcome test ok.inner).1))
  subst b
  have rules := (PageCalls.law.1 x p).2
  refine ⟨(DeviceCall.Client.outcome (wrapper _).1 ok.outer).1, rfl, rules.1, ?_⟩
  intro c now id h sound aligned
  obtain ⟨_, consistent⟩ := aligned.shards
  have own := (ShardFrames.law x.privateSet p).2.2.2 _ consistent
  exact ⟨((MemoryOps.law _ _ _ _ _ sound aligned).1.2.2 p).1,
    (rules.2.1 _).mpr own.1.symm, ((Shards.law.2.2 _ _ consistent).2 p).2.1⟩

theorem retire {g low x p M N} {i : Chain M N} {a b}
    (run : Input g low x p i a b) :
    PageCalls.Removed x p b ∧
    ∀ s, RetireFrames.Bound x.privateSet p s → Output g low x p i a b s := by
  have inner := (ShardDevice.law x.privateSet p).2.1
  have page := PageDevice.law g low p
  have own : a = (Shards.remove x.privateSet p).1 :=
    bit (ShardDevice.Cell.number.inj
      (run.first.symm.trans (DeviceCall.Client.outcome inner run.remove).1))
  have forwarded : b = a :=
    bit (AllocCells.Cell.number.inj (run.second.symm.trans
      (DeviceCall.Client.outcome (page.2.2 a).2.1 run.release).1))
  subst b a
  have pair := (page.2.2 (Shards.remove x.privateSet p).1).2
  refine ⟨((PageCalls.law.1 x p).2.2.1 _).mpr rfl, ?_⟩
  intro s frames
  have seen := (RetireFrames.law.2 _ _).2 s frames
  exact ⟨rfl, rfl, seen.decision, inner.bound _ _ run.remove _ frames.remove,
    pair.1.bound _ _ run.release _ frames.release, pair.2.bound _ _ run.queue _ frames.queue,
    page.1.bound _ _ run.caller _ frames.mutator, seen⟩

theorem law : Law := by
  refine ⟨?_, predicate, fun g low x p =>
    ⟨mutable g low x p, sample g low x p, fun _ _ _ _ _ run => retire run⟩⟩
  intro f h x a b pool u done
  exact record ((ShardDevice.law _ _).2.2 done.absent) done.bound.entry.record

end MVCC.OwnershipImage
