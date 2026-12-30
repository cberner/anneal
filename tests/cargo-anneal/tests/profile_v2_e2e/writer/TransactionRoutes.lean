-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionClose

namespace TransactionRoutes
open MVCC MVCC.PageRoutes MVCC.Reclaim MVCC.PublicMap MVCC.TableBytes
open TransactionInsert (file results row)
open TransactionFill (data alloc work)
open TransactionReplace (update)

-- Read the kind from the M3 request. The version contains bytes
-- and a target but no indication which allocator service paid it.
def One (s : Spec.Store) (h : Work) (x : MemoryOps.State)
    (rs : List PageLog.Request) (p : Spec.Page) (bs : Spec.Bytes)
    (j : Work) (y : MemoryOps.State) (k : PageRoutes.Kind) :=
  ∃ op, rs = [⟨p, op⟩] ∧ kind p op = k ∧
    Action file s h x p k (some bs) j y ∧ Attached h x (number p) y k

def Before (s : Spec.Store) (p : Spec.Page) (k : PageRoutes.Kind) :=
  (s p = none → k = .allocate) ∧ (s p ≠ none → k = .edit)

theorem classify {s h x p k bs j y method}
    (a : Action file s h x p k (some bs) j y) (before : Before s p method) :
    k = method := by
  cases a with
  | allocate empty _ _ => exact (before.1 empty).symm
  | edit live _ _ => exact (before.2 live).symm

theorem single {s h x rs p bs j y k}
    (t : Trace file s h x rs [⟨p, some bs⟩] j y) (before : Before s p k) :
    One s h x rs p bs j y k := by
  cases t with
  | @step _ _ _ r _ _ _ _ _ _ _ _ a attached tail =>
    cases tail
    have same := classify a before
    exact ⟨r.op, rfl, same, same ▸ a, same ▸ attached⟩

-- Keep the response and pending suffix together. With just one
-- delivered page they can only contribute one operation in total.
def Paid (a : FiniteTable.Input) (h : Work) (x : MemoryOps.State) (r : Root)
    (p : Spec.Page) (bs : Spec.Bytes) (j : Work) (y : MemoryOps.State)
    (k : PageRoutes.Kind) :=
  ∃ q n out fin, let e := a.edit q n out
    TableEvents.Call file h x r e fin [⟨p, some bs⟩] j y ∧
    ∃ plan due pending, Direct.Primitive.Returns (a.respond file) plan ∧
      Update.Machine.Memory.owed e.call.pages e.out = some due ∧
      Update.Table.Deferred (encode e.key) (fin.old.map encode) due pending ∧
      One (TableEvents.start e) h x (plan.requests ++ pending) p bs j y k

theorem charge {now id h x r p bs j y k} {a : FiniteTable.Input} {q n out fin}
    (ok : Sound (api file).config now id h) (aligned : MemoryOps.Aligned (api file).config h x)
    (call : TableEvents.Call file h x r (a.edit q n out) fin [⟨p, some bs⟩] j y)
    (before : Before (TablePayment.start a) p k) :
    Paid a h x r p bs j y k := by
  obtain ⟨plan, due, pending, generated, owed, guard, _, traced⟩ :=
    results.pageRoutes file _ _ _ _ _ _ _ _ _ _ ok aligned call
  exact ⟨q, n, out, fin, call, plan, due, pending, generated, owed, guard, single traced before⟩

def geometry := (TransactionInsert.job 89).layout
abbrev target := TransactionCreate.number

-- Check the in-place update over the two base pages granted to
-- the directory. Use the same record for the inner write and for
-- the allocator that forwards it to the caller.
def Reused :=
  (∃ (i : DeviceCall.Sample ShardDevice.State) (j : DeviceCall.Sample AllocCells.State),
    OwnershipImage.Lookup geometry false alloc target i j true ∧
    AllocEntry.result j = .number 1) ∧
  ∃ (s : EditFrames.Stack) (w : WriteGate.Stack (ReplayDevice.Tracked AllocCells.State)),
    WriteGate.Started geometry false target .writable w ∧
    DeviceCall.Bound (WriteGate.request geometry target .writable) w.inner s.write ∧
    DeviceCall.Bound (PageDevice.mutable geometry false target (AllocEntry.result w.inner))
      w.outer s.edit ∧
    (w.inner.view.read w.inner.input.after).effects.reverse =
      [.checkOrder target, .address target geometry.layout, .write 256 128 0] ∧
    AllocEntry.result w.outer = .ok (.writable target 256 128) ∧
    ∀ err, ¬WriteGate.Started geometry false target (.storage err) w

def Updated :=
  Paid update data alloc TransactionCreate.root TransactionDirectory.page
    TransactionReplace.result work alloc .edit

theorem reused (done : Updated) : Reused := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, op⟩ := done
  obtain ⟨_, _, _, _, attached⟩ := op
  obtain ⟨site, fit, s, _, valid⟩ := attached
  have extent : WriteGate.Fits geometry target .writable := ⟨by decide, by decide⟩
  obtain ⟨test, write⟩ := valid geometry false extent
  obtain ⟨i, j, b, read⟩ := test.available
  obtain ⟨answer, member, _⟩ := test.decision _ _ i j b read
  have owned := member.trans write.frames.privatePage
  subst b
  have gate := results.writeGate geometry false target .writable extent
  obtain ⟨w, first⟩ := gate.2.1
  have inner := write.memory.checked _ _ first.1
  have outer := write.same _ w first
  refine ⟨⟨i, j, read, answer⟩, s, w, first, inner, outer.1, inner.result.1.2, outer.2, ?_⟩
  intro err bad
  cases (gate.2.2 _ w first).exact (.storage err) extent bad

def Witness :=
  Paid (row.input file) TransactionCreate.changed.work TransactionCreate.alloc none
    row.page (row.image file) data alloc .allocate ∧
  Updated ∧ Reused

theorem checked (dir : FirstWrite.Checked TransactionDirectory.directory file)
    (ok : FirstWrite.Checked row file) (ran : TransactionReplace.check = true) : Witness := by
  constructor
  · have past := TransactionCreate.created dir
    have pre := (((results.liveDriver file).2 _ _ TransactionCreate.ready).2 _ _ _ _ _ past
      ).ready.publicState
    have aligned := (pre.service rfl).aligned.memory
    obtain ⟨_, _, _, _, call, _⟩ :=
      FirstWrite.Client.placed results.firstWrite ok pre.valid.sound aligned
        (TransactionFill.paid ok pre.valid.sound aligned)
    exact charge pre.valid.sound aligned call ⟨fun _ => rfl, fun bad => False.elim (bad rfl)⟩
  · have pre := (TransactionFill.ready (TransactionFill.step dir ok).1).publicState
    have aligned := (pre.service rfl).aligned.memory
    have writable : PageCalls.Edit alloc TransactionCreate.number .insert true :=
      ((results.pageCalls.1 _ _).2.1 _ _).mpr rfl
    obtain ⟨_, _, _, _, _, event, _⟩ :=
      TransactionReplace.place (h := data) ran rfl pre.valid.sound aligned writable
    have done : Updated :=
      charge pre.valid.sound aligned event ⟨(fun bad => by cases bad), fun _ => rfl⟩
    exact ⟨done, reused done⟩

end TransactionRoutes
