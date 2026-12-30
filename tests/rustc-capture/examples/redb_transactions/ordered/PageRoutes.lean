-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRequests
import TableEvents
import OwnershipImage

namespace MVCC.PageRoutes
open PublicMap PageEvents TableBytes PageLog Reclaim
open MemoryOps (State)

-- Classify a request before consulting the delivery. A patch can
-- update its source in place or write a copy under another lease.
inductive Kind where
  | allocate
  | edit
  | retire

def kind (p : Spec.Page) : Op → Kind
  | .buildLeaf .. | .buildBranch .. | .copyBranch .. => .allocate
  | .patch src .. => if PageScope.key p = PageScope.key src then .edit else .allocate
  | .retire => .retire
  | .insert .. | .replace .. | .erase .. | .redirect .. => .edit

-- The tracker and the buddy map are those of the preceding step.
-- A successful test for ownership cannot substitute for an issue,
-- even when a detached private page contains the expected bytes.
inductive Action (f : File) (s : Spec.Store) (h : Work) (x : State)
    (p : Spec.Page) : Kind → Option Spec.Bytes → Work → State → Prop where
  | allocate {bs j y} (empty : s p = none)
      (absent : number p ∉ h.ledger.members)
      (grant : Granted f h x p bs j y) :
      Action f s h x p .allocate (some bs) j y
  | edit {bs} (live : s p ≠ none)
      (member : number p ∈ h.ledger.members)
      (check : ∀ site fit, Gates.enabled site fit = true → PageCalls.Edit x (number p) site fit) :
      Action f s h x p .edit (some bs) (h.write (number p) (decode bs)) x
  | free {bits pool t} (live : s p ≠ none)
      (result : h.ledger.retire (number p) = some .freed)
      (grant : MarkFrames.Release x true (number p) bits pool t) :
      Action f s h x p .retire none (h.free (number p)) (x.freed (number p) bits pool t)
  | queue (live : s p ≠ none)
      (result : h.ledger.retire (number p) = some .deferred) :
      Action f s h x p .retire none h (x.queue (number p) .data)

-- Each attachment uses the records from the allocator action
-- for this delivery. A caller can substitute any returning typed
-- invocation with the indicated arguments and primitive replies.
def Attached (h : Work) (x : State) (p : Nat) (y : State) : Kind → Prop
  | .allocate => ∃ b pool t a, GrantFrames.Bound h x p b pool a ∧
    a.allocation.result x true p = some t ∧ y = x.issued p b pool t ∧
    OwnershipImage.Recorded (ShardDevice.record (ShardDevice.reply x.privateSet p) p)
      a.allocation.record
  | .edit => ∃ site fit s, EditFrames.Bound x p site fit s ∧
    ∀ g low, WriteGate.Fits g p .writable →
      OwnershipImage.Predicate g low x p ∧ OwnershipImage.Write g low x p site fit s
  | .retire => ∃ b s, RetireFrames.Bound x.privateSet p s ∧
    RetireFrames.released s = some b ∧
    h.ledger.retire p = some (if b then .freed else .deferred) ∧
    ∀ g low, (∃ (i : OwnershipImage.SampleChain) (a : Bool),
      OwnershipImage.Input g low x p i a b) ∧
    ∀ M N (i : OwnershipImage.Chain M N) (a r : Bool), OwnershipImage.Input g low x p i a r →
      r = b ∧ OwnershipImage.Output g low x p i a r s

-- A lockstep history keeps repeated writes and retirements. Advance
-- the byte cache before interpreting the very next operation.
inductive Trace (f : File) :
    Spec.Store → Work → State → List Request → PageEvents.Version → Work → State → Prop where
  | nil {s h x} : Trace f s h x [] [] h x
  | step {s h x} {r : Request} {out i z rs v j y}
      (image : effect f.format s r.target r.op = some out)
      (op : Action f s h x r.target (kind r.target r.op) out i z)
      (attached : Attached h x (number r.target) z (kind r.target r.op))
      (rest : Trace f (put s r.target out) i z rs v j y) :
      Trace f s h x (r :: rs) (⟨r.target, out⟩ :: v) j y

def Recorded (f : File) (h : Work) (x : State) (e : TableCaller.Edit)
    (result : TableCaller.Completion) (v : PageEvents.Version) (j : Work) (y : State) :=
  ∃ q : Update.Machine.Schedule, ∃ due pending,
    Direct.Primitive.Returns (Update.Table.respond false f.format Spec.compareBytes
      (Spec.byteSeparator none) (backend e.base) e.before e.supply (encode e.key)
      (e.value.map encode)) q ∧
    Update.Machine.Memory.owed e.call.pages e.out = some due ∧
    Update.Table.Deferred (encode e.key) (result.old.map encode) due pending ∧
    Prepared f.format e.before.directory q.requests ∧
    Trace f (TableEvents.start e) h x (q.requests ++ pending) v j y

def Law :=
  ∀ f now id h x r e result v j y,
    Sound (api f).config now id h → MemoryOps.Aligned (api f).config h x →
    TableEvents.Call f h x r e result v j y → Recorded f h x e result v j y

end MVCC.PageRoutes
