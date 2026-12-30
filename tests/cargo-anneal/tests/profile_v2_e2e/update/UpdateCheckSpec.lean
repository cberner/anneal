-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes successful local calls, reservations and storage as in M2.
-- anneal-assumes local builders accept each size, split and narrowing request.
-- anneal-assumes available grants for the chosen repairs and any root change.
-- anneal-assumes the public receiver and helper refer to one transaction root.
-- anneal-assumes primitive replies match the projected calls and cleanup.
-- anneal-assumes page services publish the writes of each local callback.
-- anneal-assumes Table.Run and Table.ByService assume an ordered subtree batch.
-- anneal-assumes Table.ByService allows replies only at unsupported calls.
-- anneal-assumes Table.ByHistory requires local checks on all service replies.
-- anneal-assumes Table.ByHistory reads private versions at worker transfers.
-- anneal-assumes the local ABI covers every allowed reply of that service.
-- anneal-assumes Table.Recursive reads all helper return slots before each pop.
-- anneal-assumes child results pass to their callers without a change.
-- anneal-assumes frame replay accounts for the observed page publications.
-- anneal-assumes each helper follows the projected blocks and return slot.
-- anneal-assumes each return group matches the page writes of its local calls.
-- anneal-assumes physical checks use a counter starting at zero on descent.
-- anneal-assumes the worker starts at version zero of the supplied history.
-- anneal-assumes worker transitions identify their private versions.
-- anneal-assumes worker entry exposes the initial root.
-- anneal-assumes new results and roots match their stores or finisher reply.
-- anneal-assumes unchanged results and roots agree across worker transfers.
-- anneal-assumes writable handles resolve to page numbers and live images.
-- anneal-assumes ABI clients read pending guards in the held private version.
-- anneal-assumes child results enter the indicated wrapper destinations.
-- anneal-assumes wrapper result stores expose their values before cleanup.
-- anneal-assumes wrappers preserve the live reply and root after each call.
-- anneal-assumes ordinary calls honor each primitive root operation.
-- anneal-assumes the exit slot and memory match the local block projection.
-- anneal-assumes statement prefixes preserve private state and write count.
-- anneal-assumes entering a mutable child preserves the private version.
-- anneal-assumes wrapper counts agree at block and child entry and across pops.
-- anneal-assumes branching wrappers expose the selector or successor.
-- anneal-assumes worker switches expose the selector or successor.
-- anneal-assumes worker calls expose the site and return link or successor.
-- anneal-assumes insert exposes the header result or its inputs, span and copy.
-- anneal-assumes passive calls expose the site and return link or successor.
-- anneal-assumes child exit exposes the saved site and link or pop result.
-- anneal-assumes wrapper jumps and passive calls preserve the write count.
-- anneal-assumes passive calls start and end in the same private state.
-- anneal-assumes the input bytes obey the API key and pair length bounds.
-- anneal-assumes initial rows and separators satisfy the API size limits.
-- anneal-assumes the release-list merge preserves the tree and moves releases.
-- anneal-assumes the temporary reader shares the same transaction and resolver.
-- anneal-assumes closing a temporary reader preserves any escaping guard lease.
-- anneal-assumes snapshot and leased guard pages survive until the last owner.
-- anneal-assumes a deferred deletion guard holds exclusive access until drop.
-- anneal-assumes the destructor is run once before observing the final map.
-- anneal-assumes the leaf erase trace uses the separate EraseTrace.SingleLaw.
-- anneal-assumes faithful local register, argument, root and payload decoders.
-- anneal-assumes the return ABI preserves the observed value and root cell.
-- anneal-assumes successful traces match local values at each write and call.
-- anneal-assumes page callbacks and recursive replies refine these same calls.
-- anneal-assumes both finish decoders observe the same physical call steps.
-- anneal-assumes each finisher step supplies both event projections.
-- anneal-assumes finisher block entries and its final cell match local replay.
-- anneal-assumes the local frame ABI preserves the live block invariants.
-- anneal-assumes reached prefixes agree on branches, calls and publications.
-- anneal-assumes Machine.Ready and Memory.Start allow at most one successor.
-- anneal-assumes Machine.Ready and Memory.Start forbid steps after return.
-- anneal-assumes the transaction adapter charges each physical publication.
-- anneal-assumes opaque page handles resolve to their live, leased images.
-- anneal-assumes private versions record each publication in call order.
-- anneal-assumes transaction counters identify those same private versions.

prelude
import TableRunSpec
import ServiceRunSpec
import ForwardMapSpec
import FrameTransferSpec
import ReachNextSpec
import PointSpec

namespace Update
open Spec Trusted.MirSemantics

-- Replay as in EntryCheckSpec. WriteMir and GetMir are supplementary
-- Tree Borrows captures of the same source revision. Code binds the
-- wrapper calls to the projected controller instances by their resolved
-- identities. Frame.Transfer preserves all projected insertion
-- continuations, including input and output bytes, under relabeling
-- of direct calls and the byte copy in the Tree Borrows program.
-- The selected safety judgment concerns LeafAccessor::new.
--
-- Assume the projection and backend contracts of EntryCheckSpec, the
-- reader, order and codec contracts of PointSpec, and the allocation
-- and separator contracts of TreeCheckSpec. A local release-list merge
-- transfers pending releases without touching the tree. The immutable
-- page, snapshot and owned-byte guards keep the indicated bytes while
-- held. The mutable guard retains its writable page until drop.
-- For deferred deletion the final store is observed after its drop.
-- A temporary reader shares the transaction and resolves the same
-- store. Its releases preserve the clone held by a returned guard.
--
-- The local builder bounds are separate from WellFormedTree.
-- Reach.Law supplies them from fixed widths or from check_entry_lengths
-- and provenance for branch keys, including keys kept after deletion.
-- Reach.Continues preserves the bounds on the next live tree. The
-- initial tree can share its directory with unrelated tables.
-- Feed.Verified starts with the store, caller inputs and primitive
-- service replies. It derives the same physical plan for every run
-- with these inputs. Call.Coverage checks the recursive tuple, cell,
-- wrapper returns and public guard for every successful execution
-- with those primitive inputs. Frames retain all registers and test
-- Boolean arguments when the call consumes them. Recover publications
-- from these invocations and the same grants. Refinement from
-- external page writes to the local callbacks is a premise of the
-- projection, as in EntrySuccessSpec. The proof covers the map,
-- header and guard bytes. It does not establish memory safety, locking
-- or failure atomicity of the supplementary bodies.
def Implementation (c : Config) (pick : Separator) (ins del : Direct.Instance) :=
  ins.code = Direct.Calls.insertCode ∧ del.code = Direct.Calls.deleteCode ∧
    TreeCheck.Preserve c pick

-- Discharge the extra controller hypotheses for the two native
-- specializations, so that the concrete guard traces apply to both.
def Production : Prop :=
  ((Code ∧ Frame.Transfer) ∧ GuardCode ∧ Guard.DropCode ∧ (Reach.Law ∧ Reach.Continues) ∧
    ∀ c, Implementation (Direct.words c) (fun a _ => a)
      Direct.Calls.insertWord Direct.Calls.deleteWord ∧
      Implementation (Direct.slices c) (byteSeparator none)
        Direct.Calls.insertBytes Direct.Calls.deleteBytes) ∧ Point.Production ∧
  (∀ fixed c cmp pick ins del, Point.Types fixed c → KeyOrder c cmp →
    Direct.InsertBytes ins c pick → Direct.DeleteKey del c pick →
    Law fixed c cmp pick ins del) ∧
  (∀ c, Law true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Law false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

-- For a successful native invocation, prove both the execution and
-- the map result. The decoder checks each statement and terminator
-- in the wrapper and controller frames. The recursive workers use
-- their checked M2 projections and page-service contracts. The
-- theorem is conditional on the local observations. It does not
-- establish that every raw trace has such an annotation.
def Machine.Checked :=
  (∀ c, Machine.Maps true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord
    (Output true (Direct.words c) compareWords)) ∧
  ∀ c, Machine.Maps false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes
    (Output false (Direct.slices c) compareBytes)

-- Derive both the callback schedule and a return from the local
-- rules, and check every raw successful return under those rules.
-- This direction needs neither an annotated execution nor a proposed
-- final page store. Memory.Serves uses the captured layout, caller
-- memory and actual arguments and results. It reads worker locals
-- and call operands and reconstructs both finisher logs. Read call
-- arguments through the installed interpreter, including the current
-- Tree Borrows tags. The adapter supplies the service handler and
-- transaction observations.
-- The page service still resolves the three opaque handle kinds.
-- Caller.Certified uses the actual query and an explicit handler.
-- It derives determinism and the initial frame, and proves that
-- sufficient fuel returns the same observable result every time.
-- Machine.Ready and Memory.Start assume a unique successor when
-- there is one. Caller.ByService works with a relation that may
-- permit several replies to the same external call. It derives the
-- postcondition separately for each returning execution.
def Machine.Driven :=
  (∀ c, Machine.Forward true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord
    (Output true (Direct.words c) compareWords)) ∧
  ∀ c, Machine.Forward false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes
    (Output false (Direct.slices c) compareBytes)

-- EditCheck takes a proposed schedule (including requests), an
-- optional root edit and a history of private versions and writes.
-- It checks the entered blocks, resume positions, controller replies,
-- root writer and publications. The observed route reads successors
-- and results directly. The installed route also checks the source
-- observations for deriving them. Both routes read the initial worker
-- root and track the result and root across each transfer. When a field
-- changes, check the state immediately after its assignment and
-- again at the transfer destination. A finisher's root comes from
-- its callback. Check that the worker returns from an empty block.
-- Derive the reads at that return from the earlier observations.
-- Acceptance supplies the internal ABI evidence. The map conclusion
-- also needs a Certified schedule accounting for projected guards.
-- Decode the public return from the execution with the supplied
-- storage services.
--
-- Plan.Law derives the schedule inside the primitive search,
-- ownership and allocation operations. For both installed machines,
-- a successful check yields the public return, full write batch,
-- old value, header and count. The postcondition holds for every
-- release of the resulting guard. This is a sufficient bounded check.
-- It does not prove acceptance of every possible raw invocation.
--
-- Table.Law uses the same ownership decisions and grants throughout.
-- Table.Checked takes a finite check of the issued work. Derive the
-- invocation, its unique result and the ready table for every guard
-- release. Recover the work and root choice accepted by this check.
-- Compare the returned writable image with the whole held page
-- before deriving the live read. This route asks for no local
-- ABI proof. The other routes use successful invocations and local
-- contracts without a checked budget. They interpret pending reads
-- in the held private version. Table.Run and Table.ByService match
-- callbacks to scheduled writes, including the full ordered subtree
-- batch at descent. Table.ByService accepts a relation over
-- replies at unsupported calls. Its local rules apply to the whole
-- relation before selecting a successful run. Prove the live read
-- directly when no erase is pending. Otherwise identify the handle,
-- page, slot, width and span. Characterize agreement of complete
-- pages and agreement of the value bytes separately.
-- The additional Table.Recursive conclusion reads pre-pop
-- return slots in frame order and checks them against the local
-- frame semantics on descent. Derive the recursive reply and
-- the subtree batch. Blocks.Law provides a local check for that
-- replay. Log the actual block entries by depth and helper. At each
-- projected prefix check the next PC. For the final block require a
-- native return at the same PC and agreement with the register read
-- after its statements. Derive the reply from the primitive inputs.
-- Physical.Law checks the resulting pages against the private
-- version before each write. On this route the service reports
-- page numbers, complete images or retirements, and a version
-- counter on the machine states. Start the counter at zero on
-- descent and read it after each returning transition. Derive
-- the per-frame charges, the cursor at the final return and the
-- transition of the store on each step. Later root publications
-- may follow the same descent in the service history.
-- Table.ByHistory takes a relation over service replies. Check
-- every permitted reply against the local rules on the original
-- relation. For every successful return, recover the subtree
-- publications from per-frame observations. Read the count and
-- result slot in that same terminal state. This also identifies
-- the slot when the local rules supply no reader. Two returns
-- may expose the same caller memory at different machine states.
-- Table.BySlot uses the caller's slot before popping the public
-- frame. For a hit, Table.ByRoot also observes the finisher's
-- arguments, block visits, exit instruction, and cell before and
-- after the pop. Decode both event lists on every edge. Read the
-- header operands and constructor site from the captured call.
-- Identify each builder by its loans. At the return of build,
-- require the same handle and image in the two slots. Replay
-- the header constructor on its actual operands and compare its
-- inputs and the builder's page with the primitive reservation.
-- The cell value and the writes follow from those checks. Other
-- ordinary callbacks still match their schedule.
-- These versioned routes also derive the worker result and root
-- from earlier observations. They require each new value to match
-- a store or finisher reply. Unchanged fields must be preserved at
-- transfer endpoints. Derive the actual return instructions from
-- each projected return. On all other worker transfers, use the
-- installed interpreter to prove that the frame cannot be popped.
-- A client can supply the observed successor and constructor result
-- as before. To derive them, supply the following local observations.
-- Read the saved caller and return link before the last pop of a
-- nested worker or passive wrapper call. Derive each drop target
-- from the installed instruction or the call consuming the owner.
-- For BtreeHeader::new during insertion, read the input slots and
-- check the length of the call and the copy back to the worker.
-- Derive the aggregate from the ten captured statements.
-- Check that the worker returns immediately and that wrappers end
-- storage only for unrelated locals. Replay each wrapper up to
-- the edit to determine the destination and exclude an earlier
-- return. In both interpreters a direct edit call must either fail
-- or push the child with its specified destination and continuation.
-- The adapter links the live arguments and the private state.
-- Every branch after the child stays within a set of blocks that
-- cannot invoke the child again. Check the
-- result and root after the child returns and each new answer just
-- after assignment. Read the header from the original table address
-- in the machine's current allocations. Follow all four reborrows
-- through helper construction and the two nested calls.
-- Read key and value operands as typed arguments and then as byte
-- slices on entry to the worker. Decode the old guard from live
-- results and caller destinations. For insertion, compare the span
-- of the live mutable guard with the original value. At each read
-- and on final cleanup require the destination page of the leaf
-- write containing that row. Check the release queue payload
-- and Vec against the receiver. On removal read
-- every delete_key argument and reply used by the projection,
-- including the slot returned by each recursive deletion frame.
-- For a partial branch read both vectors using the captured layouts.
-- On insertion inspect the borrowed pair, child and key queues,
-- tracker, header and recursive returns. Require the mutable loan
-- to span the value field of the requested key in the live leaf.
-- Preserve live fields across later transfers. The return block
-- can end storage for other locals.
-- Compare the exit observations with the fields on entry to it.
-- Compare the transaction at the endpoints of statement prefixes
-- and passive calls. Compare the count at wrapper block
-- entry to the count at the jump destination, passive call exit,
-- child entry or return. Check both sides of each pop. Entry starts at
-- zero and every reached return has exactly the count of issued
-- publications, even on a history with repeated private images.
-- Release reads the pending slot from the actual guard, and every
-- release produces a ready table in the same transaction.
noncomputable def specs : SpecsV2 :=
  { Direct.specs with property := fun p =>
      Direct.specs.property p ∧ p.bodies[0]? = some GetSeq.body_14 ∧
      Production ∧ Native ∧
      (Machine.Checked ∧ EditCheck.Worker.Law ∧ Plan.Law ∧ Table.Law) ∧ Machine.Driven }

end Update
