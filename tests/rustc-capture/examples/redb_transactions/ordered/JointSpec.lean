-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes the selected table name is a valid UTF-8 string.
-- anneal-assumes the normal table uses byte-slice keys and values.
-- anneal-assumes each ordered call supplies its real primitive replies.
-- anneal-assumes the primitive ABI and page service model the real calls.
-- anneal-assumes the physical counter reads report actual page deliveries.
-- anneal-assumes driver events follow the actual calls and loop cuts.
-- anneal-assumes faithful primitive memory views and nested call replies.
-- anneal-assumes the layout and bitmap services supply the actual extents.
-- anneal-assumes the directory and table have separate page allocations.
-- anneal-assumes checksum writes replace only the decoded child slots.
-- anneal-assumes system tree lineage and labels outside the data trees.
-- anneal-assumes nonprojected table links are included in the page graph.
-- anneal-assumes unrelated schemas retain their own page lineage.
-- anneal-assumes the queue entries describe actual retirement calls.
-- anneal-assumes fresh zero savepoint counters and no counter reload.
-- anneal-assumes every issued savepoint pair is counted, even on error.
-- anneal-assumes NEXT_SAVEPOINT_TABLE's extra successor fits u64.
-- anneal-assumes one thread, no reentry and no crash or recovery.

prelude
import OrderedSpec
import TxSpec
import TxProgram
import DirectoryMap
import PublicMap
import GuardOps
import PublicIsolation
import PublicScan
import OrderedCalls
import OrderedTrees
import SharedView
import PageEvents
import PageLineage
import TableCaller
import TableEvents
import MoveGrants
import MoveStore
import MoveTable
import QueryCalls
import ReaderEvents
import StagedEdits
import ChecksumWrites
import FinalRoots
import WriteDirectory
import DirectoryHeads
import PublishHeads
import CloseEvents
import SideWrites
import PublicDriver
import PublicAnswers
import PublicSnapshot
import RangeLog
import SnapshotExample
import TypedCalls
import HeaderFrames
import DeferredCalls
import DeferredLive
import ReaderFrames
import ReleaseLive
import ReaderLive
import PageScope
import DraftPages
import FlushPages
import PageHistory
import PostFrames
import PostFailure
import PostCalls
import SubmitCalls
import DurableCalls
import FlushCalls
import ReleaseScan
import DurableLive
import DurableExample
import TypedSteps
import RollFrames
import UndoCalls
import CancelCalls
import CancelLive
import EarlyCalls
import EarlyLive
import LiveDriver
import LiveSnapshot
import LiveExample
import ShardFrames
import TrackingFrames
import RetireFrames
import PoolFrames
import EditFrames
import PageCalls
import PendingScan
import Reservation
import RetryFrames
import GrantFrames
import HorizonFrames
import ClaimFrames
import ProcessLines
import ProcessFrames
import SweepRecords
import CheckedExit
import FiniteTable
import TablePayment
import WorkerTrace
import DeferredTurns
import DurableTurns
import DurableRows
import EarlyTurns
import Materialize
import BatchHistory
import SystemSplit
import TypedBounds
import MergePlan
import MergeFrames
import MoveRetire
import MarkFrames
import RegionLimits
import FirstWrite
import BitmapSearch
import TakePlan
import TakeFrames
import LowestPlan
import LowestExtent
import LowestLoop
import LowestFrames
import Candidate
import RegionScan
import RegionCalls
import TypedPath
import SlotChoice
import MirEval
import ReplayDevice
import BarrierRun
import BitRun
import DecrementRun
import LockRun
import TagRun
import ReaderRun
import ReadService
import SubmitRun
import PinRun
import PinLive
import UndoRun
import CancelRun
import PublishRun
import PageRequests
import PageRoutes
import PublishSite
import FreeOrder
import FreeTail
import TrimPolicy
import TrimTurns
import TrimWithdraw
import TrimCut
import TrimRun
import TrimLive
import TrimExample
import TrimRecord
import TrimBatch
import DeviceImage
import TagImage
import ReaderImage
import SubmitImage
import CommitImage
import LockImage
import EntryImage
import ReleaseImage
import BuildImage
import OpenImage
import ImageExample
import ReaderExample
import GrantSize
import DeviceCall
import CeilRun
import SpanRun
import AllocRun
import AllocEntry
import PageWord
import GrantImage
import FirstGrant
import FileGrowth
import ExtendGrid
import GrowMath
import GrowRun
import ClaimGrid
import GrowDispatch
import AllocFailure
import AllocStop
import UndoImage
import CancelImage
import SavedSpace
import UndoLayout
import SavedAbort
import AbortExample
import BarrierImage
import PublishImage
import DeferredDevice
import DurableDevice
import DeferredImage
import DurableImage
import ClaimDevice
import RecycleRun
import ClaimImage
import QueueDevice
import ProcessDevice
import ProcessImage
import HorizonDevice
import HorizonImage
import WorkImage
import SweepImage
import SweepDevice
import SweepLink
import EarlyDevice
import EarlyImage
import AfterRelease
import PostDevice
import PostImage
import ReturningCall
import MachineHistory
import MachineSnapshot
import MachineSupply
import ShardIndex
import ShardDevice
import PageDevice
import WriteGate
import OwnershipImage
import SaveCounter
import SaveBatch
import SaveGuard
import SaveName
import SaveOwner
import SweepStop
import SweepHandoff
import LayoutMath
import RegionBuild
import LayoutBuild
import LayoutRead
import LayoutStack

namespace MVCC.Joint
open Trusted.MirSemantics

-- Recapture the ordered program as primary. The three transaction
-- ID roots have their own totality and operational safety proof here
-- and their own selected-unit receipt from this same source inventory.
structure Results : Prop where
  transactions : UnitTheoremV2 ⟨TxProgram.program, TxSpec.specs⟩
  revision : Links.revision = MirView.orderedSources
  tableBytes : TableBytes.Law
  treeStorage : TreeStorage.Law
  directoryMap : DirectoryMap.Law
  publicMap : PublicMap.Law
  guardOps : GuardOps.Law
  publicIsolation : PublicIsolation.Law
  publicScan : PublicScan.Law
  orderedCalls : OrderedCalls.Law
  orderedTrees : OrderedTrees.Law
  sharedView : SharedView.Law
  pageEvents : PageEvents.Law
  pageLineage : PageLineage.Law
  tableCaller : TableCaller.Law
  tableEvents : TableEvents.Law
  moveGrants : MoveGrants.Law
  moveStore : MoveStore.Law
  moveTable : MoveTable.Law
  queryCalls : QueryCalls.Law
  readerEvents : ReaderEvents.Law
  stagedEdits : StagedEdits.Law
  checksumWrites : ChecksumWrites.Law
  finalRoots : FinalRoots.Law
  writeDirectory : WriteDirectory.Law
  directoryHeads : DirectoryHeads.Law
  publishHeads : PublishHeads.Law
  closeEvents : CloseEvents.Law
  sideWrites : SideWrites.Law
  publicDriver : PublicDriver.Law
  publicAnswers : PublicAnswers.Law
  publicSnapshot : PublicSnapshot.Law
  rangeLog : RangeLog.Law
  snapshotExample : SnapshotExample.Law
  typedCalls : TypedCalls.Law
  headerFrames : HeaderFrames.Law
  deferredCalls : DeferredCalls.Law
  deferredLive : DeferredLive.Law
  readerFrames : ReaderFrames.Law
  releaseLive : ReleaseLive.Law
  readerLive : ReaderLive.Law
  pageScope : PageScope.Law
  draftPages : DraftPages.Law
  flushPages : FlushPages.Law
  pageHistory : PageHistory.Law
  postFrames : PostFrames.Law
  postFailure : PostFailure.Law
  postCalls : PostCalls.Law
  submitCalls : SubmitCalls.Law
  durableCalls : DurableCalls.Law
  flushCalls : FlushCalls.Law
  releaseScan : ReleaseScan.Law
  durableLive : DurableLive.Law
  durableExample : DurableExample.Law
  typedSteps : TypedSteps.Law
  rollFrames : RollFrames.Law
  undoCalls : UndoCalls.Law
  cancelCalls : CancelCalls.Law
  cancelLive : CancelLive.Law
  earlyCalls : EarlyCalls.Law
  earlyLive : EarlyLive.Law
  liveDriver : LiveDriver.Law
  liveSnapshot : LiveSnapshot.Law
  liveExample : LiveExample.Law
  shardFrames : ShardFrames.Law
  trackingFrames : TrackingFrames.Law
  retireFrames : RetireFrames.Law
  poolFrames : PoolFrames.Law
  editFrames : EditFrames.Law
  pageCalls : PageCalls.Law
  pendingScan : PendingScan.Law
  reservation : Reservation.Law
  retryFrames : RetryFrames.Law
  grantFrames : GrantFrames.Law
  horizonFrames : HorizonFrames.Law
  claimFrames : ClaimFrames.Law
  processLines : ProcessLines.Law
  processFrames : ProcessFrames.Law
  sweepRecords : SweepRecords.Law
  checkedExit : CheckedExit.Law
  finiteTable : FiniteTable.Law
  tablePayment : TablePayment.Law
  workerTrace : WorkerTrace.Law
  deferredTurns : DeferredTurns.Law
  durableTurns : DurableTurns.Law
  durableRows : DurableRows.Law
  earlyTurns : EarlyTurns.Law
  materialize : Materialize.Law
  batchHistory : BatchHistory.Law
  systemSplit : SystemSplit.Law
  typedBounds : TypedBounds.Law
  mergePlan : MergePlan.Law
  mergeFrames : MergeFrames.Law
  moveRetire : MoveRetire.Law
  markFrames : MarkFrames.Law
  regionLimits : RegionLimits.Law
  firstWrite : FirstWrite.Law
  bitmapSearch : BitmapSearch.Law
  takePlan : TakePlan.Law
  takeFrames : TakeFrames.Law
  lowestPlan : LowestPlan.Law
  lowestExtent : LowestExtent.Law
  lowestLoop : LowestLoop.Law
  lowestFrames : LowestFrames.Law
  candidate : Candidate.Law
  regionScan : RegionScan.Law
  regionCalls : RegionCalls.Law
  typedPath : TypedPath.Law
  slotChoice : SlotChoice.Law
  mirEval : MirEval.Law
  replayDevice : ReplayDevice.Law
  barrierRun : BarrierRun.Law
  bitRun : BitRun.Law
  decrementRun : DecrementRun.Law
  lockRun : LockRun.Law
  tagRun : TagRun.Law
  readerRun : ReaderRun.Law
  readService : ReadService.Law
  submitRun : SubmitRun.Law
  pinRun : PinRun.Law
  pinLive : PinLive.Law
  undoRun : UndoRun.Law
  cancelRun : CancelRun.Law
  publishRun : PublishRun.Law
  pageRequests : PageRequests.Law
  pageRoutes : PageRoutes.Law
  publishSite : PublishSite.Law
  freeOrder : FreeOrder.Law
  freeTail : FreeTail.Law
  trimPolicy : TrimPolicy.Law
  trimTurns : TrimTurns.Law
  trimWithdraw : TrimWithdraw.Law
  trimCut : TrimCut.Law
  trimRun : TrimRun.Law
  trimLive : TrimLive.Law
  trimExample : TrimExample.Law
  trimRecord : TrimRecord.Law
  trimBatch : TrimBatch.Law
  deviceImage : DeviceImage.Law
  tagImage : TagImage.Law
  readerImage : ReaderImage.Law
  submitImage : SubmitImage.Law
  commitImage : CommitImage.Law
  lockImage : LockImage.Law
  entryImage : EntryImage.Law
  releaseImage : ReleaseImage.Law
  buildImage : BuildImage.Law
  openImage : OpenImage.Law
  imageExample : ImageExample.Law
  readerExample : ReaderExample.Law
  grantSize : GrantSize.Law
  deviceCall : DeviceCall.Law
  ceilRun : CeilRun.Law
  spanRun : SpanRun.Law
  allocRun : AllocRun.Law
  allocEntry : AllocEntry.Law
  pageWord : PageWord.Law
  grantImage : GrantImage.Law
  firstGrant : FirstGrant.Law
  fileGrowth : FileGrowth.Law
  extendGrid : ExtendGrid.Law
  growMath : GrowMath.Law
  growRun : GrowRun.Law
  claimGrid : ClaimGrid.Law
  growDispatch : GrowDispatch.Law
  allocFailure : AllocFailure.Law
  allocStop : AllocStop.Law
  undoImage : UndoImage.Law
  cancelImage : CancelImage.Law
  savedSpace : SavedSpace.Law
  undoLayout : UndoLayout.Law
  savedAbort : SavedAbort.Law
  abortExample : AbortExample.Law
  barrierImage : BarrierImage.Law
  publishImage : PublishImage.Law
  deferredDevice : DeferredDevice.Law
  durableDevice : DurableDevice.Law
  deferredImage : DeferredImage.Law
  durableImage : DurableImage.Law
  claimDevice : ClaimDevice.Law
  recycleRun : RecycleRun.Law
  claimImage : ClaimImage.Law
  queueDevice : QueueDevice.Law
  processDevice : ProcessDevice.Law
  processImage : ProcessImage.Law
  horizonDevice : HorizonDevice.Law
  horizonImage : HorizonImage.Law
  workImage : WorkImage.Law
  sweepImage : SweepImage.Law
  sweepDevice : SweepDevice.Law
  sweepLink : SweepLink.Law
  earlyDevice : EarlyDevice.Law
  earlyImage : EarlyImage.Law
  afterRelease : AfterRelease.Law
  postDevice : PostDevice.Law
  postImage : PostImage.Law
  returningCall : ReturningCall.Law
  machineHistory : MachineHistory.Law
  machineSnapshot : MachineSnapshot.Law
  machineSupply : MachineSupply.Law
  shardIndex : ShardIndex.Law
  shardDevice : ShardDevice.Law
  pageDevice : PageDevice.Law
  writeGate : WriteGate.Law
  ownershipImage : OwnershipImage.Law
  saveCounter : SaveCounter.Law
  saveBatch : SaveBatch.Law
  saveGuard : SaveGuard.Law
  saveName : SaveName.Law
  saveOwner : SaveOwner.Law
  sweepStop : SweepStop.Law
  sweepHandoff : SweepHandoff.Law
  layoutMath : LayoutMath.Law
  regionBuild : RegionBuild.Law
  layoutBuild : LayoutBuild.Law
  layoutRead : LayoutRead.Law
  layoutStack : LayoutStack.Law

noncomputable def specs : SpecsV2 :=
  { Ordered.specs with property := fun p => Ordered.specs.property p ∧ Results }

end MVCC.Joint
