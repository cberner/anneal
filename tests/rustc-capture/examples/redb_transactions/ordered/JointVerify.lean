-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import JointSpec
import OrderedVerify
import TxVerify
import DirectoryMapProof
import PublicMapProof
import GuardOpsProof
import PublicIsolationProof
import PublicScanProof
import OrderedCallsProof
import OrderedTreesProof
import SharedViewProof
import PageEventsProof
import PageLineageProof
import TableCallerProof
import TableEventsProof
import MoveGrantsProof
import MoveStoreProof
import MoveTableProof
import QueryCallsProof
import ReaderEventsProof
import StagedEditsProof
import ChecksumWritesProof
import FinalRootsProof
import WriteDirectoryProof
import DirectoryHeadsProof
import PublishHeadsProof
import CloseEventsProof
import SideWritesProof
import PublicDriverProof
import PublicAnswersProof
import RangeLogProof
import SnapshotExampleProof
import TypedCallsProof
import HeaderFramesProof
import DeferredCallsProof
import DeferredLiveProof
import ReaderFramesProof
import ReleaseLiveProof
import ReaderLiveProof
import PageScopeProof
import DraftPagesProof
import FlushPagesProof
import PageHistoryProof
import PostFramesProof
import PostFailureProof
import PostCallsProof
import SubmitCallsProof
import DurableCallsProof
import FlushCallsProof
import ReleaseScanProof
import DurableLiveProof
import DurableExampleProof
import TypedStepsProof
import RollFramesProof
import UndoCallsProof
import CancelCallsProof
import CancelLiveProof
import EarlyCallsProof
import EarlyLiveProof
import LiveDriverProof
import LiveSnapshotProof
import LiveExampleProof
import ShardFramesProof
import TrackingFramesProof
import RetireFramesProof
import PoolFramesProof
import EditFramesProof
import PageCallsProof
import PendingScanProof
import ReservationProof
import RetryFramesProof
import GrantFramesProof
import HorizonFramesProof
import ClaimFramesProof
import ProcessLinesProof
import ProcessFramesProof
import SweepRecordsProof
import CheckedExitProof
import FiniteTableProof
import TablePaymentProof
import WorkerTraceProof
import DeferredTurnsProof
import DurableTurnsProof
import DurableRowsProof
import EarlyTurnsProof
import MaterializeProof
import BatchHistoryProof
import SystemSplitProof
import TypedBoundsProof
import MergePlanProof
import MergeFramesProof
import MoveRetireProof
import MarkFramesProof
import RegionLimitsProof
import FirstWriteProof
import BitmapSearchProof
import TakePlanProof
import TakeFramesProof
import LowestPlanProof
import LowestExtentProof
import LowestLoopProof
import LowestFramesProof
import CandidateProof
import RegionScanProof
import RegionCallsProof
import TypedPathProof
import SlotChoiceProof
import MirEvalProof
import ReplayDeviceProof
import BarrierRunProof
import BitRunProof
import DecrementRunProof
import LockRunProof
import TagRunProof
import ReaderRunProof
import ReadServiceProof
import SubmitRunProof
import PinRunProof
import PinLiveProof
import UndoRunProof
import CancelRunProof
import PublishRunProof
import PageRequestsProof
import PageRoutesProof
import PublishSiteProof
import FreeOrderProof
import FreeTailProof
import TrimPolicyProof
import TrimTurnsProof
import TrimWithdrawProof
import TrimCutProof
import TrimRunProof
import TrimLiveProof
import TrimExampleProof
import TrimRecordProof
import TrimBatchProof
import DeviceImageProof
import TagImageProof
import ReaderImageProof
import SubmitImageProof
import CommitImageProof
import LockImageProof
import EntryImageProof
import ReleaseImageProof
import BuildImageProof
import OpenImageProof
import ImageExampleProof
import ReaderExampleProof
import GrantSizeProof
import DeviceCallProof
import CeilRunProof
import SpanRunProof
import AllocRunProof
import AllocEntryProof
import PageWordProof
import GrantImageProof
import FirstGrantProof
import FileGrowthProof
import ExtendGridProof
import GrowMathProof
import GrowRunProof
import ClaimGridProof
import GrowDispatchProof
import AllocFailureProof
import AllocStopProof
import UndoImageProof
import CancelImageProof
import SavedSpaceProof
import UndoLayoutProof
import SavedAbortProof
import AbortExampleProof
import BarrierImageProof
import PublishImageProof
import DeferredDeviceProof
import DurableDeviceProof
import DeferredImageProof
import DurableImageProof
import ClaimDeviceProof
import RecycleRunProof
import ClaimImageProof
import QueueDeviceProof
import ProcessDeviceProof
import ProcessImageProof
import HorizonDeviceProof
import HorizonImageProof
import WorkImageProof
import SweepImageProof
import SweepDeviceProof
import SweepLinkProof
import EarlyDeviceProof
import EarlyImageProof
import AfterReleaseProof
import PostDeviceProof
import PostImageProof
import ReturningCallProof
import MachineHistoryProof
import MachineSnapshotProof
import MachineSupplyProof
import ShardIndexProof
import ShardDeviceProof
import PageDeviceProof
import WriteGateProof
import OwnershipImageProof
import SaveCounterProof
import SaveBatchProof
import SaveGuardProof
import SaveNameProof
import SaveOwnerProof
import SweepStopProof
import SweepHandoffProof
import LayoutMathProof
import RegionBuildProof
import LayoutBuildProof
import LayoutReadProof
import LayoutStackProof

namespace MVCC.Joint
open Trusted.MirSemantics

theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, result⟩ := Ordered.verify
  have tables := OrderedTrees.law result.2.1 result.2.2.1
  have caller := TableCaller.law result.1.2.2.2.2.1.2.2.2 result.2.1
  have finite := FiniteTable.law result.1.2.2.2.2.1.2.2.2 result.2.1
  have events := TableEvents.law finite
  have requests := PageRequests.law result.1.1.2.2.2.1
  have moves := MoveTable.law result.2.1
  have readers := ReaderEvents.law tables
  have edits := StagedEdits.law tables events moves
  have writes := WriteDirectory.law events
  have heads := DirectoryHeads.law edits events
  have closes := CloseEvents.law writes
  have driver := PublicDriver.law readers edits heads closes
  have drafts := DraftPages.law driver events moves
  have recorded := LiveDriver.law driver drafts tables writes
  have acquisitions := ReaderLive.law driver tables
  have snapshots := LiveSnapshot.law recorded acquisitions
  have joined : Results := {
    transactions := TxVerify.verify
    revision := rfl
    tableBytes := TableBytes.law
    treeStorage := TreeStorage.law
    directoryMap := DirectoryMap.law
    publicMap := PublicMap.law
    guardOps := GuardOps.law
    publicIsolation := PublicIsolation.law
    publicScan := PublicScan.law
    orderedCalls := OrderedCalls.law
    orderedTrees := tables
    sharedView := SharedView.law tables
    pageEvents := PageEvents.law
    pageLineage := PageLineage.law
    tableCaller := caller
    tableEvents := events
    moveGrants := MoveGrants.law
    moveStore := MoveStore.law
    moveTable := moves
    queryCalls := QueryCalls.law tables
    readerEvents := readers
    stagedEdits := edits
    checksumWrites := ChecksumWrites.law
    finalRoots := FinalRoots.law
    writeDirectory := writes
    directoryHeads := heads
    publishHeads := PublishHeads.law
    closeEvents := closes
    sideWrites := SideWrites.law
    publicDriver := driver
    publicAnswers := PublicAnswers.law tables
    publicSnapshot := PublicSnapshot.law driver tables
    rangeLog := RangeLog.law
    snapshotExample := SnapshotExample.law driver tables
    typedCalls := TypedCalls.law
    headerFrames := HeaderFrames.law
    deferredCalls := DeferredCalls.law
    deferredLive := DeferredLive.law driver drafts writes
    readerFrames := ReaderFrames.law
    releaseLive := ReleaseLive.law driver
    readerLive := acquisitions
    pageScope := PageScope.law
    draftPages := drafts
    flushPages := FlushPages.law
    pageHistory := PageHistory.law
    postFrames := PostFrames.law
    postFailure := PostFailure.law
    postCalls := PostCalls.law
    submitCalls := SubmitCalls.law
    durableCalls := DurableCalls.law
    flushCalls := FlushCalls.law drafts
    releaseScan := ReleaseScan.law
    durableLive := DurableLive.law driver drafts
    durableExample := DurableExample.law driver drafts
    typedSteps := TypedSteps.law
    rollFrames := RollFrames.law
    undoCalls := UndoCalls.law
    cancelCalls := CancelCalls.law
    cancelLive := CancelLive.law driver
    earlyCalls := EarlyCalls.law
    earlyLive := EarlyLive.law driver
    liveDriver := recorded
    liveSnapshot := snapshots
    liveExample := LiveExample.law recorded acquisitions snapshots
    shardFrames := ShardFrames.law
    trackingFrames := TrackingFrames.law
    retireFrames := RetireFrames.law
    poolFrames := PoolFrames.law
    editFrames := EditFrames.law
    pageCalls := PageCalls.law
    pendingScan := PendingScan.law
    reservation := Reservation.law
    retryFrames := RetryFrames.law
    grantFrames := GrantFrames.law
    horizonFrames := HorizonFrames.law
    claimFrames := ClaimFrames.law
    processLines := ProcessLines.law
    processFrames := ProcessFrames.law
    sweepRecords := SweepRecords.law
    checkedExit := CheckedExit.law
    finiteTable := finite
    tablePayment := TablePayment.law finite events
    workerTrace := WorkerTrace.law
    deferredTurns := DeferredTurns.law
    durableTurns := DurableTurns.law
    durableRows := DurableRows.law
    earlyTurns := EarlyTurns.law
    materialize := Materialize.law
    batchHistory := BatchHistory.law recorded acquisitions
    systemSplit := SystemSplit.law
    typedBounds := TypedBounds.law tables
    mergePlan := MergePlan.law
    mergeFrames := MergeFrames.law
    moveRetire := MoveRetire.law
    markFrames := MarkFrames.law
    regionLimits := RegionLimits.law
    firstWrite := FirstWrite.law result.1.2.2.2.2.1.2.2.1 (TablePayment.law finite events)
    bitmapSearch := BitmapSearch.law
    takePlan := TakePlan.law
    takeFrames := TakeFrames.law
    lowestPlan := LowestPlan.law
    lowestExtent := LowestExtent.law
    lowestLoop := LowestLoop.law
    lowestFrames := LowestFrames.law
    candidate := Candidate.law
    regionScan := RegionScan.law
    regionCalls := RegionCalls.law
    typedPath := TypedPath.law
    slotChoice := SlotChoice.law
    mirEval := MirEval.law
    replayDevice := ReplayDevice.law
    barrierRun := BarrierRun.law
    bitRun := BitRun.law
    decrementRun := DecrementRun.law
    lockRun := LockRun.law
    tagRun := TagRun.law
    readerRun := ReaderRun.law
    readService := ReadService.law
    submitRun := SubmitRun.law
    pinRun := PinRun.law
    pinLive := PinLive.law
    undoRun := UndoRun.law
    cancelRun := CancelRun.law
    publishRun := PublishRun.law
    pageRequests := requests
    pageRoutes := PageRoutes.law requests events
    publishSite := PublishSite.law
    freeOrder := FreeOrder.law
    freeTail := FreeTail.law
    trimPolicy := TrimPolicy.law
    trimTurns := TrimTurns.law
    trimWithdraw := TrimWithdraw.law
    trimCut := TrimCut.law
    trimRun := TrimRun.law
    trimLive := TrimLive.law driver drafts
    trimExample := TrimExample.law driver drafts
    trimRecord := TrimRecord.law
    trimBatch := TrimBatch.law
    deviceImage := DeviceImage.law
    tagImage := TagImage.law
    readerImage := ReaderImage.law recorded
    submitImage := SubmitImage.law
    commitImage := CommitImage.law recorded
    lockImage := LockImage.law
    entryImage := EntryImage.law
    releaseImage := ReleaseImage.law recorded
    buildImage := BuildImage.law
    openImage := OpenImage.law recorded
    imageExample := ImageExample.law recorded
    readerExample := ReaderExample.law recorded
    grantSize := GrantSize.law
    deviceCall := DeviceCall.law
    ceilRun := CeilRun.law
    spanRun := SpanRun.law
    allocRun := AllocRun.law
    allocEntry := AllocEntry.law
    pageWord := PageWord.law
    grantImage := GrantImage.law
    firstGrant := FirstGrant.law
    fileGrowth := FileGrowth.law
    extendGrid := ExtendGrid.law
    growMath := GrowMath.law
    growRun := GrowRun.law
    claimGrid := ClaimGrid.law
    growDispatch := GrowDispatch.law
    layoutMath := LayoutMath.law
    regionBuild := RegionBuild.law
    layoutBuild := LayoutBuild.law
    layoutRead := LayoutRead.law
    layoutStack := LayoutStack.law
    allocFailure := AllocFailure.law
    allocStop := AllocStop.law
    undoImage := UndoImage.law
    cancelImage := CancelImage.law recorded
    savedSpace := SavedSpace.law
    undoLayout := UndoLayout.law
    savedAbort := SavedAbort.law recorded
    abortExample := AbortExample.law recorded
    barrierImage := BarrierImage.law
    publishImage := PublishImage.law
    deferredDevice := DeferredDevice.law
    durableDevice := DurableDevice.law
    deferredImage := DeferredImage.law recorded
    durableImage := DurableImage.law recorded
    claimDevice := ClaimDevice.law
    recycleRun := RecycleRun.law
    claimImage := ClaimImage.law
    queueDevice := QueueDevice.law
    processDevice := ProcessDevice.law
    processImage := ProcessImage.law
    horizonDevice := HorizonDevice.law
    horizonImage := HorizonImage.law
    workImage := WorkImage.law
    sweepImage := SweepImage.law
    sweepDevice := SweepDevice.law
    sweepLink := SweepLink.law
    earlyDevice := EarlyDevice.law
    earlyImage := EarlyImage.law recorded
    afterRelease := AfterRelease.law
    postDevice := PostDevice.law
    postImage := PostImage.law
    returningCall := ReturningCall.law recorded writes
    machineHistory := MachineHistory.law recorded writes
    machineSnapshot := MachineSnapshot.law recorded writes (PublicSnapshot.law driver tables)
    machineSupply := MachineSupply.law recorded
    sweepHandoff := SweepHandoff.law writes
    sweepStop := SweepStop.law writes
    shardIndex := ShardIndex.law
    shardDevice := ShardDevice.law
    pageDevice := PageDevice.law
    writeGate := WriteGate.law
    ownershipImage := OwnershipImage.law
    saveCounter := SaveCounter.law
    saveBatch := SaveBatch.law
    saveGuard := SaveGuard.law
    saveName := SaveName.law
    saveOwner := SaveOwner.law
  }
  exact ⟨scope, width, profile, present, entry, unique, safe, result, joined⟩

end MVCC.Joint
