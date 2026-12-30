// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compose checked inputs, then verify all the Lean code in a new unit.
//!
//! A receipt identifies inputs. It is never a substitute for a theorem.
//! Replay the primary capture of Ordered.verify and every controller
//! observation. Replay the three ID roots as a second UnitTheoremV2,
//! using their original capture with an independent namespace.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{CONTROLLERS, LEAN, Result, bridge, sources};

const REVISION: &str = "c64caaa41b960e0daa5bb3e06e91f88387c39dda";
const PIN: &str = "68abd670f45909e280a5183fc39e93c0d447c02508a805d610735511b8639a84";
const SPEC: &[&str] = &[
    "TableBytes",
    "TreeStorage",
    "DirectoryMap",
    "PublicMap",
    "GuardOps",
    "PublicIsolation",
    "PublicScan",
    "OrderedCalls",
    "OrderedTrees",
    "SharedView",
    "PageEvents",
    "PageLineage",
    "TableCaller",
    "TableEvents",
    "MoveGrants",
    "MoveStore",
    "MoveTable",
    "QueryCalls",
    "ReaderEvents",
    "StagedEdits",
    "ChecksumWrites",
    "FinalRoots",
    "WriteDirectory",
    "DirectoryHeads",
    "PublishHeads",
    "CloseEvents",
    "SideWrites",
    "PublicDriver",
    "PublicAnswers",
    "PublicSnapshot",
    "RangeLog",
    "SnapshotExample",
    "TypedCalls",
    "HeaderFrames",
    "DeferredCalls",
    "DeferredLive",
    "ReaderFrames",
    "ReleaseLive",
    "ReaderLive",
    "PageScope",
    "DraftPages",
    "FlushPages",
    "PageHistory",
    "PostFrames",
    "PostFailure",
    "PostCalls",
    "SubmitCalls",
    "DurableCalls",
    "FlushCalls",
    "ReleaseScan",
    "DurableLive",
    "DurableExample",
    "TypedSteps",
    "RollFrames",
    "UndoCalls",
    "CancelCalls",
    "CancelLive",
    "EarlyCalls",
    "EarlyLive",
    "LiveDriver",
    "LiveSnapshot",
    "LiveExample",
    "ShardFrames",
    "TrackingFrames",
    "RetireFrames",
    "PoolFrames",
    "EditFrames",
    "PageCalls",
    "PendingScan",
    "Reservation",
    "RetryFrames",
    "GrantFrames",
    "HorizonFrames",
    "ClaimFrames",
    "ProcessLines",
    "ProcessFrames",
    "SweepRecords",
    "CheckedExit",
    "FiniteTable",
    "TablePayment",
    "WorkerTrace",
    "DeferredTurns",
    "DurableTurns",
    "DurableRows",
    "EarlyTurns",
    "Materialize",
    "BatchHistory",
    "SystemSplit",
    "TypedBounds",
    "MergePlan",
    "MergeFrames",
    "MoveRetire",
    "MarkFrames",
    "RegionLimits",
    "FirstWrite",
    "BitmapSearch",
    "TakePlan",
    "TakeFrames",
    "LowestPlan",
    "LowestExtent",
    "LowestLoop",
    "LowestFrames",
    "Candidate",
    "RegionScan",
    "RegionCalls",
    "TypedPath",
    "SlotChoice",
    "MirEval",
    "ReplayDevice",
    "BarrierRun",
    "BitRun",
    "DecrementRun",
    "LockRun",
    "TagRun",
    "ReaderRun",
    "ReadService",
    "SubmitRun",
    "PinRun",
    "PinLive",
    "UndoRun",
    "CancelRun",
    "PublishRun",
    "PageRequests",
    "PageRoutes",
    "PublishSite",
    "FreeOrder",
    "FreeTail",
    "TrimPolicy",
    "TrimTurns",
    "TrimWithdraw",
    "TrimCut",
    "TrimRun",
    "TrimLive",
    "TrimExample",
    "TrimRecord",
    "TrimBatch",
    "DeviceImage",
    "TagImage",
    "ReaderImage",
    "SubmitImage",
    "CommitImage",
    "LockImage",
    "EntryImage",
    "ReleaseImage",
    "BuildImage",
    "OpenImage",
    "ImageExample",
    "ReaderExample",
    "GrantSize",
    "DeviceCall",
    "CeilRun",
    "SpanRun",
    "AllocCells",
    "AllocRun",
    "AllocEntry",
    "PageWord",
    "GrantImage",
    "FirstGrant",
    "FileGrowth",
    "ExtendGrid",
    "GrowMath",
    "GrowOps",
    "GrowRun",
    "ClaimGrid",
    "LayoutMath",
    "LayoutOps",
    "LayoutDevice",
    "RegionBuild",
    "LayoutBuild",
    "LayoutRead",
    "LayoutStack",
    "GrowDispatch",
    "AllocFailure",
    "AllocStop",
    "UndoImage",
    "CancelImage",
    "SavedSpace",
    "UndoLayout",
    "SavedAbort",
    "AbortExample",
    "BarrierImage",
    "PublishImage",
    "DeferredDevice",
    "DurableDevice",
    "DeferredImage",
    "DurableImage",
    "ClaimDevice",
    "RecycleRun",
    "ClaimImage",
    "QueueDevice",
    "ProcessDevice",
    "ProcessImage",
    "HorizonDevice",
    "HorizonImage",
    "WorkImage",
    "SweepImage",
    "SweepDevice",
    "SweepLink",
    "EarlyDevice",
    "EarlyImage",
    "AfterRelease",
    "PostDevice",
    "PostImage",
    "SweepHandoff",
    "SweepStop",
    "ReturningCall",
    "MachineHistory",
    "MachineSnapshot",
    "MachineSupply",
    "ShardIndex",
    "ShardDevice",
    "PageDevice",
    "WriteGate",
    "OwnershipImage",
    "SaveCounter",
    "SaveBatch",
    "SaveGuard",
    "SaveName",
    "SaveOwner",
    "JointSpec",
];
const PROOF: &[&str] = &[
    "TableBytesClient",
    "TableBytesProof",
    "TreeStorageClient",
    "TreeStorageProof",
    "DirectoryMapClient",
    "DirectoryMapProof",
    "PublicMapClient",
    "PublicMapProof",
    "GuardOpsClient",
    "GuardOpsProof",
    "PublicIsolationClient",
    "PublicIsolationProof",
    "PublicScanClient",
    "PublicScanProof",
    "OrderedCallsClient",
    "OrderedCallsProof",
    "OrderedTreesClient",
    "OrderedTreesProof",
    "SharedViewClient",
    "SharedViewProof",
    "PageEventsClient",
    "PageEventsProof",
    "PageLineageClient",
    "PageLineageProof",
    "TableCallerClient",
    "TableCallerProof",
    "TableEventsClient",
    "TableEventsProof",
    "MoveGrantsClient",
    "MoveGrantsProof",
    "MoveStoreClient",
    "MoveStoreProof",
    "MoveTableClient",
    "MoveTableProof",
    "QueryCallsClient",
    "QueryCallsProof",
    "ReaderEventsClient",
    "ReaderEventsProof",
    "StagedEditsClient",
    "StagedEditsProof",
    "ChecksumWritesClient",
    "ChecksumWritesProof",
    "FinalRootsClient",
    "FinalRootsProof",
    "WriteDirectoryClient",
    "WriteDirectoryProof",
    "DirectoryHeadsClient",
    "DirectoryHeadsProof",
    "PublishHeadsClient",
    "PublishHeadsProof",
    "CloseEventsClient",
    "CloseEventsProof",
    "SideWritesClient",
    "SideWritesProof",
    "PublicDriverClient",
    "PublicDriverProof",
    "PublicAnswersClient",
    "PublicAnswersProof",
    "PublicSnapshotClient",
    "PublicSnapshotProof",
    "SnapshotSchedule",
    "SnapshotPages",
    "SnapshotDatabase",
    "SnapshotHandles",
    "SnapshotChecks",
    "SnapshotClone",
    "SnapshotCleared",
    "RangeLogClient",
    "RangeLogProof",
    "SnapshotExampleClient",
    "SnapshotExampleProof",
    "TypedCallsClient",
    "TypedCallsProof",
    "HeaderFramesClient",
    "HeaderFramesProof",
    "DeferredCallsClient",
    "DeferredCallsProof",
    "DeferredLiveClient",
    "DeferredLiveProof",
    "TypedChoices",
    "DeferredRecords",
    "ReaderFramesClient",
    "ReaderFramesProof",
    "ReleaseLiveClient",
    "ReleaseLiveProof",
    "ReaderLiveClient",
    "ReaderLiveProof",
    "ReaderRecords",
    "PageScopeClient",
    "PageScopeProof",
    "DraftPagesClient",
    "DraftPagesProof",
    "PageCarry",
    "DraftClose",
    "DraftChange",
    "DraftMoves",
    "FlushPagesClient",
    "FlushPagesProof",
    "PageHistoryClient",
    "PageHistoryProof",
    "PostFramesClient",
    "PostFramesProof",
    "PostFailureClient",
    "PostFailureProof",
    "PostCallsClient",
    "PostCallsProof",
    "SubmitCallsClient",
    "SubmitCallsProof",
    "SubmitRecords",
    "DurableCallsClient",
    "DurableCallsProof",
    "DurableRecords",
    "FlushCallsClient",
    "FlushCallsProof",
    "ReleaseScanClient",
    "ReleaseScanProof",
    "DurableLiveClient",
    "DurableLiveProof",
    "DurableExampleClient",
    "DurableExampleProof",
    "TypedStepsClient",
    "TypedStepsProof",
    "RollFramesClient",
    "RollFramesProof",
    "RollLoop",
    "UndoCallsClient",
    "UndoCallsProof",
    "CallRecords",
    "UndoRecords",
    "CancelCallsClient",
    "CancelCallsProof",
    "CancelRecords",
    "CancelLiveClient",
    "CancelLiveProof",
    "EarlyCallsClient",
    "EarlyCallsProof",
    "EarlyRecords",
    "EarlyLiveClient",
    "EarlyLiveProof",
    "LiveDriverClient",
    "LiveDriverProof",
    "LiveSnapshotClient",
    "LiveSnapshotProof",
    "LiveExampleClient",
    "LiveExampleProof",
    "LiveTransfers",
    "ShardFramesClient",
    "ShardFramesProof",
    "TrackingFramesClient",
    "TrackingFramesProof",
    "RetireFramesClient",
    "RetireFramesProof",
    "PoolFramesClient",
    "PoolFramesProof",
    "EditFramesClient",
    "EditFramesProof",
    "PageCallsClient",
    "PageCallsProof",
    "PendingScanClient",
    "PendingScanProof",
    "PendingLoop",
    "ReservationClient",
    "ReservationProof",
    "RetryFramesClient",
    "RetryFramesProof",
    "GrantFramesClient",
    "GrantFramesProof",
    "RetryLoop",
    "HorizonFramesClient",
    "HorizonFramesProof",
    "ClaimFramesClient",
    "ClaimFramesProof",
    "ProcessLinesClient",
    "ProcessLinesProof",
    "ProcessFramesClient",
    "ProcessFramesProof",
    "SweepRecordsClient",
    "SweepRecordsProof",
    "ProcessLoop",
    "CheckedExitClient",
    "CheckedExitProof",
    "FiniteTableClient",
    "FiniteTableProof",
    "TablePaymentClient",
    "TablePaymentProof",
    "WorkerTraceClient",
    "WorkerTraceProof",
    "DeferredTurnsClient",
    "DeferredTurnsProof",
    "WorkerLoop",
    "DeferredExtract",
    "DeferredPin",
    "DurableTurnsClient",
    "DurableTurnsProof",
    "DurableStore",
    "DurablePublish",
    "DurableRowsClient",
    "DurableRowsProof",
    "EarlyTurnsClient",
    "EarlyTurnsProof",
    "EarlyExit",
    "EarlyDurable",
    "EarlyDurableExit",
    "EarlyDurableProof",
    "EarlyDeferred",
    "MaterializeClient",
    "MaterializeProof",
    "MaterializeBatch",
    "BatchHistoryClient",
    "BatchHistoryProof",
    "MaterializeBytes",
    "BatchInventory",
    "BatchDeferred",
    "BatchDurable",
    "SystemSplitClient",
    "SystemSplitProof",
    "TypedBoundsClient",
    "TypedBoundsProof",
    "MergePlanClient",
    "MergePlanProof",
    "MergeFramesClient",
    "MergeFramesProof",
    "MoveRetireClient",
    "MoveRetireProof",
    "MarkFramesClient",
    "MarkFramesProof",
    "MarkLoop",
    "RegionLimitsClient",
    "RegionLimitsProof",
    "FirstWriteClient",
    "FirstWriteProof",
    "BitmapSearchClient",
    "BitmapSearchProof",
    "TakePlanClient",
    "TakePlanProof",
    "TakeFramesClient",
    "TakeFramesProof",
    "LowestPlanClient",
    "LowestPlanProof",
    "LowestExtentClient",
    "LowestExtentProof",
    "LowestSources",
    "LowestSurvivors",
    "LowestLoopClient",
    "LowestLoopProof",
    "LowestLoopSteps",
    "LowestFramesClient",
    "LowestFramesProof",
    "LowestTrials",
    "CandidateClient",
    "CandidateProof",
    "RegionScanClient",
    "RegionScanProof",
    "RegionCallsClient",
    "RegionCallsProof",
    "RegionBits",
    "TypedPathClient",
    "TypedPathProof",
    "SlotChoiceClient",
    "SlotChoiceProof",
    "UniquePath",
    "SlotModel",
    "SlotExecution",
    "MirEvalClient",
    "MirEvalProof",
    "ReplayDeviceClient",
    "ReplayDeviceProof",
    "BarrierRunClient",
    "BarrierRunProof",
    "BitRunClient",
    "BitRunProof",
    "DecrementRunClient",
    "DecrementRunProof",
    "LockRunClient",
    "LockRunProof",
    "TagRunClient",
    "TagRunProof",
    "ReaderRunClient",
    "ReaderRunProof",
    "ReadServiceClient",
    "ReadServiceProof",
    "SubmitRunClient",
    "SubmitRunProof",
    "PinRunClient",
    "PinRunProof",
    "PinLiveClient",
    "PinLiveProof",
    "UndoRunClient",
    "UndoRunProof",
    "CancelRunClient",
    "CancelRunProof",
    "PublishRunClient",
    "PublishRunProof",
    "PageRequestsClient",
    "PageRequestsProof",
    "PageRoutesClient",
    "PageRoutesProof",
    "RequestDirectory",
    "RequestAction",
    "RequestTrace",
    "PublishSiteClient",
    "PublishSiteProof",
    "FreeOrderClient",
    "FreeOrderProof",
    "FreeTailClient",
    "FreeTailProof",
    "TrimPolicyClient",
    "TrimPolicyProof",
    "TrimTurnsClient",
    "TrimCalculate",
    "TrimTurnsProof",
    "TrimWithdrawClient",
    "TrimWithdrawProof",
    "TrimCutClient",
    "TrimExtent",
    "TrimCutProof",
    "TrimRunClient",
    "TrimSettled",
    "TrimRunProof",
    "TrimLiveClient",
    "TrimLiveProof",
    "TrimExampleClient",
    "TrimPair",
    "TrimExampleProof",
    "TrimRecordClient",
    "TrimRecordProof",
    "TrimBatchClient",
    "TrimBatchProof",
    "DeviceImageClient",
    "DeviceImageProof",
    "TagImageClient",
    "TagImageProof",
    "ReaderImageClient",
    "ReaderImageProof",
    "SubmitImageClient",
    "SubmitImageProof",
    "CommitImageClient",
    "CommitImageProof",
    "LockImageClient",
    "LockImageProof",
    "EntryImageClient",
    "EntryImageProof",
    "ReleaseImageClient",
    "ReleaseImageProof",
    "BuildImageClient",
    "BuildImageProof",
    "OpenImageClient",
    "OpenImageProof",
    "ImageExampleClient",
    "ImageExampleProof",
    "ReaderExampleClient",
    "ReaderExampleProof",
    "GrantSizeClient",
    "GrantSizeProof",
    "DeviceCallClient",
    "DeviceCallProof",
    "CeilRunClient",
    "CeilRunProof",
    "SpanRunClient",
    "SpanRunProof",
    "AllocRunClient",
    "AllocRunProof",
    "AllocEntryClient",
    "AllocEntryProof",
    "PageWordClient",
    "PageWordProof",
    "GrantImageClient",
    "GrantImageProof",
    "FirstGrantClient",
    "FirstGrantProof",
    "FileGrowthClient",
    "FileGrowthProof",
    "ExtendGridClient",
    "ExtendGridProof",
    "GrowMathClient",
    "GrowMathProof",
    "GrowRunClient",
    "GrowRunProof",
    "ClaimGridClient",
    "ClaimGridProof",
    "LayoutMathClient",
    "LayoutMathProof",
    "RegionBuildClient",
    "RegionBuildProof",
    "LayoutBuildClient",
    "LayoutBuildProof",
    "LayoutReadClient",
    "LayoutReadProof",
    "LayoutStackClient",
    "LayoutStackProof",
    "GrowDispatchClient",
    "GrowDispatchProof",
    "AllocFailureClient",
    "AllocFailureProof",
    "AllocStopClient",
    "AllocStopProof",
    "UndoImageClient",
    "UndoImageProof",
    "CancelImageClient",
    "CancelImageProof",
    "SavedSpaceClient",
    "SavedSpaceProof",
    "UndoLayoutClient",
    "UndoLayoutProof",
    "SavedAbortClient",
    "SavedAbortProof",
    "AbortExampleClient",
    "AbortExampleProof",
    "BarrierImageClient",
    "BarrierImageProof",
    "PublishImageClient",
    "PublishImageProof",
    "Segments",
    "DeferredDeviceClient",
    "DeferredDeviceProof",
    "DurableDeviceClient",
    "DurableDisk",
    "DurableDeviceProof",
    "DeferredImageClient",
    "DeferredImageProof",
    "DurableImageClient",
    "DurableImageProof",
    "ClaimDeviceClient",
    "ClaimDeviceProof",
    "RecycleRunClient",
    "RecycleRunProof",
    "ClaimImageClient",
    "ClaimImageProof",
    "QueueDeviceClient",
    "QueueDeviceProof",
    "ProcessDeviceClient",
    "ProcessDeviceProof",
    "ProcessImageClient",
    "ProcessImageProof",
    "HorizonDeviceClient",
    "HorizonDeviceProof",
    "HorizonImageClient",
    "HorizonImageProof",
    "WorkImageClient",
    "WorkImageProof",
    "SweepImageClient",
    "SweepImageProof",
    "SweepExample",
    "SweepDeviceClient",
    "SweepDeviceProof",
    "SweepLinkClient",
    "SweepLinkProof",
    "EarlyDeviceClient",
    "EarlyLater",
    "EarlySaving",
    "EarlyVolatile",
    "EarlyDeviceProof",
    "EarlyImageClient",
    "EarlyImageProof",
    "AfterReleaseClient",
    "AfterReleaseProof",
    "PostDeviceClient",
    "PostDeviceProof",
    "PostImageClient",
    "PostSecond",
    "PostImageProof",
    "SweepHandoffClient",
    "SweepHandoffProof",
    "SweepStopClient",
    "SweepStopProof",
    "ReturningCallClient",
    "ReturningCallProof",
    "MachineHistoryClient",
    "MachineHistoryProof",
    "MachineSnapshotClient",
    "MachineSnapshotProof",
    "MachineSupplyClient",
    "MachineSupplyProof",
    "ShardIndexClient",
    "ShardIndexProof",
    "ShardDeviceClient",
    "ShardDeviceProof",
    "PageDeviceClient",
    "PageDeviceProof",
    "WriteGateClient",
    "WriteGateProof",
    "OwnershipImageClient",
    "OwnershipImageProof",
    "SaveCounterClient",
    "SaveCounterProof",
    "SaveBatchClient",
    "SaveBatchProof",
    "SaveGuardClient",
    "SaveGuardProof",
    "SaveNameClient",
    "SaveNameProof",
    "SaveOwnerClient",
    "SaveOwnerProof",
    "JointVerify",
];

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn load(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}

fn check(receipt: &Value, theorem: &str, spec: &str) -> Result<()> {
    let audit = &receipt["audit"];
    let axioms = &audit["axioms"];
    let ordered = matches!(theorem, "Ordered.verify" | "Direct.verify");
    if axioms != &json!(["propext"]) && (ordered || axioms != &json!(["Quot.sound", "propext"])) {
        return Err(format!("unexpected axioms for {theorem}").into());
    }
    if receipt["status"] != "selected_unit_verified"
        || receipt["taint_reasons"] != json!([])
        || audit["canonicalRoot"] != "Trusted.MirSemantics.UnitTheoremV2"
        || audit["auditMode"] != "ndjson_comparator"
        || !audit["kernelsPassed"]
            .as_array()
            .is_some_and(|kernels| kernels.iter().any(|k| k == "con-ron"))
        || audit["replay"] != true
        || audit["exactType"] != true
        || audit["sorryDeclarations"] != json!([])
        || audit["theorem"] != theorem
        || audit["specification"] != spec
    {
        return Err(format!("expected a successful replay of {theorem} against {spec}").into());
    }
    Ok(())
}

// The two claims are now conjuncts. Neither the M3 specification
// nor any declaration underlying the transaction laws can disappear
// from the checked statement. Only the standalone Spec.specs wrapper
// is replaced by its TxSpec.specs body.
fn closure(receipt: &Value) -> Result<BTreeSet<(&str, &str)>> {
    let claims = receipt["audit"]["specificationClosure"]
        .as_array()
        .filter(|claims| !claims.is_empty())
        .ok_or("missing specification closure")?;
    claims
        .iter()
        .map(|claim| {
            Ok((
                claim["module"].as_str().ok_or("missing specification module")?,
                claim["name"].as_str().ok_or("missing specification declaration")?,
            ))
        })
        .collect()
}

// The typed devices are shared by multiple laws. Their roots are
// executable definitions. Count the fields of Joint.Results separately.
fn device_root(module: &str) -> Option<&'static str> {
    match module {
        "AllocCells" => Some("MVCC.AllocCells.device"),
        "GrowOps" => Some("MVCC.GrowOps.device"),
        "LayoutOps" => Some("MVCC.LayoutOps.evaluate"),
        "LayoutDevice" => Some("MVCC.LayoutOps.request"),
        _ => None,
    }
}

fn integration_laws() -> impl Iterator<Item = &'static str> {
    SPEC.iter().copied().filter(|&m| m != "JointSpec" && device_root(m).is_none())
}

fn composition(ordered: &Value, tx: &Value, joint: &Value) -> Result<()> {
    let final_claim = closure(joint)?;
    let require = |module: &str, name: &str| -> Result<()> {
        if final_claim.contains(&(module, name)) {
            Ok(())
        } else {
            Err(format!("joint specification omitted {module} declaration {name}").into())
        }
    };
    for (module, name) in closure(ordered)? {
        require(module, name)?;
    }
    for (module, name) in closure(tx)? {
        if (module, name) != ("Spec", "Spec.specs") {
            require(module, name)?;
        }
    }
    require("OrderedSpec", "Ordered.specs")?;
    require("TxSpec", "TxSpec.specs")?;
    require("JointSpec", "MVCC.Joint.specs")?;
    for &module in SPEC {
        if let Some(root) = device_root(module) {
            require(module, root)?;
        }
    }
    for module in integration_laws() {
        require(module, &format!("MVCC.{module}.Law"))?;
    }
    Ok(())
}

fn same(left: &Value, right: &Value, fields: &[&str]) -> Result<()> {
    for &key in fields {
        if left[key].is_null() || left[key] != right[key] {
            return Err(format!("different or missing {key} across redb receipts").into());
        }
    }
    Ok(())
}

fn pair(dir: &Path) -> Result<Value> {
    let read = |unit: &str, theorem: &str, spec: &str| -> Result<(Value, Value)> {
        let bytes = fs::read(dir.join(format!("{unit}.receipt.json")))?;
        let report = load(&dir.join(format!("{unit}.contracts.json")))?;
        let receipt = serde_json::from_slice(&bytes)?;
        check(&receipt, theorem, spec)?;
        let controller = &report["controller"];
        if report["redb_revision"] != REVISION
            || report["theorem"] != theorem
            || report["receipt_sha256"] != hash(&bytes)
            || controller["theorem"] != "Direct.verify"
            || controller["composition"] != "Ordered.verify"
            || !controller["common_sources_sha256"].is_string()
        {
            return Err(format!("mismatched {unit} contract summary").into());
        }
        same(&receipt, controller, &["capture_sha256", "model_manifest_sha256"])?;
        Ok((receipt, report))
    };
    let (direct, mutator) = read("mutator", "Direct.verify", "Direct.specs")?;
    let (ordered, map) = read("ordered", "Ordered.verify", "Ordered.specs")?;
    same(&mutator, &map, &["controller"])?;
    same(
        &direct,
        &ordered,
        &["sources", "configuration", "scope", "selected", "capture_binary_sha256"],
    )?;
    shared_inputs(&direct, &ordered, &map["controller"])?;
    Ok(ordered)
}

// Direct is the common prefix of the two authored module sets.
// Recompute the same role and source inventory as the M3 harness.
fn shared_inputs(direct: &Value, ordered: &Value, controller: &Value) -> Result<()> {
    let other = checked(ordered)?;
    let mut common = BTreeMap::new();
    for (module, input) in checked(direct)? {
        let role = &input["role"];
        if (role == "proof" || role == "specification") && !module.starts_with("Anneal.") {
            let entry =
                other.get(module).ok_or_else(|| format!("missing ordered input {module}"))?;
            same(input, entry, &["role", "sourceSha256"])?;
            common.insert(module, (role, &input["sourceSha256"]));
        }
    }
    if common.is_empty()
        || controller["common_modules"] != common.len()
        || controller["common_sources_sha256"] != hash(&serde_json::to_vec(&common)?)
    {
        return Err("shared ordered inputs differ from the mutator receipt".into());
    }
    Ok(())
}

fn checked(receipt: &Value) -> Result<BTreeMap<&str, &Value>> {
    let mut modules = BTreeMap::new();
    for source in receipt["audit"]["sources"].as_array().ok_or("missing replay sources")? {
        let name = source["module"].as_str().ok_or("missing replay module")?;
        if modules.insert(name, source).is_some() {
            return Err(format!("duplicate replay module {name}").into());
        }
    }
    Ok(modules)
}

fn bind(source: &Value, module: &str, role: &str, bytes: &[u8]) -> Result<()> {
    if source["module"] != module || source["role"] != role || source["sourceSha256"] != hash(bytes)
    {
        return Err(format!("replay input changed for {module}").into());
    }
    Ok(())
}

// Keep the generated MIR and every encoded Rust string intact.
// Rename the namespace and spell the two string constructors without
// the root escape, as required for authored specification modules.
fn id_program(path: &Path, receipt: &Value) -> Result<String> {
    let raw = fs::read_to_string(path.join("capture/Captured.lean"))?;
    let modules = checked(receipt)?;
    bind(
        modules.get("Captured").ok_or("missing ID capture")?,
        "Captured",
        "capture",
        raw.as_bytes(),
    )?;
    if ["namespace Captured", "end Captured"]
        .iter()
        .any(|marker| raw.lines().filter(|line| line == marker).count() != 1)
    {
        return Err("ambiguous ID program namespace".into());
    }
    Ok(raw
        .replace("\nnamespace Captured\n", "\nnamespace TxProgram\n")
        .replace("\nend Captured\n", "\nend TxProgram\n")
        .replace("_root_.Char.ofNat", "Char.ofNat")
        .replace("_root_.String.ofList", "String.ofList"))
}

#[derive(Default)]
struct Bundle {
    inputs: BTreeMap<String, (String, String)>,
    notes: BTreeSet<String>,
}

impl Bundle {
    fn insert(&mut self, name: &str, role: &str, body: String) -> Result<()> {
        if self.inputs.insert(name.to_owned(), (role.to_owned(), body)).is_some() {
            return Err(format!("overlapping Lean input {name}").into());
        }
        Ok(())
    }

    fn include(&mut self, root: &Path, proof: &Value, receipt: &Value, spec: &str) -> Result<()> {
        same(proof, &receipt["audit"], &["specification", "theorem"])?;
        let mut modules = checked(receipt)?;
        let mut headers = BTreeSet::new();
        for item in proof["sources"].as_array().ok_or("missing proof sources")? {
            let name = item["module"].as_str().ok_or("missing module name")?;
            let role = item["role"].as_str().ok_or("missing module role")?;
            let file = format!("{name}.lean");
            if name.is_empty()
                || !name.bytes().all(|b| b.is_ascii_alphanumeric())
                || !matches!(role, "proof" | "specification")
                || item["path"] != file
            {
                return Err(format!("invalid module description for {name}").into());
            }
            let body = fs::read_to_string(root.join(file))?;
            let source = modules.remove(name).ok_or_else(|| format!("missing input {name}"))?;
            bind(source, name, role, body.as_bytes())?;
            if name == spec {
                headers.extend(assumptions(&body));
            }
            // These three wrappers refer to the standalone selected
            // program. The joint claim uses TxSpec and TxVerify directly.
            if spec != "Spec" || !matches!(name, "Spec" | "Proof" | "TxProgram") {
                self.insert(name, role, body)?;
            }
        }
        for (name, source) in modules {
            if matches!(source["role"].as_str(), Some("proof" | "specification"))
                && !name.starts_with("Anneal.")
            {
                return Err(format!("missing authored module {name}").into());
            }
        }
        let disclosed = receipt["assumptions"]
            .as_array()
            .ok_or("missing assumptions")?
            .iter()
            .filter_map(|a| a.as_str()?.strip_prefix("Specification author assumes "))
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        if headers.is_empty() || headers != disclosed {
            return Err("specification disclosures changed".into());
        }
        self.notes.extend(headers);
        Ok(())
    }

    fn stage(mut self, dest: &Path) -> Result<Value> {
        let root = Path::new(LEAN).join("ordered");
        for (role, modules) in [("specification", SPEC), ("proof", PROOF)] {
            for &module in modules {
                let mut body = fs::read_to_string(root.join(format!("{module}.lean")))?;
                if module == "JointSpec" {
                    let mut head = String::new();
                    for note in &self.notes {
                        head.push_str(&format!("-- anneal-assumes {note}\n"));
                    }
                    body = body.replacen("\nprelude\n", &format!("\n{head}\nprelude\n"), 1);
                }
                self.insert(module, role, body)?;
            }
        }

        let mut files = Vec::new();
        for (module, (role, body)) in self.inputs {
            let path = format!("{module}.lean");
            fs::write(dest.join(&path), body)?;
            files.push(json!({"module": module, "role": role, "path": path}));
        }
        Ok(Value::Array(files))
    }
}

fn assumptions(body: &str) -> impl Iterator<Item = String> + '_ {
    body.lines()
        .take_while(|s| s.is_empty() || s.starts_with("--"))
        .filter_map(|s| s.strip_prefix("-- anneal-assumes "))
        .map(str::to_owned)
}

fn controllers(proof: &Value, tx: &Value) -> Result<()> {
    let inputs = checked(tx)?;
    let calls = proof["mir_observations"].as_array().ok_or("missing controller observations")?;
    if calls.len() != CONTROLLERS.len() {
        return Err("controller observation count changed".into());
    }
    for (call, &(name, methods)) in calls.iter().zip(CONTROLLERS) {
        let module = format!("MirEvidence{name}");
        let input = inputs.get(module.as_str()).ok_or("missing controller evidence")?;
        if call["module"] != module
            || call["items"] != json!(bridge::items(methods))
            || call["sources"] != PIN
            || call["sha256"] != input["sourceSha256"]
        {
            return Err(format!("controller observations changed for {name}").into());
        }
    }
    Ok(())
}

fn assemble(art: &Path, receipts: &Path, inputs: &Path, dest: &Path) -> Result<(Value, Value)> {
    let tx = load(&art.join("result.json"))?;
    check(&tx, "Proof.verify", "Spec.specs")?;
    let ordered = pair(receipts)?;
    same(
        &tx,
        &ordered,
        &["sources", "configuration", "capture_binary_sha256", "model_manifest_sha256"],
    )?;

    let request = fs::read(art.join("request.json"))?;
    if tx["request_sha256"] != hash(&request) {
        return Err("transaction request changed".into());
    }
    let mut request: Value = serde_json::from_slice(&request)?;
    if tx["scope"] != super::id_scope() || request["scope"] != tx["scope"] {
        return Err("transaction ID selection changed".into());
    }
    controllers(&request["proof"], &tx)?;
    let scope = load(&inputs.join("scope.json"))?;
    if scope != ordered["scope"]
        || scope
            != json!({
                "kind": "selected_unit", "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"]
            })
    {
        return Err("ordered selection changed".into());
    }
    let mut bundle = Bundle::default();
    bundle.include(inputs, &load(&inputs.join("proof.json"))?, &ordered, "OrderedSpec")?;
    bundle.include(&art.join("authored"), &request["proof"], &tx, "Spec")?;
    bundle.insert("TxProgram", "specification", id_program(art, &tx)?)?;

    let files = sources(&art.join("rust"), dest)?;
    if bridge::Inputs::inventory(dest, &files)? != PIN {
        return Err("joint replay requires the ordered source revision".into());
    }
    request["scope"] = scope;
    let checks = request["proof"]["mir_observations"].take();
    request["proof"] = json!({
        "source_root": ".", "specification_module": "JointSpec",
        "specification": "MVCC.Joint.specs", "theorem_module": "JointVerify",
        "theorem": "MVCC.Joint.verify", "sources": bundle.stage(dest)?,
        "mir_observations": checks
    });
    fs::write(dest.join("request.json"), serde_json::to_vec_pretty(&request)?)?;
    Ok((ordered, tx))
}

pub fn compose(art: &Path, receipts: &Path, inputs: &Path, dest: &Path) -> Result<()> {
    assemble(art, receipts, inputs, dest).map(|_| ())
}

// The CLI serializes its typed request in struct field order. Bind those
// exact bytes to the receipt, then compare values with the rebuilt JSON.
// Object key order can differ. The order of every array must still match.
fn checked_request(expected: &Value, bytes: &[u8], receipt: &Value) -> Result<()> {
    if hash(bytes) != receipt["request_sha256"] {
        return Err("joint request changed after replay".into());
    }
    if serde_json::from_slice::<Value>(bytes)? != *expected {
        return Err("joint replay request differs from the supplied inputs".into());
    }
    Ok(())
}

// Run after exact artifact inspection. Rebuild the expected request
// from the three input receipts and this checkout. Compare the actual
// recapture, every authored module and every author disclosure.
pub fn confirm(art: &Path, receipts: &Path, inputs: &Path, joint: &Path) -> Result<()> {
    let receipt = load(&joint.join("result.json"))?;
    check(&receipt, "MVCC.Joint.verify", "MVCC.Joint.specs")?;
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path().join("joint");
    let (ordered, tx) = assemble(art, receipts, inputs, &dir)?;
    composition(&ordered, &tx, &receipt)?;
    same(
        &ordered,
        &receipt,
        &[
            "sources",
            "configuration",
            "capture_binary_sha256",
            "model_manifest_sha256",
            "scope",
            "selected",
            "capture_sha256",
        ],
    )?;
    let request = load(&dir.join("request.json"))?;
    checked_request(&request, &fs::read(joint.join("request.json"))?, &receipt)?;
    let mut checked = Bundle::default();
    checked.include(&dir, &request["proof"], &receipt, "JointSpec")?;
    println!(
        "redb {REVISION}, MVCC.Joint.verify, specification manifest {}",
        receipt["specification_manifest_sha256"].as_str().ok_or("missing joint manifest")?
    );
    println!(
        "{} declarations replayed, {} author assumptions in result.json",
        receipt["audit"]["replayedDeclarations"],
        checked.notes.len()
    );
    println!(
        "Checked Ordered.specs, TxSpec.specs and {} integration laws. \
         Conditional on primitive call frames, tree services and the M3 ABI.",
        integration_laws().count()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keep_the_ordered_axiom_check_separate() -> Result<()> {
        let mut report = json!({
            "status": "selected_unit_verified", "taint_reasons": [],
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheoremV2",
                "theorem": "Ordered.verify", "specification": "Ordered.specs",
                "auditMode": "ndjson_comparator", "kernelsPassed": ["con-ron"],
                "replay": true, "exactType": true, "sorryDeclarations": [],
                "axioms": ["propext"]
            }
        });
        check(&report, "Ordered.verify", "Ordered.specs")?;
        report["audit"]["axioms"] = json!(["Quot.sound", "propext"]);
        assert!(check(&report, "Ordered.verify", "Ordered.specs").is_err());
        report["audit"]["theorem"] = json!("MVCC.Joint.verify");
        report["audit"]["specification"] = json!("MVCC.Joint.specs");
        let joined = |r: &Value| check(r, "MVCC.Joint.verify", "MVCC.Joint.specs");
        joined(&report)?;
        for field in ["axioms", "kernelsPassed", "exactType", "replay", "sorryDeclarations"] {
            let mut broken = report.clone();
            broken["audit"][field] = Value::Null;
            assert!(joined(&broken).is_err(), "{field}");
        }
        Ok(())
    }

    #[test]
    fn require_each_input_claim_and_every_integration_law() -> Result<()> {
        let claim = |module: &str, name: &str| json!({"module": module, "name": name});
        let receipt = |claims: &[Value]| json!({"audit": {"specificationClosure": claims}});
        let mut claims = vec![
            claim("OrderedSpec", "Ordered.specs"),
            claim("PointSpec", "Point.Production"),
            claim("TxSpec", "TxSpec.specs"),
            claim("NativeLinks", "Links.Law"),
        ];
        let ordered = receipt(&claims[..2]);
        let mut tx = receipt(&claims[2..]);
        tx["audit"]["specificationClosure"]
            .as_array_mut()
            .unwrap()
            .push(claim("Spec", "Spec.specs"));
        // Build the fixture from the actual result fields. Mirroring
        // SPEC here would silently invent a Law for each helper.
        let dir = Path::new(LEAN).join("ordered");
        let spec = fs::read_to_string(dir.join("JointSpec.lean"))?;
        let fields = spec
            .lines()
            .filter_map(|s| s.strip_suffix(".Law")?.split_once(" : ").map(|(_, m)| m))
            .collect::<BTreeSet<_>>();
        assert_eq!(fields, integration_laws().collect());
        claims.push(claim("JointSpec", "MVCC.Joint.specs"));
        for module in fields {
            claims.push(claim(module, &format!("MVCC.{module}.Law")));
        }
        for &module in SPEC {
            if let Some(root) = device_root(module) {
                let (namespace, name) = root.rsplit_once('.').unwrap();
                let body = fs::read_to_string(dir.join(format!("{module}.lean")))?;
                assert!(body.lines().any(|s| s == format!("namespace {namespace}")));
                assert!(body.lines().any(|s| s.starts_with(&format!("def {name} "))));
                claims.push(claim(module, root));
            }
        }
        composition(&ordered, &tx, &receipt(&claims))?;
        for entry in &claims {
            let mut missing = receipt(&claims);
            missing["audit"]["specificationClosure"].as_array_mut().unwrap().retain(|v| v != entry);
            let err = composition(&ordered, &tx, &missing).unwrap_err().to_string();
            assert!(err.contains(entry["name"].as_str().unwrap()), "{err}");
        }
        Ok(())
    }

    #[test]
    fn joint_proof_reaches_every_added_module() -> Result<()> {
        let dir = Path::new(LEAN).join("ordered");
        let mut modules = BTreeMap::new();
        for (role, names) in [("specification", SPEC), ("proof", PROOF)] {
            for &name in names {
                assert!(modules.insert(name.to_owned(), role).is_none());
            }
        }
        let mut seen = BTreeSet::new();
        let mut todo = vec!["JointVerify".to_owned()];
        while let Some(name) = todo.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let role = modules[&name];
            let src = fs::read_to_string(dir.join(format!("{name}.lean")))?;
            for dep in src.lines().filter_map(|line| line.strip_prefix("import ")) {
                if let Some(&next) = modules.get(dep) {
                    assert!(role == "proof" || next == "specification", "{name} imports {dep}");
                    todo.push(dep.to_owned());
                }
            }
        }
        assert_eq!(seen, modules.into_keys().collect());
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            if path.extension().is_some_and(|ext| ext == "lean") {
                assert!(seen.contains(path.file_stem().unwrap().to_str().unwrap()));
            }
        }
        Ok(())
    }

    #[test]
    fn joint_request_preserves_the_replayed_bytes_and_field_values() -> Result<()> {
        let bytes = br#"{"scope":[1,2],"proof":"Joint"}"#;
        let receipt = json!({"request_sha256": hash(bytes)});
        let expected = json!({"proof":"Joint", "scope":[1, 2]});
        checked_request(&expected, bytes, &receipt)?;
        assert!(
            checked_request(&expected, &serde_json::to_vec_pretty(&expected)?, &receipt).is_err()
        );
        let wrong = json!({"proof":"Joint", "scope":[2, 1]});
        assert!(checked_request(&wrong, bytes, &receipt).is_err());
        Ok(())
    }

    #[test]
    fn joint_input_roles_contents_and_disclosures_are_exact() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let spec = "-- anneal-assumes live.\nprelude\n";
        let proof = "prelude\nimport Root\n";
        fs::write(dir.path().join("Root.lean"), spec)?;
        fs::write(dir.path().join("Done.lean"), proof)?;
        let request = json!({
            "theorem": "done", "specification": "root",
            "sources": [
                {"module": "Root", "role": "specification", "path": "Root.lean"},
                {"module": "Done", "role": "proof", "path": "Done.lean"}
            ],
        });
        let receipt = json!({
            "assumptions": ["Specification author assumes live."],
            "audit": {
                "theorem": "done", "specification": "root",
                "sources": [
                    {"module": "Root", "role": "specification", "sourceSha256": hash(spec.as_bytes())},
                    {"module": "Done", "role": "proof", "sourceSha256": hash(proof.as_bytes())}
                ],
            }
        });
        let include =
            |req: &Value, r: &Value| Bundle::default().include(dir.path(), req, r, "Root");
        include(&request, &receipt)?;
        let mut changed = request.clone();
        changed["sources"][1]["role"] = json!("specification");
        assert!(include(&changed, &receipt).unwrap_err().to_string().contains("changed for Done"));
        changed["sources"].as_array_mut().unwrap().pop();
        assert!(include(&changed, &receipt).unwrap_err().to_string().contains("missing authored"));
        let mut undisclosed = receipt.clone();
        undisclosed["assumptions"] = json!([]);
        assert!(include(&request, &undisclosed).unwrap_err().to_string().contains("disclosures"));
        fs::write(dir.path().join("Done.lean"), "prelude\n")?;
        assert!(include(&request, &receipt).unwrap_err().to_string().contains("changed for Done"));
        Ok(())
    }

    #[test]
    fn joint_pair_recomputes_the_shared_manifest() -> Result<()> {
        let digest = hash(b"prelude\n");
        let report = json!({
            "common_modules": 1,
            "common_sources_sha256": hash(&serde_json::to_vec(&json!({"Entry": ["proof", digest]}))?),
        });
        let unit = json!({"audit": {"sources": [
            {"module": "Entry", "role": "proof", "sourceSha256": digest},
        ]}});
        shared_inputs(&unit, &unit, &report)?;
        let mut stale = unit.clone();
        stale["audit"]["sources"][0]["sourceSha256"] = json!(hash(b"previous"));
        assert!(shared_inputs(&unit, &stale, &report).is_err());
        assert!(shared_inputs(&stale, &stale, &report).is_err());
        Ok(())
    }

    #[test]
    fn joint_requires_the_pinned_controller_set() -> Result<()> {
        let mut evidence = Vec::new();
        let mut modules = Vec::new();
        for &(name, methods) in CONTROLLERS {
            let module = format!("MirEvidence{name}");
            let digest = hash(module.as_bytes());
            evidence.push(json!({
                "module": module, "items": bridge::items(methods), "sources": PIN, "sha256": digest
            }));
            modules.push(json!({
                "module": module, "role": "specification", "sourceSha256": digest
            }));
        }
        let tx = json!({"audit": {"sources": modules}});
        let original = json!({"mir_observations": evidence});
        controllers(&original, &tx)?;
        for field in ["module", "items", "sources", "sha256"] {
            let mut changed = original.clone();
            changed["mir_observations"][0][field] = Value::Null;
            assert!(controllers(&changed, &tx).is_err(), "{field}");
        }
        let mut missing = original;
        missing["mir_observations"].as_array_mut().unwrap().pop();
        assert!(controllers(&missing, &tx).is_err());
        Ok(())
    }

    #[test]
    fn joint_uses_the_captured_transaction_program() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path().join("capture");
        fs::create_dir(&dir)?;
        let path = dir.join("Captured.lean");
        let program = "prelude\nnamespace Captured\ndef x := 3\nend Captured\n";
        let receipt = json!({"audit": {"sources": [
            {"module":"Captured", "role":"capture", "sourceSha256":hash(program.as_bytes())}
        ]}});
        fs::write(&path, program)?;
        assert_eq!(id_program(tmp.path(), &receipt)?, program.replace("Captured", "TxProgram"));
        fs::write(&path, program.replace('3', "2"))?;
        assert!(id_program(tmp.path(), &receipt).is_err());
        Ok(())
    }
}
