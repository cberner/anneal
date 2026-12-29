// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ordered-map receipts on the pinned library. Capture each call graph
//! in full before adding it to a specification. Check every external
//! body by identity and index, including drops and snapshot operations.

use std::{collections::BTreeSet, fs, process::Command};

use serde_json::json;
use sha2::{Digest, Sha256};

use super::{
    byte_separator_mir, check_capture_with_services, page_capture, stage_redb, supplemental_mir,
    verify_layout,
};

const TREE: &str = "tree_store::btree::Btree::<K, V>";
const GUARD: &str = "tree_store::btree_base::AccessGuard::<'a, V>";

const CLONE_PAGE: &str = "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone";
const READ_PAGE: &str =
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory";
const READ_MUT: &str =
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory";
const DROP_PAGE: &str = "drop-glue::<tree_store::page_store::base::PageImpl>";
const DROP_RESOLVER: &str = "drop-glue::<tree_store::page_store::page_manager::PageResolver>";
const DROP_TX: &str = "shared::<db::TransactionGuard>::drop";
const READ_SNAPSHOT: &str = "snapshot::<alloc::sync::Arc<[u8]>>::bytes";
const TO_ARC: &str = "tree_store::page_store::base::PageImpl::to_arc";
const WRITE_MUT: &str = "tree_store::page_store::base::PageMut::<'_>::memory_mut";
const RESOLVE: &str = "tree_store::page_store::page_manager::PageResolver::get_page";

fn select(cmd: &mut Command, owner: &str, methods: &[&str], args: &[&str]) {
    for method in methods {
        let path = format!("{owner}::{method}");
        if args.is_empty() {
            cmd.args(["--select", &path]);
        } else {
            let item = json!({ "path": path, "args": args });
            cmd.arg("--instantiate").arg(item.to_string());
        }
    }
}

struct Capture {
    roots: usize,
    bodies: usize,
    select: fn(&mut Command, &str),
    calls: &'static [(usize, &'static str)],
    // Some service types require a declaration even when unreachable
    // in the selected graph. Such methods cannot appear as bodies.
    types: &'static [&'static str],
}

impl Capture {
    fn command(&self, dir: &tempfile::TempDir, request: &serde_json::Value, tb: bool) -> Command {
        let mut cmd = page_capture(dir, request);
        // A single module keeps body numbers stable in the call traces.
        cmd.args(["--shard-min-bodies", "512"]);
        if tb {
            cmd.arg("--experimental-tree-borrows");
        }
        for name in self.calls.iter().map(|&(_, name)| name).chain(self.types.iter().copied()) {
            cmd.args(["--assume-stub", name]);
        }
        for key in ["u64", "&[u8]"] {
            (self.select)(&mut cmd, key);
        }
        cmd
    }

    fn program(&self, module: &str, tb: bool) -> String {
        let (dir, request) = stage_redb();
        let cmd = self.command(&dir, &request, tb);
        check_capture_with_services(&dir, cmd, self.roots, self.bodies, self.calls, self.types);
        supplemental_mir(&dir.path().join("capture"), module)
    }
}

// The byte snapshot must refer to the same lease as the byte reader.
// The projected guard can contain either a shared or an exclusive page.
const LOOKUP: Capture = Capture {
    roots: 10,
    bodies: 54,
    select: |cmd, key| {
        select(cmd, TREE, &["new", "get", "get_helper"], &[key, key]);
        select(cmd, GUARD, &["with_page", "value"], &[key]);
    },
    calls: &[
        (12, READ_PAGE),
        (15, RESOLVE),
        (16, DROP_PAGE),
        (18, DROP_RESOLVER),
        (22, READ_MUT),
        (26, CLONE_PAGE),
        (52, READ_SNAPSHOT),
        (53, DROP_TX),
    ],
    types: &[TO_ARC, WRITE_MUT],
};

macro_rules! modules {
    ($add:ident, $role:literal, $dir:literal, $($module:ident),+ $(,)?) => {
        $($add($role, stringify!($module),
            include_str!(concat!($dir, "/", stringify!($module), ".lean"))));+
    };
}

// Only leading comments of the selected specification enter the CLI
// receipt. Collect every component it uses and the exact service names
// checked at capture. A controller extension inherits the M2 assumptions.
pub(crate) fn disclose(root: &str, source: &str, notes: &mut BTreeSet<String>) -> String {
    let mut include = |text: &str, count: usize, capture: Option<&Capture>| {
        let (head, _) = text.split_once("\nprelude\n").unwrap();
        let lines: Vec<_> =
            head.lines().filter_map(|s| s.strip_prefix("-- anneal-assumes ")).collect();
        assert_eq!(lines.len(), count);
        for line in lines {
            assert!(notes.insert(line.to_owned()), "duplicate {line}");
        }
        if let Some(capture) = capture {
            for &(_, path) in capture.calls {
                notes.insert(format!("the page-store contract for {path}"));
            }
            for path in capture.types {
                notes.insert(format!("the type declaration for {path}"));
            }
        }
    };
    match root {
        "PointSpec" => {
            include(source, 12, Some(&LOOKUP));
        }
        "UpdateCheckSpec" => {
            include(include_str!("point/PointSpec.lean"), 12, Some(&LOOKUP));
            include(source, 58, Some(&EDITS));
        }
        "ScanSpec" => {
            include(include_str!("point/PointSpec.lean"), 12, Some(&LOOKUP));
            include(source, 13, Some(&RANGE));
        }
        "RelocSpec" => {
            include(source, 22, Some(&RELOCATE));
        }
        _ => panic!("unexpected ordered specification {root}"),
    }
    let (head, rest) = source.split_once("\nprelude\n").unwrap();
    let (license, _) = head.split_once("-- anneal-assumes ").unwrap();
    let mut text = license.to_owned();
    for line in &*notes {
        text.push_str("-- anneal-assumes ");
        text.push_str(line);
        text.push('\n');
    }
    format!("{text}\nprelude\n{rest}")
}

fn point_inputs(add: &mut dyn FnMut(&str, &str, &str)) {
    point_laws(add);
    modules!(add, "proof", "point", PointExamples, PointVerify);
}

fn point_laws(add: &mut dyn FnMut(&str, &str, &str)) {
    add("specification", "GetMir", &LOOKUP.program("GetMir", true));
    add("specification", "GetSeq", &LOOKUP.program("GetSeq", false));
    for &(name, body) in crate::core_contracts::layout_modules!(
        FieldsSpec,
        DispatchDataSpec,
        DispatchBlockSpec,
        DispatchSpec
    ) {
        add("specification", name, body);
    }
    for &(name, body) in crate::core_contracts::layout_modules!(FieldBounds) {
        add("proof", name, body);
    }
    modules!(
        add,
        "specification",
        "point",
        CallSpec,
        FlowSpec,
        GuardSpec,
        LookupFieldsSpec,
        LookupSpec,
        OffsetSpec,
        PointSpec,
        ProbeSpec,
        ProfileSpec,
    );
    modules!(
        add,
        "proof",
        "point",
        CallDescent,
        CallVerify,
        FlowVerify,
        GuardRead,
        LookupCases,
        LookupClient,
        LookupEntry,
        LookupFields,
        LookupHeight,
        LookupLoop,
        LookupObserve,
        LookupVerify,
        OffsetBounds,
        OffsetBranch,
        OffsetLeaf,
        OffsetValue,
        PointLaws,
        ProbeBounds,
        ProbeBranch,
        ProbeLeaf,
        ProfileTransfer,
    );
}

pub(crate) fn point() {
    let (dir, request, bytes) = byte_separator_mir();
    verify_layout(
        &dir,
        request,
        "Point",
        ("Point.specs", "Point.verify"),
        &[
            ("GetMir", "GetMir.program"),
            ("GetSeq", "GetSeq.program"),
            ("ProbeSpec", "Point.Code"),
            ("ProbeSpec", "Point.KeyCalls"),
            ("ProbeSpec", "Point.Comparators"),
            ("GuardSpec", "Point.Backing"),
            ("LookupSpec", "Point.Lookup"),
            ("FlowSpec", "Point.Flow"),
            ("FlowSpec", "Point.Turn"),
            ("FlowSpec", "Point.Full"),
            ("CallSpec", "Point.primitive"),
            ("CallSpec", "Point.Execution"),
            ("LookupSpec", "Point.UniqueReply"),
            ("LookupSpec", "Point.inspect"),
            ("PointSpec", "Point.Production"),
            ("PointSpec", "Point.SharedBodies"),
            ("OffsetSpec", "Point.Offsets"),
            ("LookupFieldsSpec", "Point.ChildDecoder"),
            ("GuardSpec", "Point.PinStep"),
            ("LookupSpec", "Point.PinHistory"),
            ("LookupSpec", "Point.Survives"),
            ("LookupSpec", "Point.Outcome"),
            ("OffsetSpec", "Point.LeafOffsets"),
            ("OffsetSpec", "Point.BranchOffsets"),
            ("ByteMir", "ByteMir.program"),
            ("ByteMir", "ByteMir.tbProgramMeta"),
        ],
        |add| {
            super::add_separator(&bytes, add);
            point_inputs(add);
        },
    );
}

const MUT: &str = "tree_store::btree::BtreeMut::<K, V>";
const PAGE_NUMBER: &str = "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number";
const MUT_NUMBER: &str = "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number";
const DROP_MUT: &str = "drop-glue::<tree_store::page_store::base::PageMut>";
const CLONE_SNAPSHOT: &str = "snapshot::<alloc::sync::Arc<[u8]>>::clone";
const DROP_SNAPSHOT: &str = "snapshot::<alloc::sync::Arc<[u8]>>::drop";
const MERGE: &str = "tree_store::btree::merge_freed_pages";
const ALLOCATE: &str = "tree_store::page_store::page_manager::PageAllocator::allocate";
const FREE: &str = "tree_store::page_store::page_manager::PageAllocator::free";
const FREE_IF_UNCOMMITTED: &str =
    "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted";
const GET_PAGE: &str = "tree_store::page_store::page_manager::PageAllocator::get_page";
const GET_MUT: &str = "tree_store::page_store::page_manager::PageAllocator::get_page_mut";
const SIZE: &str = "tree_store::page_store::page_manager::PageAllocator::get_page_size";
const UNCOMMITTED: &str = "tree_store::page_store::page_manager::PageAllocator::uncommitted";

const CLONE_TX: &str = "shared::<db::TransactionGuard>::clone";
const RESOLVER: &str = "tree_store::page_store::page_manager::PageAllocator::resolver";

const EDITS: Capture = Capture {
    roots: 12,
    bodies: 227,
    select: |cmd, key| {
        select(cmd, TREE, &["new", "len"], &[key, key]);
        select(cmd, MUT, &["insert", "remove", "get", "len"], &[key, key]);
    },
    calls: &[
        (12, RESOLVE),
        (13, DROP_RESOLVER),
        (14, DROP_PAGE),
        (15, MERGE),
        (17, DROP_MUT),
        (21, RESOLVER),
        (40, READ_PAGE),
        (47, GET_PAGE),
        (56, MUT_NUMBER),
        (57, READ_MUT),
        (59, ALLOCATE),
        (64, WRITE_MUT),
        (90, CLONE_PAGE),
        (100, SIZE),
        (104, PAGE_NUMBER),
        (106, UNCOMMITTED),
        (108, GET_MUT),
        (115, TO_ARC),
        (116, FREE),
        (163, FREE_IF_UNCOMMITTED),
        (222, CLONE_SNAPSHOT),
        (223, READ_SNAPSHOT),
        (224, DROP_SNAPSHOT),
        (225, CLONE_TX),
        (226, DROP_TX),
    ],
    types: &[],
};

#[path = "ordered/checkpoints.rs"]
mod checkpoints;

// Exercise empty removal for both key types on both machines. Run
// first insertion for both layouts on both machines and compare
// the complete caller memories. From a three-row u64 leaf,
// check in-place replacement, a removal miss, and removal of a key
// with a duplicate value on V2. Check the deferred erase at guard
// drop. For a final removal, check the exact job, the caller slot and
// the version at which the leaf is retired. For both removals, check
// the finisher's blocks and the header on both sides of the pop.
// Insert into a full leaf, then reopen the resulting branch to test
// a merge and promotion. Compare the final map with the initial one.
// Invoke get and len on returned caller memory, including the
// result of the deferred erase. Check the surviving clone and the
// resolver error path. Run these tests on the exported library.
pub(crate) fn check_public_edits(lib: &std::path::Path) {
    let dir = tempfile::tempdir().unwrap();
    let compile = |kind: &str, module: &str, source: &str| {
        // The exported library precedes the fixture on LEAN_PATH.
        // A duplicate name would silently import a different proof.
        assert!(
            !lib.join(format!("{module}.olean")).try_exists().unwrap(),
            "exported module shadows public edit fixture: {module}"
        );
        std::fs::write(dir.path().join(format!("{module}.lean")), source).unwrap();
        // Checking the complete call, including nested frames, in the
        // pinned kernel uses 5 to 7 GiB for these comparisons.
        let limit = match module {
            _ if kind == "checkpoint" => super::EDIT_RUN_LIMIT,
            "HitCheck" | "TraceHit" | "HitDropCheck" | "FirstInsertCheck" | "SliceInsertCheck"
            | "ReplaceEntry" | "ReplaceEnd" | "ReplaceCut" | "ReplaceSuffix" | "LastCheck"
            | "HitClock" | "HitSlot" | "HitMeasure" | "LastClock" | "LastSlot" | "LastMeasure" => {
                super::EDIT_RUN_LIMIT
            }
            _ => "-M4096",
        };
        super::compile_mir(dir.path(), lib, module, limit);
    };
    modules!(
        compile,
        "test",
        "writer",
        RedbKernel,
        PaymentCases,
        EmptyEdit,
        EmptyCase,
        EmptyStart,
        EmptyClient,
        CallerProbe,
        GuardClient,
        WriterPage,
        HitStorage,
        HitLayout,
        FinishReadCases,
        HitTree,
        HitStart,
        MissStart,
        MissCheck,
        MissClient,
        HitRelease,
        WriterCut,
        SlotScan,
        SlotCall,
        SlotStep,
        HitDropEntry,
        HitDropSlots,
        HitDropCheck,
        HitCheck,
        HitClient,
        FirstInsertStorage,
        FirstInsertValues,
        FirstInsertLayout,
        FirstInsertStart,
        FirstInsertCheck,
        SliceInsertCheck,
        FirstInsertClient,
        ReplacePage,
        ReplaceTree,
        ReplaceState,
        ReplaceEntry,
        ReplaceEnd,
        ReplaceClient,
        CallPause,
        CallResume,
        CallLocate,
        CallBoundary,
        ReplaceLayout,
        ReplaceStart,
        ReplaceFeed,
        ReplaceCut,
        ReplaceSuffix,
        ReplaceCheck,
        ReplacePlan,
        LastPage,
        LastTree,
        LastStart,
        LastCheck,
        LastClient,
        ReadAfterEdit,
        PlanSmall,
        PlanMiddle,
        PlanLast,
        PublicationsClient,
        TableInput,
        TraceClient,
        TraceEntry,
        TraceCollect,
        TraceRun,
        VersionedLaunch,
        VersionedCross,
        VersionedSlice,
        VersionedClient,
        VersionedCases,
        ExitClient,
        ExitChanges,
        SlotVisit,
        SlotClient,
        SlotEmpty,
        FinishClient,
        FinishCases,
        TraceMiss,
        TraceLeaf,
        BlocksWalk,
        BlocksRead,
        BlocksApply,
        BlocksPaths,
        PhysicalMiss,
        BlocksRefusals,
        TraceRefusals,
        TraceHit,
        TraceGuard,
        TracePaid,
        TableMiss,
        TableReopen,
        BlocksTaken,
        LeafFrames,
        HitBlocks,
        HitFinish,
        HitClock,
        HitSlot,
        HitMeasure,
        HitResult,
        TableHit,
        TableRefusals,
        TableBytes,
        ServiceBranches,
        ServiceChoices,
        TableBorrow,
        CheckedReturn,
        CheckedCalls,
        LastBlocks,
        LastInput,
        LastVersions,
        LastClock,
        LastSlot,
        LastFinish,
        LastMeasure,
        LastTable,
        CutEncode,
        CutDecode,
        CutPrepare,
        CutPath,
        TraceLedger,
        TraceCuts,
        TraceSites,
        TracePublic,
        TraceEnds,
        SplitEditInput,
        SplitEditTree,
        SplitEditFeed,
        SplitEditPage,
        SplitEditHistory,
        PhysicalCases,
        TraceSplit,
        TracePartition,
        TraceBatches,
        SplitEditValues,
        SplitEditLayout,
        SplitEditClient,
        TraceAdding,
        MergeEditTree,
        MergeEditFeed,
        MergeEditInput,
        MergeEditPage,
        MergeEditLayout,
        MergeEditClient,
        TraceMerge,
        TraceRepaired,
        TraceCutting,
        EditRefusals,
    );
    modules!(compile, "checkpoint", "writer", FinishFeed, FinishPath, FinishLeaf, FinishBranch);
    checkpoints::compile(compile);
    modules!(
        compile,
        "checkpoint",
        "writer",
        SplitEditCheck,
        MergeEditCheck,
        SplitPosts,
        MergePosts,
    );
    modules!(compile, "test", "writer", EditRoundTrip, CheckedChanges);
    modules!(
        compile,
        "test",
        "writer",
        TaggedPage,
        TaggedSteps,
        TaggedBuilder,
        TaggedSegment,
        TaggedBuilding,
    );
    checkpoints::tagged(compile);
    modules!(compile, "test", "writer", TaggedControl, TaggedInsert);
}

// The controller receipt already supplies the separator, physical
// edit proofs and the smaller programs used to check their calls.
pub(crate) fn update_inputs(mut supply: impl FnMut(&str, &str, String)) {
    let mut add = |role: &str, module: &str, source: &str| supply(module, role, source.to_owned());
    point_laws(&mut add);
    let mir = EDITS.program("WriteMir", true);
    let seq = EDITS.program("WriteSeq", false);
    add("specification", "WriteMir", &mir);
    add("specification", "WriteSeq", &seq);
    modules!(
        add,
        "specification",
        "update",
        UpdateCheckSpec,
        GuardExitSpec,
        GuardInsertSpec,
        GuardPublishSpec,
        GuardRemoveSpec,
        FrameRunSpec,
        FrameInsertSpec,
        FrameStackSpec,
        FrameTransferSpec,
        FrameDeleteSpec,
        PublishInsertSpec,
        PublishRepairSpec,
        PublishTrailSpec,
        PublishChargeSpec,
        PublishDeleteSpec,
        PublishRootSpec,
        PublicSpec,
        PublicRunSpec,
        ServiceInsertSpec,
        ServiceDeleteSpec,
        MachineRunSpec,
        MachineStepSpec,
        MachineTraceSpec,
        MachineEntrySpec,
        MachineCallSpec,
        MachineResultSpec,
        MachineMapSpec,
        ForwardSpec,
        ForwardWorkerSpec,
        ForwardFrameSpec,
        PublicMemorySpec,
        PublicLoanSpec,
        PublicGuardSpec,
        EditDataSpec,
        ReturnReadSpec,
        RemovalReadSpec,
        ReceiverSpec,
        InsertionReadSpec,
        InsertionCallSpec,
        LiveReadSpec,
        FinishReadSpec,
        FinishObserveSpec,
        PublicAdapterSpec,
        PublicCallerSpec,
        ReturnShapeSpec,
        ReturnFrameSpec,
        ReturnWorkerSpec,
        PaymentSpec,
        EditStepsSpec,
        EditFrameSpec,
        WrapperStoreSpec,
        WrapperCheckSpec,
        EditLayerSpec,
        EditSegmentSpec,
        EditAdvanceSpec,
        StoreFlowSpec,
        StoreCheckSpec,
        EditCheckSpec,
        PlanSpec,
        PlanRouteSpec,
        PlanClientSpec,
        PlanDeleteSpec,
        TableSpec,
        PublicationsSpec,
        DescentSpec,
        DescentTraceSpec,
        DescentWorkerSpec,
        ChargesSpec,
        BlocksSpec,
        BlocksRuleSpec,
        PhysicalSpec,
        ExitSpec,
        FinisherSpec,
        VersionedSpec,
        TableRunSpec,
        ForwardClientSpec,
        ForwardMapSpec,
        ObservedCallSpec,
        ObservedEditSpec,
        ObservedCoverageSpec,
        UpdateFeedSpec,
        FeedProgressSpec,
        FeedObservedSpec,
        ServiceRunSpec,
        OldGuardSpec,
        ReachSpec,
        ReachNextSpec,
        ReadbackSpec,
        UpdateLawSpec,
        UpdateProbeSpec,
        UpdateRunSpec,
        UpdatePathSpec,
        UpdateSpec,
        WriteCodeSpec,
        WriteSpec,
    );
    modules!(
        add,
        "proof",
        "update",
        UpdateBuild,
        UpdateClient,
        UpdateDelete,
        UpdateDeletePath,
        UpdateExamples,
        UpdateInsert,
        UpdateInsertPath,
        UpdateLaws,
        UpdateOrder,
        GuardCarry,
        GuardDelete,
        GuardExit,
        GuardInsert,
        FrameMemory,
        FrameStore,
        FrameStep,
        FrameExtend,
        FrameUnique,
        FrameRun,
        FrameClient,
        FrameBatch,
        FrameEnter,
        FrameInsert,
        FrameStack,
        FrameTransfer,
        FrameDelete,
        PublishBatch,
        PublishSplice,
        PublishInsert,
        PublishRows,
        PublishTrail,
        PublishCharge,
        PublishPaid,
        PublishRepair,
        PublishDelete,
        PublishRoot,
        GuardReceive,
        GuardRelease,
        UpdateProbe,
        UpdateRun,
        UpdateRunInsert,
        UpdateRunDelete,
        GuardPublish,
        GuardRemove,
        Public,
        PublicRun,
        ServiceInsert,
        ServiceDelete,
        MachineStep,
        MachineTrace,
        MachineEntry,
        MachineCall,
        MachineCode,
        MachineResult,
        MachineEmpty,
        MachineMap,
        ForwardSpan,
        ForwardWorker,
        ForwardFrame,
        PublicGuard,
        PublicAdapter,
        CallerReplay,
        CallerEntry,
        ReturnSteps,
        ReturnFrame,
        ReturnMotion,
        ReturnPosition,
        ReturnSequential,
        ReturnTagged,
        StackFloor,
        StackCall,
        StackMap,
        StackCreate,
        StackSeq,
        StackEnterTb,
        StackEditTb,
        StackMapTb,
        StackCallTb,
        StackTagged,
        ReturnDepth,
        ReturnWorker,
        ServiceFilter,
        ServiceSuffix,
        ServiceEnd,
        PaymentHistory,
        PaymentSegment,
        EditSteps,
        EditFrame,
        WrapperCheck,
        EditLayer,
        EditPrefix,
        EditWitness,
        EditLocal,
        EditSegment,
        StoreValues,
        EditAdvance,
        StoreCheck,
        EditController,
        EditProof,
        PlanRun,
        PlanRead,
        PlanEmpty,
        PlanMiss,
        PlanInsert,
        PlanErase,
        PlanProof,
        ForwardLaunch,
        ObservedCall,
        ObservedInsert,
        ObservedDelete,
        ObservedCoverage,
        ServiceCover,
        UpdateFeed,
        ForwardEmpty,
        ForwardMap,
        FeedPosition,
        FeedStorage,
        FeedGrowth,
        FeedSibling,
        FeedRepair,
        FeedShrink,
        FeedObserved,
        OldGuard,
        Reach,
        ReachDirectory,
        ReachKeys,
        ReachInsert,
        ReachRepair,
        ReachDelete,
        ReachNext,
        PublicationsPlans,
        PublicationsSite,
        PublicationsPrefix,
        DescentEvents,
        DescentWorker,
        DescentReports,
        DescentInsert,
        DescentDelete,
        ChargesOrder,
        ChargesInsert,
        ChargesDelete,
        ChargesUnique,
        ChargesPaid,
        BlocksAdd,
        BlocksCut,
        BlocksFront,
        BlocksObserve,
        BlocksReplay,
        PhysicalBytes,
        PhysicalIntervals,
        PhysicalCollect,
        PhysicalRun,
        PhysicalReplay,
        ExitTerminal,
        ExitTagged,
        ExitSteps,
        ExitRead,
        ExitSeen,
        ExitFrame,
        VersionedReceipt,
        VersionedPrefix,
        VersionedSegment,
        CallPush,
        StackAdvance,
        ReturnTerm,
        ReturnBlocks,
        StoreFlow,
        WrapperStore,
        VersionedWorker,
        VersionedEnd,
        VersionedFilter,
        FinisherStamp,
        Finisher,
        FinisherPlan,
        VersionedFinish,
        VersionedReturn,
        TableLoan,
        TableChecked,
        TableRecursive,
        TableChoice,
        TableContinue,
        TableDischarge,
        TableResult,
        TableEmpty,
        TableAbsent,
        TableAdd,
        TableRemove,
        TableProof,
        Readback,
        UpdateReplace,
        UpdateSplit,
        UpdatePages,
        UpdateMerge,
        UpdateFork,
        UpdateResult,
        UpdateRetain,
        UpdateRouting,
        UpdateSelection,
        UpdateTip,
        UpdateVerify,
        UpdateWalk,
        WriteProfiles,
        WriteCalls,
    );
}

pub(crate) fn update() {
    let (dir, request, bytes) = byte_separator_mir();
    crate::core_contracts::check_pinned_packing(
        &dir,
        request,
        crate::core_contracts::PackingUnit::Update(&bytes),
    );
}

const CLONE_RESOLVER: &str =
    "<tree_store::page_store::page_manager::PageResolver as core::clone::Clone>::clone";
const PATH_CLEAR: &str = "path::<tree_store::btree_cursor::Branch>::clear";
const PATH_DROP: &str = "path::<tree_store::btree_cursor::Branch>::drop";
const PATH_TRUNCATE: &str = "path::<tree_store::btree_cursor::Branch>::truncate";

const RANGE: Capture = Capture {
    roots: 91,
    bodies: 181,
    select: range_roots,
    calls: &[
        (93, READ_PAGE),
        (96, RESOLVE),
        (97, DROP_PAGE),
        (99, DROP_RESOLVER),
        (100, CLONE_RESOLVER),
        (105, PAGE_NUMBER),
        (109, READ_MUT),
        (118, CLONE_PAGE),
        (176, READ_SNAPSHOT),
        (177, DROP_TX),
        (178, PATH_CLEAR),
        (179, PATH_TRUNCATE),
        (180, PATH_DROP),
    ],
    types: &[TO_ARC, WRITE_MUT],
};

fn range_roots(cmd: &mut Command, key: &str) {
    (LOOKUP.select)(cmd, key);
    let kv = [key, key];
    select(cmd, TREE, &["range_bounds"], &kv);
    // Non-generic helpers appear only once in the combined capture.
    if key == "u64" {
        select(
            cmd,
            "tree_store::btree_cursor::Position::<'a>",
            &["from_lower_bound", "from_upper_bound"],
            &[],
        );
        select(
            cmd,
            "tree_store::btree_cursor::Branch",
            &["new", "into_parts", "adjacent_child"],
            &[],
        );
    }
    select(
        cmd,
        "tree_store::btree_cursor::Cursor::<K, V>",
        &[
            "new",
            "check_not_errored",
            "seek_to",
            "ensure_has_entry",
            "normalize_forward_gap",
            "next",
            "prev",
            "peek_next",
            "peek_prev",
            "page_number",
            "position",
            "compare_position",
        ],
        &kv,
    );
    select(cmd, "tree_store::btree_cursor", &["lower_bound_entry", "child_to_visit"], &[key]);
    select(
        cmd,
        "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>",
        &[
            "from_bounds",
            "empty",
            "close",
            "initialize_side",
            "prepare",
            "slot",
            "slot_mut",
            "opposite_slot",
            "active_cursor_mut",
            "cursors_have_remaining",
            "advance_cursor",
            "entry_within_open_bound",
            "next_from",
            "next_from_inner",
        ],
        &kv,
    );
    select(
        cmd,
        "tree_store::btree_iters::EntryGuard::<K, V>",
        &["new", "key_bytes", "key_data", "key", "value", "into_raw"],
        &kv,
    );
    select(cmd, "tree_store::btree_iters", &["bounds_are_empty"], &[key]);
    for (interface, method) in
        [("iterator::Iterator", "next"), ("double_ended::DoubleEndedIterator", "next_back")]
    {
        let owner = format!(
            "<tree_store::btree_cursor_range::BtreeCursorRange<K, V> as core::iter::traits::{interface}>"
        );
        select(cmd, &owner, &[method], &kv);
    }
}

// Stage a second view of the value operations. The driver reads the
// digest-checked crate with the pinned compiler and target settings.
// These projection drivers stop after analysis and only request metadata.
// Compare its output with the reviewed input and check the overlap
// with both native programs inside the receipt.
fn projection(dir: &tempfile::TempDir, driver: &str, digest: &str) -> String {
    let build = tempfile::TempDir::new().unwrap();
    let root = &super::tools().sysroot;
    let lib = root.join("lib");
    let mapper = build.path().join("project");
    fs::write(build.path().join("project.rs"), driver).unwrap();
    let built = Command::new(root.join("bin/rustc"))
        .current_dir(build.path())
        .args(["--edition", "2024", "project.rs", "-L"])
        .arg(format!("native={}", lib.display()))
        .arg("-o")
        .arg(&mapper)
        .env("LD_LIBRARY_PATH", &lib)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let output = Command::new(mapper)
        .current_dir(dir.path())
        .arg("--sysroot")
        .arg(root)
        .args([
            "--crate-type",
            "lib",
            "--crate-name",
            "redb",
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "-Cpanic=abort",
            "-Copt-level=0",
            "-Cdebug-assertions=no",
            "-Coverflow-checks=yes",
            "-Zmir-preserve-ub",
            "-Zmir-opt-level=0",
            "-Zallow-features=",
            "--emit=metadata",
            "--out-dir",
        ])
        .arg(build.path())
        .arg("src/lib.rs")
        .env("LD_LIBRARY_PATH", &lib)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert_eq!(format!("{:x}", Sha256::digest(&output.stdout)), digest);
    String::from_utf8(output.stdout).unwrap()
}

fn native_inputs(add: &mut dyn FnMut(&str, &str, &str)) {
    for &(name, body) in
        crate::core_contracts::layout_modules!(NativeDataSpec, NativeReleaseSpec, NativeBlockSpec)
    {
        add("specification", name, body);
    }
}

pub(crate) fn range() {
    let (dir, request, bytes) = byte_separator_mir();
    let scan = projection(
        &dir,
        include_str!("cursor/scan_mir.rs"),
        "f615089a4c99dc13bf3710fb9906c651470d530038b7faa864f35a74023a5110",
    );
    verify_layout(
        &dir,
        request,
        "Scan",
        ("Scan.specs", "Scan.verify"),
        &[
            ("GetMir", "GetMir.program"),
            ("GetSeq", "GetSeq.program"),
            ("RangeMir", "RangeMir.program"),
            ("RangeSeq", "RangeSeq.program"),
            ("ScanMir", "Scan.Mir.words"),
            ("ScanMir", "Scan.Mir.slices"),
            ("ScanProgramSpec", "Scan.NativeView.Both"),
            ("ScanLinksSpec", "Scan.NativeView.Matches"),
            ("NativeBlockSpec", "Native.named"),
            ("ScanLinksSpec", "Scan.NativeView.sourceName"),
            ("ScanSpec", "Scan.probes"),
            ("ScanSpec", "Scan.Claim"),
            ("ScanReadSpec", "Scan.Read.Law"),
            ("ScanReadSpec", "Scan.Read.Linked"),
            ("ScanReadSpec", "Scan.Read.Returns"),
            ("ProfileSpec", "Dispatch.Embedded"),
            ("ScanSpec", "Scan.scanReaders"),
        ],
        |add| {
            super::add_separator(&bytes, add);
            point_inputs(add);
            native_inputs(add);
            add("specification", "ScanMir", &scan);
            add("specification", "RangeMir", &RANGE.program("RangeMir", true));
            add("specification", "RangeSeq", &RANGE.program("RangeSeq", false));
            modules!(
                add,
                "specification",
                "cursor",
                ScanBlockSpec,
                ScanCallSpec,
                ScanCodeSpec,
                ScanDataSpec,
                ScanGuardSpec,
                ScanLinksSpec,
                ScanNativeSpec,
                ScanPathSpec,
                ScanProgramSpec,
                ScanRangeSpec,
                ScanReadSpec,
                ScanRunSpec,
                ScanSpec,
                ScanStateSpec,
                ScanWindowSpec,
            );
            modules!(
                add,
                "proof",
                "cursor",
                ScanAccess,
                ScanAdvance,
                ScanBasic,
                ScanBounds,
                ScanCalls,
                ScanCompare,
                ScanCompareRun,
                ScanConsume,
                ScanCross,
                ScanDescend,
                ScanDriver,
                ScanEnsure,
                ScanExamples,
                ScanInit,
                ScanInner,
                ScanIterate,
                ScanLaws,
                ScanLists,
                ScanLoans,
                ScanOpen,
                ScanPrepareLeaf,
                ScanProgram,
                ScanProgress,
                ScanRead,
                ScanRemaining,
                ScanRoute,
                ScanSeek,
                ScanSeekRun,
                ScanSlicesMir,
                ScanSlicesSeq,
                ScanStep,
                ScanSwing,
                ScanUnique,
                ScanUniqueFields,
                ScanVerify,
                ScanWordsMir,
                ScanWordsSeq,
            );
        },
    );
}

const CLONE_ALLOCATOR: &str =
    "<tree_store::page_store::page_manager::PageAllocator as core::clone::Clone>::clone";
const DROP_TRACKER: &str = "drop-glue::<tree_store::page_store::base::PageTracker>";
const DROP_ALLOCATOR: &str = "drop-glue::<tree_store::page_store::page_manager::PageAllocator>";
const GUARD_DEREF: &str =
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::deref_mut";
const GUARD_DROP: &str =
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::drop";
const GUARD_UNWRAP: &str =
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::unwrap";
const MAP_GET: &str = "index::<tree_store::page_store::base::PageNumber>::get";
const QUEUE_CLONE: &str =
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::clone";
const QUEUE_DEREF: &str =
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::deref";
const QUEUE_DROP: &str =
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::drop";
const QUEUE_LOCK: &str =
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::lock";
const IGNORE_TRACKER: &str = "tree_store::page_store::base::PageTracker::ignore";

const RAW: &str = "tree_store::btree::UntypedBtreeMut";

const RELOCATE: Capture = Capture {
    roots: 10,
    bodies: 93,
    select: |cmd, key| {
        select(cmd, MUT, &["relocate", "get"], &[key, key]);
        select(cmd, GUARD, &["with_page", "value"], &[key]);
        if key == "u64" {
            select(cmd, RAW, &["relocate", "relocate_helper"], &[]);
        }
    },
    calls: &[
        (12, GET_PAGE),
        (13, GET_MUT),
        (14, READ_PAGE),
        (15, WRITE_MUT),
        (18, IGNORE_TRACKER),
        (19, FREE_IF_UNCOMMITTED),
        (20, MUT_NUMBER),
        (21, DROP_TRACKER),
        (22, DROP_MUT),
        (23, DROP_PAGE),
        (24, DROP_RESOLVER),
        (25, CLONE_ALLOCATOR),
        (28, DROP_ALLOCATOR),
        (36, READ_MUT),
        (42, RESOLVER),
        (54, RESOLVE),
        (62, CLONE_PAGE),
        (82, READ_SNAPSHOT),
        (83, CLONE_TX),
        (84, DROP_TX),
        (85, MAP_GET),
        (86, QUEUE_CLONE),
        (87, QUEUE_DEREF),
        (88, QUEUE_DROP),
        (89, QUEUE_LOCK),
        (90, GUARD_DEREF),
        (91, GUARD_UNWRAP),
        (92, GUARD_DROP),
    ],
    // The queue declaration identifies the release list. Reading
    // the map does not itself flush the list.
    types: &[TO_ARC, MERGE],
};

pub(crate) fn relocate() {
    let (dir, request) = stage_redb();
    let input = projection(
        &dir,
        include_str!("relocate/reloc_mir.rs"),
        "c8e6a8f794b2527f518e3cce1fe1dbdfff469f631e841605ee472d9f8263257a",
    );
    verify_layout(
        &dir,
        request,
        "Reloc",
        ("RelocSpec.specs", "RelocVerify.verify"),
        &[
            ("MoveMir", "MoveMir.program"),
            ("MoveSeq", "MoveSeq.program"),
            ("RelocInput", "Reloc.Input.helper"),
            ("RelocProgramSpec", "Reloc.NativeView.Both"),
            ("RelocLinksSpec", "Reloc.NativeView.Matches"),
            ("NativeBlockSpec", "Native.named"),
            ("RelocLinksSpec", "Reloc.NativeView.sourceName"),
            ("RelocProgramSpec", "Reloc.NativeView.Codecs"),
            ("RelocSpec", "Reloc.PagePrograms"),
            ("RelocSpec", "Reloc.PageCalls"),
            ("RelocSpec", "Reloc.ExactRun"),
            ("RelocSpec", "Reloc.Law"),
            ("RelocSpec", "Reloc.Decode.Captured"),
            ("RelocDecodeSpec", "Reloc.Decode.Runs"),
            ("RelocDecodeSpec", "Reloc.Decode.compile"),
        ],
        |add| {
            for &(name, body) in crate::core_contracts::layout_modules!(Lex, Map, WordOrder) {
                add("proof", name, body);
            }
            native_inputs(add);
            add("specification", "RelocInput", &input);
            add("specification", "MoveMir", &RELOCATE.program("MoveMir", true));
            add("specification", "MoveSeq", &RELOCATE.program("MoveSeq", false));
            modules!(
                add,
                "specification",
                "relocate",
                RelocCalls,
                RelocCode,
                RelocDecodeSpec,
                RelocLinksSpec,
                RelocNativeSpec,
                RelocPages,
                RelocProgramSpec,
                RelocRun,
                RelocSpec,
                RelocStep,
            );
            modules!(
                add,
                "proof",
                "relocate",
                RelocBuffers,
                RelocChildren,
                RelocDecode,
                RelocEntry,
                RelocExamples,
                RelocFrame,
                RelocHelper,
                RelocLayout,
                RelocProgram,
                RelocReject,
                RelocResult,
                RelocSample,
                RelocSkip,
                RelocTree,
                RelocTrim,
                RelocUnique,
                RelocUpdate,
                RelocVerify,
            );
        },
    );
}
