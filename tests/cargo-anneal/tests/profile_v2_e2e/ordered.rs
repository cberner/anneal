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
//!
//! Ordered.verify includes Direct.verify on the same Captured.program.
//! Compare their controller inputs in the same process, in a shared
//! receipt directory, or across CI jobs. The common source digest covers
//! the sorted map from module names to [role, sourceSha256] pairs.

use std::{collections::BTreeSet, fs, process::Command};

use anneal_testkit::{VerifyReceipt, VerifySuccessReceipt, assert_verified_untainted};
use serde_json::json;
use sha2::{Digest, Sha256};

use super::{
    byte_separator_mir, check_capture_with_services, page_capture, stage_redb, supplemental_mir,
    verify_layout,
};

#[path = "ordered/closure.rs"]
mod closure;
#[path = "ordered/inputs.rs"]
pub(crate) mod inputs;
#[path = "ordered/inventory.rs"]
mod inventory;
#[path = "ordered/table_api.rs"]
mod table_api;
pub(crate) use inventory::Inventory;

const TREE: &str = "tree_store::btree::Btree::<K, V>";
const GUARD: &str = "tree_store::btree_base::AccessGuard::<'a, V>";
const OWNED: &str = "table::OwnedAccessGuard::<V>";
const READ_ONLY: &str = "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>";
const READ_ONLY_METADATA: &str = "<table::ReadOnlyTable<K, V> as table::ReadableTableMetadata>";
const METADATA: &str = "table::ReadableTableMetadata";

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

// Use the same selections to drive capture and to check the resolved
// roots in its companion report (inventory::selected).
trait Selection {
    fn root(&mut self, owner: &str, method: &str, args: &[&str]);
}

impl Selection for Command {
    fn root(&mut self, owner: &str, method: &str, args: &[&str]) {
        let path = format!("{owner}::{method}");
        if args.is_empty() {
            self.args(["--select", &path]);
        } else {
            let item = json!({ "path": path, "args": args });
            self.arg("--instantiate").arg(item.to_string());
        }
    }
}

fn select(cmd: &mut dyn Selection, owner: &str, methods: &[&str], args: &[&str]) {
    for method in methods {
        cmd.root(owner, method, args);
    }
}

const ORDERED_CAPTURES: &[Capture] = &[LOOKUP, EDITS, RANGE, RELOCATE, TABLE_READS, INSERT_RUN];

struct Capture {
    // Tree Borrows and ordinary, in the order used by programs.
    modules: [&'static str; 2],
    roots: usize,
    bodies: usize,
    select: fn(&mut dyn Selection, &str),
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
        for key in ["u64", "&[u8]"] {
            (self.select)(&mut cmd, key);
        }
        cmd
    }

    fn capture(&self, dir: &tempfile::TempDir, request: &serde_json::Value, tb: bool) {
        let mut cmd = self.command(dir, request, tb);
        for name in self.calls.iter().map(|&(_, name)| name).chain(self.types.iter().copied()) {
            cmd.args(["--assume-stub", name]);
        }
        check_capture_with_services(dir, cmd, self.roots, self.bodies, self.calls, self.types);
    }

    fn programs(&self, inventory: &mut Inventory, add: &mut dyn FnMut(&str, &str, &str)) {
        for (module, tb) in self.modules.into_iter().zip([true, false]) {
            let (dir, request) = stage_redb();
            self.capture(&dir, &request, tb);
            let path = dir.path().join("capture");
            inventory.capture(module, &path);
            add("specification", module, &supplemental_mir(&path, module));
        }
    }
}

// The byte snapshot must refer to the same lease as the byte reader.
// The projected guard can contain either a shared or an exclusive page.
const LOOKUP: Capture = Capture {
    modules: ["GetMir", "GetSeq"],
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

// Keep the insert run's service boundary separate from the 518 bodies
// indexed by the read and edit evaluators.
const INSERT_RUN: Capture = Capture {
    modules: ["InsertRunMir", "InsertRunSeq"],
    roots: 4,
    bodies: 10,
    select: |cmd, key| {
        let owner = "tree_store::btree_cursor::InsertRun";
        if key == "u64" {
            select(cmd, owner, &["buffered_previous", "buffered_next"], &[]);
        }
        select(cmd, owner, &["rejects"], &[key]);
    },
    calls: &[
        (4, "tree_store::btree_base::OwnedEntryBuffer::back"),
        (5, "tree_store::btree_base::OwnedEntryBuffer::front"),
        (7, "tree_store::btree_cursor::InsertRun::next_key"),
    ],
    types: &[],
};

// The constructor and guard decoder supply the owner and snapshot
// signatures used by get. The remaining lookup bodies are reachable
// from these roots. TableRead.Code checks the complete embedding.
const TABLE_READS: Capture = Capture {
    modules: ["PublicMir", "PublicSeq"],
    roots: 18,
    bodies: 81,
    select: |cmd, key| {
        select(cmd, TREE, &["new"], &[key, key]);
        select(cmd, GUARD, &["value"], &[key]);
        select(cmd, OWNED, &["new", "value"], &[key]);
        select(cmd, READ_ONLY, &["get"], &[key, key, key]);
        select(cmd, READ_ONLY, &["first", "last"], &[key, key]);
        select(cmd, READ_ONLY_METADATA, &["len"], &[key, key]);
        let table = format!("table::ReadOnlyTable<{key}, {key}>");
        select(cmd, METADATA, &["is_empty"], &[&table]);
    },
    calls: &[
        (18, RESOLVE),
        (19, DROP_RESOLVER),
        (23, READ_MUT),
        (24, READ_PAGE),
        (26, CLONE_PAGE),
        (40, DROP_PAGE),
        (79, READ_SNAPSHOT),
        (80, DROP_TX),
    ],
    types: LOOKUP.types,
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
        "ScanSpec" => {
            include(include_str!("point/PointSpec.lean"), 12, Some(&LOOKUP));
            include(source, 13, Some(&RANGE));
        }
        "RelocSpec" => {
            include(source, 22, Some(&RELOCATE));
        }
        "OrderedSpec" => {
            include(include_str!("point/PointSpec.lean"), 12, Some(&LOOKUP));
            include(include_str!("update/UpdateCheckSpec.lean"), 64, Some(&EDITS));
            include(include_str!("cursor/ScanSpec.lean"), 13, Some(&RANGE));
            include(include_str!("relocate/RelocSpec.lean"), 22, Some(&RELOCATE));
            include(source, 57, Some(&TABLE_READS));
            for &(_, path) in INSERT_RUN.calls {
                notes.insert(format!("the insert run contract for {path}"));
            }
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

fn point_inputs(inventory: &mut Inventory, add: &mut dyn FnMut(&str, &str, &str)) {
    LOOKUP.programs(inventory, add);
    point_modules(&mut *add);
    modules!(add, "proof", "point", PointExamples, PointVerify);
}

fn point_modules(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
    for &(name, body) in crate::core_contracts::layout_modules!(
        FieldsSpec,
        DispatchDataSpec,
        DispatchBlockSpec,
        DispatchSpec
    ) {
        add("specification", name, body);
    }
    let &[(name, body)] = crate::core_contracts::layout_modules!(FieldBounds);
    add("proof", name, body);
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
        |add, inventory| {
            inventory.capture("ByteMir", &dir.path().join("capture"));
            super::add_separator(&bytes, add);
            point_inputs(inventory, add);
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
    modules: ["WriteMir", "WriteSeq"],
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
#[path = "ordered/edits.rs"]
pub(crate) mod edits;

// The pinned_redb_ suite starts with Rust sources alone. This client
// also imports the transaction theorem from the joint replay.
#[test]
#[ignore = "set ANNEAL_TEST_REDB_JOINT_LIB to the exported redb_transactions joint lean-lib"]
fn replays_joint_redb_transaction_edit() {
    let lib = std::env::var_os("ANNEAL_TEST_REDB_JOINT_LIB").expect("missing joint lean-lib");
    let lib = fs::canonicalize(lib).expect("cannot resolve joint lean-lib");
    assert!(lib.join("JointVerify.olean").is_file());
    let dir = tempfile::tempdir().unwrap();
    let compile = |kind: &str, module: &str, source: &str| {
        edits::stage(dir.path(), &lib, module, source);
        super::compile_mir(dir.path(), &lib, module, edits::limit(kind, module));
    };
    modules!(
        compile,
        "test",
        "writer",
        RedbKernel,
        EmptyEdit,
        EmptyCase,
        EmptyStart,
        WriterPage,
        WriterCut,
        SlotScan,
        SlotCall,
        SlotStep,
        CallPause,
        CallResume,
        CallLocate,
        CallBoundary,
        CutEncode,
        CutDecode,
        CutPrepare,
        FirstInsertStorage,
        FirstInsertValues,
        FirstInsertLayout,
        FirstInsertStart,
        SliceInsertCheck,
        TransactionGrant,
        TransactionInsert,
        TransactionDirectory,
        TransactionPool,
        TransactionGrowth,
        TransactionCreate,
        TransactionPins,
        TransactionImage,
        TransactionPublish,
        TransactionReader,
        TransactionChange,
        TransactionAbort,
        TransactionHistory,
        TransactionTimeline,
        TransactionReplace,
        TransactionAcquire,
        TransactionPayment,
        TransactionSource,
        TransactionCaller,
        TransactionInstall,
        TransactionFill,
        TransactionLeaves,
        TransactionClose,
        TransactionRoutes,
        TransactionLoaded,
        TransactionCommit,
        TransactionPaths,
        TransactionDrain,
        TransactionDurable,
        TransactionVisibility,
        TransactionRead,
    );
    modules!(
        compile,
        "checkpoint",
        "writer",
        TransactionDirectoryCheck,
        TransactionBoundary,
        TransactionUpdated,
        TransactionReplaceCheck,
        TransactionReplay,
    );
    assert!(dir.path().join("TransactionReplay.olean").is_file());
    eprintln!("TransactionReplay checked");
}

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
// resolver error path. Repeat get and len on each tagged insertion's
// returned memory with fresh borrow trees. Test both errors for u64.
fn public_edit_sources(mut compile: impl FnMut(&str, &str, &str)) {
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
        ReadQueries,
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
    checkpoints::compile(&mut compile);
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
        TaggedRead,
    );
    checkpoints::tagged(&mut compile);
    modules!(compile, "test", "writer", TaggedControl, TaggedInsert, ReadTaggedEnd);
}

// The controller receipt already supplies the separator, physical
// edit proofs and the smaller programs used to check their calls.
// The publication receipt includes both read paths on the resulting
// store. Reuse the same projections and definitions as the per-operation
// checks, including the recorded service identities.
pub(crate) fn update_inputs(
    dir: &tempfile::TempDir,
    inventory: &mut Inventory,
    mut supply: impl FnMut(&str, &str, String),
) {
    let mut add = |role: &str, module: &str, source: &str| supply(module, role, source.to_owned());
    LOOKUP.programs(inventory, &mut add);
    TABLE_READS.programs(inventory, &mut add);
    let table = projection(dir, include_str!("ordered/table_mir.rs"), TABLE_MIR);
    table_api::check_projection(&table);
    inventory.source(TABLE_MODULE, &table);
    add("specification", TABLE_MODULE, &table);
    INSERT_RUN.programs(inventory, &mut add);
    let edits = cursor_projection(dir);
    inventory.source("MutMir", &edits);
    add("specification", "MutMir", &edits);
    EDITS.programs(inventory, &mut add);
    range_programs(dir, inventory, &mut add);
    relocate_programs(dir, inventory, &mut add);
    update_modules(add);
}

// Keep all static inputs added by the ordered unit in the same
// inventory for live verification, retained receipts and namespace
// checks. Inventory binds the generated programs separately.
fn update_modules(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
    point_modules(&mut add);
    modules!(add, "proof", "point", PointExamples);
    edit_modules(&mut add);
    native_inputs(&mut add);
    range_modules(&mut add);
    modules!(add, "specification", "cursor", TypedRangeSpec);
    modules!(add, "proof", "cursor", TypedRange);
    modules!(
        add,
        "specification",
        "mutable",
        MutCodeSpec,
        MutLinkSpec,
        MutFrameSpec,
        MutCallSpec,
        MutBlockSpec,
        MutRunSpec,
        MutStateSpec,
        MutWrapperSpec,
        MutSeekSpec,
        MutTreeSpec,
        MutVisitSpec,
        MutReadSpec,
        MutPopSpec,
        MutDeleteSpec,
        MutHomeSpec,
        MutNeighborSpec,
        MutBatchSpec,
        MutFlushSpec,
        MutPushSpec,
        MutServiceSpec,
        MutOfferSpec,
        MutInsertSpec,
        MutPeekSpec,
        MutChangeSpec,
        MutCloseSpec,
        MutHistorySpec,
        MutRecoverySpec,
        MutGuardSpec,
        MutSpec,
    );
    modules!(
        add,
        "proof",
        "mutable",
        MutUnique,
        MutBasic,
        MutPublic,
        MutAttach,
        MutSeek,
        MutOpen,
        MutSearch,
        MutEnsure,
        MutPrepare,
        MutLeaf,
        MutBrowse,
        MutObserve,
        MutPop,
        MutErase,
        MutReturned,
        MutDeleted,
        MutCommit,
        MutDelete,
        MutHome,
        MutSample,
        MutOpenRun,
        MutNormalize,
        MutSaved,
        MutBatch,
        MutResume,
        MutCopies,
        MutConsume,
        MutFlush,
        MutBytes,
        MutCompare,
        MutSwitch,
        MutPush,
        MutAdd,
        MutService,
        MutStart,
        MutMap,
        MutInsert,
        MutDetached,
        MutPeekRun,
        MutGives,
        MutGuards,
        MutHeld,
        MutPeek,
        MutChange,
        MutClose,
        MutExact,
        MutRecovery,
        MutSession,
        MutRunClient,
        MutThreshold,
        MutEager,
        MutSingleton,
        MutGrowth,
        MutVerify,
    );
    relocate_modules(&mut add);
    modules!(
        add,
        "specification",
        "ordered",
        ModeSpec,
        TableReadSpec,
        EndpointSpec,
        OwnedSpec,
        GapCodeSpec,
        GapSpec,
        ResumeSpec,
        MapEditSpec,
        OrderedSpec
    );
    modules!(add, "proof", "ordered", TableReadCode, TableMetadata, TableReadLaws);
    modules!(
        add,
        "proof",
        "ordered",
        EndpointCalls,
        EndpointLeaf,
        EndpointBranch,
        EndpointRows,
        EndpointClient,
        OwnedRead,
    );
    modules!(
        add,
        "specification",
        "ordered",
        TableCodeSpec,
        TableApiRunSpec,
        TableApiReadSpec,
        TableApiRangeSpec,
        TableApiOpenSpec,
        TableApiBoundSpec,
        TableApiCursorSpec,
        TableApiEditSpec,
        TableApiPopLoopSpec,
        TableApiPopCursorSpec,
        TableApiPopKeySpec,
        TableApiPopFeedSpec,
        TableApiPopSpec,
        TableApiSessionSpec,
        ProgressEditSpec,
        BatchProgressSpec,
        WalkProgressSpec,
        ProgressSpec,
        MultiStepSpec,
        MultiFreeSpec,
        MultiInlineSpec,
        MultiWalkSpec,
        MultiOpenSpec,
        MultiGroupSpec,
        MultiMapSpec,
        MultiEditSpec,
        MultiResizeSpec,
        MultiRetireSpec,
        MultiBuildSpec,
        MultiModelSpec,
        MultiStorageSpec,
        MultiTreeSpec,
        MultiSetSpec,
        BufferProgressSpec,
        FlushFrameSpec,
        FlushSeekSpec,
        FlushCloseSpec,
        FlushStoredSpec,
        FilterCloseSpec,
        FilterLoopSpec,
        FilterClientSpec,
        PredicateMapSpec,
        OrderedHistorySpec,
        EntrySpec,
        RetainLoopSpec,
        RetainFinishSpec,
        ParkResolveSpec,
        ParkEndSpec,
        ParkActivateSpec,
        ParkCloseSpec,
        ParkChainSpec,
        ParkClientSpec,
        EditFaultSpec,
        FaultRouteSpec,
        TableApiSpec,
    );
    modules!(
        add,
        "proof",
        "ordered",
        TableApiRead,
        TableApiRange,
        TableApiOpen,
        TableApiBound,
        TableApiPeek,
        TableApiCursor,
        TableApiEdit,
        TableApiPopLoop,
        TableApiPopCursor,
        TableApiPopKey,
        TableApiPopLocate,
        TableApiPopSearch,
        TableApiPopRelease,
        TableApiPopStored,
        TableApiPop,
        TableApiSession,
        TableApiPopClient,
        TableApiExamples,
        ProgressExamples,
        MemberExamples,
        LoanExamples,
        ProgressEdit,
        WalkProgressLaws,
        BatchProgress,
        TableProgressLaws,
        MultiFree,
        MultiInline,
        MultiWalk,
        MultiOpen,
        MultiGroupLaws,
        MultiMap,
        MultiEdit,
        MultiGrow,
        MultiShrink,
        MultiRetire,
        MultiCopy,
        MultiBuild,
        MultiFrames,
        MultiStorage,
        MultiTree,
        MultiSet,
        BufferProgress,
        FlushFrame,
        FlushSeek,
        FlushClose,
        FlushStored,
        FilterClose,
        FilterLoop,
        FilterClient,
        PredicateMap,
        OrderedHistory,
        Entry,
        RetainLoop,
        RetainFinish,
        ParkResolve,
        ParkEnd,
        ParkActivate,
        ParkClose,
        ParkChain,
        ParkRead,
        ParkRelease,
        ParkClient,
        EditFault,
        FaultRoute,
        TableApiLaws,
    );
    modules!(add, "proof", "ordered", GapCalls, GapReject, GapOrder, GapClient, GapHistory);
    modules!(add, "proof", "ordered", ResumeCut, ResumeProof, ResumeClient);
    modules!(add, "proof", "ordered", ModeProof, ModeClient);
    modules!(add, "proof", "ordered", MapEditRows, MapEditResult, MapEditSteps);
    modules!(add, "proof", "ordered", MapEditProgress, MapEdits);
    modules!(add, "proof", "ordered", OrderedClient, OrderedLaws, OrderedKeys, OrderedVerify);
}

fn edit_modules(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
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
        HeaderFrameSpec,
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
        CallPush,
        HeaderPlain,
        HeaderTagged,
        HeaderEntry,
        HeaderSpan,
        HeaderPlans,
        VersionedReceipt,
        VersionedPrefix,
        VersionedSegment,
        CallPop,
        StackAdvance,
        ReturnTerm,
        JumpMotion,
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
    modules: ["RangeMir", "RangeSeq"],
    roots: 99,
    bodies: 193,
    select: range_roots,
    calls: &[
        (101, READ_PAGE),
        (104, RESOLVE),
        (105, DROP_PAGE),
        (107, DROP_RESOLVER),
        (108, CLONE_RESOLVER),
        (113, PAGE_NUMBER),
        (117, READ_MUT),
        (126, CLONE_PAGE),
        (188, READ_SNAPSHOT),
        (189, DROP_TX),
        (190, PATH_CLEAR),
        (191, PATH_TRUNCATE),
        (192, PATH_DROP),
    ],
    types: &[TO_ARC, WRITE_MUT],
};

fn range_roots(cmd: &mut dyn Selection, key: &str) {
    (LOOKUP.select)(cmd, key);
    let kv = [key, key];
    select(cmd, TREE, &["range_bounds"], &kv);
    // The typed constructor takes a separate key representation
    // and a range. Cover both closure arms and the no-call case.
    let half = format!("core::ops::Range<{key}>");
    for range in [half.as_str(), "core::ops::RangeFull"] {
        select(
            cmd,
            "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>",
            &["new"],
            &[key, key, range, key],
        );
        select(cmd, "tree_store::btree_iters", &["encode_bounds"], &[key, key, range]);
    }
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
// Pin each output. The scan, table and relocation laws also check
// overlap with their native captures. MutLinkSpec checks the resolved
// entry points of the separate mutable cursor projection.
const SCAN_MIR: &str = "4de3e67443ba65e0818a6b52538853bbcf5219220a98e9eae46b7f6b5e3575c8";
const MUT_MIR: &str = "db44ddb440dc2d6eedeb82a39a76774ddd1226eb9d753d718ed06f95f0e95314";
const RELOC_INPUT: &str = "c8e6a8f794b2527f518e3cce1fe1dbdfff469f631e841605ee472d9f8263257a";

const TABLE_MODULE: &str = "TableApiMir";
const TABLE_MIR: &str = "c0aee052f0846e7ead3d218a6b44617a92a48262b1689d8272369131f4aaf292";
const PROJECTIONS: [(&str, &str); 4] = [
    ("ScanMir", SCAN_MIR),
    ("MutMir", MUT_MIR),
    ("RelocInput", RELOC_INPUT),
    (TABLE_MODULE, TABLE_MIR),
];

fn cursor_projection(dir: &tempfile::TempDir) -> String {
    let edits = projection(dir, include_str!("cursor/edit_mir.rs"), MUT_MIR);
    table_api::check_cursors(&edits);
    edits
}

fn projection(dir: &tempfile::TempDir, driver: &str, digest: &str) -> String {
    let build = tempfile::TempDir::new().unwrap();
    let root = &super::tools().sysroot;
    let lib = root.join("lib");
    let mapper = build.path().join("project");
    fs::write(build.path().join("project.rs"), include_str!("cursor/project.rs")).unwrap();
    fs::write(build.path().join("main.rs"), driver).unwrap();
    if driver == include_str!("ordered/table_mir.rs") {
        fs::write(build.path().join("entry_mir.rs"), include_str!("ordered/entry_mir.rs")).unwrap();
        fs::write(build.path().join("progress_mir.rs"), include_str!("ordered/progress_mir.rs"))
            .unwrap();
    }
    let built = Command::new(root.join("bin/rustc"))
        .current_dir(build.path())
        .args(["--edition", "2024", "main.rs", "-L"])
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

fn native_inputs(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
    for &(name, body) in
        crate::core_contracts::layout_modules!(NativeDataSpec, NativeReleaseSpec, NativeBlockSpec)
    {
        add("specification", name, body);
    }
}

fn range_programs(
    dir: &tempfile::TempDir,
    inventory: &mut Inventory,
    add: &mut dyn FnMut(&str, &str, &str),
) {
    let scan = projection(dir, include_str!("cursor/scan_mir.rs"), SCAN_MIR);
    inventory.source("ScanMir", &scan);
    add("specification", "ScanMir", &scan);
    RANGE.programs(inventory, add);
}

fn range_modules(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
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
        ScanInit,
        ScanInner,
        ScanIterate,
        ScanLaws,
        ScanLists,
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
        ScanWordsMir,
        ScanWordsSeq,
    );
}

pub(crate) fn range() {
    let (dir, request, bytes) = byte_separator_mir();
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
        |add, inventory| {
            inventory.capture("ByteMir", &dir.path().join("capture"));
            super::add_separator(&bytes, add);
            point_inputs(inventory, add);
            native_inputs(&mut *add);
            range_programs(&dir, inventory, add);
            range_modules(&mut *add);
            modules!(add, "proof", "cursor", ScanLoans, ScanExamples, ScanVerify);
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
    modules: ["MoveMir", "MoveSeq"],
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

fn relocate_programs(
    dir: &tempfile::TempDir,
    inventory: &mut Inventory,
    add: &mut dyn FnMut(&str, &str, &str),
) {
    let input = projection(dir, include_str!("relocate/reloc_mir.rs"), RELOC_INPUT);
    inventory.source("RelocInput", &input);
    add("specification", "RelocInput", &input);
    RELOCATE.programs(inventory, add);
}

fn relocate_modules(mut add: impl FnMut(&'static str, &'static str, &'static str)) {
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
        RelocFrame,
        RelocHelper,
        RelocLayout,
        RelocProgram,
        RelocResult,
        RelocSkip,
        RelocTree,
        RelocTrim,
        RelocUnique,
        RelocUpdate,
    );
}

pub(crate) fn relocate() {
    let (dir, request) = stage_redb();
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
        |add, inventory| {
            for &(name, body) in crate::core_contracts::layout_modules!(Lex, Map, WordOrder) {
                add("proof", name, body);
            }
            native_inputs(&mut *add);
            relocate_programs(&dir, inventory, add);
            relocate_modules(&mut *add);
            modules!(
                add,
                "proof",
                "relocate",
                RelocExamples,
                RelocSample,
                RelocReject,
                RelocVerify
            );
        },
    );
}

// Check the union of the four proof selections and the rest of the
// ordered API in a single crate. Include the read and pop endpoints
// even though the map theorems do not give them their own contracts.
fn ordered_roots(cmd: &mut Command) {
    const LEAF: &str = "tree_store::btree_base::LeafAccessor::<'a>";
    const BRANCH: &str = "tree_store::btree_base::BranchAccessor::<'b, T>";
    const PAGE: &str = "tree_store::page_store::base::PageImpl";
    select(
        cmd,
        LEAF,
        &[
            "new",
            "num_pairs",
            "key_section_start",
            "key_start",
            "value_start",
            "value_range",
            "key_unchecked",
            "length_of_pairs",
            "total_length",
            "key_end",
            "entry",
            "entry_ranges",
            "last_entry",
            "length_of_keys",
            "length_of_values",
            "offset_of_first_value",
            "offset_of_value",
            "value_end",
        ],
        &[],
    );
    select(
        cmd,
        BRANCH,
        &[
            "child_checksum",
            "child_page",
            "count_children",
            "key",
            "key_end",
            "key_offset",
            "key_section_start",
            "new",
            "num_keys",
            "total_length",
        ],
        &[PAGE],
    );
    select(
        cmd,
        "tree_store::btree_cursor::CursorPosition",
        &["has_entry", "entry_index", "move_once"],
        &[],
    );
    select(cmd, RAW, &["relocate", "relocate_helper"], &[]);
    for key in ["u64", "&[u8]"] {
        range_roots(cmd, key);
        select(cmd, LEAF, &["position", "find_key"], &[key]);
        select(cmd, BRANCH, &["child_for_key"], &[PAGE, key]);
        select(cmd, TREE, &["first", "last", "len", "first_helper", "last_helper"], &[key, key]);
        select(
            cmd,
            MUT,
            &["insert", "remove", "get", "pop_first", "pop_last", "relocate", "len"],
            &[key, key],
        );
    }
}

// Recheck the issue reproducers independently of the combined graph.
// Opaque values require a reachable call with that exact signature.
// The constructor and value reader witness the hidden owner, snapshot
// and mutable-page types in get_helper. The mutable tree borrows the
// transaction guard. Its len method takes and releases an owner.
fn focused(tb: bool) {
    let (dir, request) = stage_redb();
    let command = || {
        let mut cmd = page_capture(&dir, &request);
        if tb {
            cmd.arg("--experimental-tree-borrows");
        }
        cmd
    };
    let scan = |cmd: Command, spec: &Capture| {
        let names: Vec<_> =
            spec.calls.iter().map(|&(_, name)| name).chain(spec.types.iter().copied()).collect();
        super::mutator::scan(cmd, Some(&names));
    };
    let mut leaf = command();
    select(&mut leaf, "tree_store::btree_base::LeafAccessor::<'a>", &["position"], &["u64"]);
    super::mutator::scan(leaf, Some(&[]));
    let kv = ["u64", "u64"];
    let mut point = command();
    select(&mut point, TREE, &["get_helper", "new"], &kv);
    select(&mut point, GUARD, &["value"], &["u64"]);
    scan(point, &LOOKUP);
    let mut range = command();
    select(
        &mut range,
        "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>",
        &["next_from_inner"],
        &kv,
    );
    scan(range, &RANGE);
    for (method, spec) in [("insert", &EDITS), ("relocate", &RELOCATE)] {
        let mut write = command();
        select(&mut write, MUT, &[method, "len"], &kv);
        scan(write, spec);
    }
}

// Retain all diagnostics, including the original site counts. Paths in
// the raw report name the temporary copy of the same pinned source.
fn relative_locations(root: &std::path::Path, report: &mut serde_json::Value) {
    let items = report["report"]["by_item"].as_object_mut().unwrap();
    for sites in items.values_mut() {
        for site in sites.as_array_mut().unwrap() {
            let path = std::path::Path::new(site["location"].as_str().unwrap());
            let relative = path.strip_prefix(root).unwrap();
            assert!(relative.starts_with("src"));
            site["location"] = json!(relative);
        }
    }
}

#[test]
fn ordered_reports_keep_sites_and_relative_locations() {
    let root = std::path::Path::new("fixture");
    let sites = json!([
        {"location": "fixture/src/a.rs:1:2", "reason": "first"},
        {"location": "fixture/src/a.rs:2:1", "reason": "second"},
    ]);
    let mut report = json!({"report": {"by_item": {"get": sites}}});
    relative_locations(root, &mut report);
    assert_eq!(
        report["report"]["by_item"]["get"],
        json!([
            {"location": "src/a.rs:1:2", "reason": "first"},
            {"location": "src/a.rs:2:1", "reason": "second"},
        ])
    );
}

// A standalone evaluator program needs the target settings, without
// the compiler path, source locations or environment of the capture.
fn evaluator_program(mut manifest: serde_json::Value) -> serde_json::Value {
    let mut program = manifest["program"].take();
    let config = &manifest["configuration"];
    for (field, key) in [
        ("pointer_width_bits", "pointer_bits"),
        ("target", "target"),
        ("overflow_checks", "overflow_checks"),
        ("panic", "panic"),
        ("target_feature", "target_feature"),
    ] {
        if let Some(value) = program.get(field) {
            assert_eq!(value, &config[key], "conflicting evaluator field {field}");
        }
        if let Some(value) = config.get(key) {
            program[field] = value.clone();
        } else {
            assert_eq!(key, "target_feature");
        }
    }
    program
}

#[test]
fn evaluator_input_keeps_the_target_without_the_host() {
    let config = json!({
        "target": "x86_64-unknown-linux-gnu", "pointer_bits": 64,
        "panic": "abort", "overflow_checks": true, "env": {"test": "private"},
    });
    let manifest = json!({
        "configuration": config, "program": {"mir_profile_version": 2, "bodies": []},
        "source_files": [{"path": "path"}], "compiler": {"sysroot": "path"},
    });
    assert_eq!(
        evaluator_program(manifest.clone()),
        json!({
            "target": "x86_64-unknown-linux-gnu", "pointer_width_bits": 64,
            "panic": "abort", "overflow_checks": true, "mir_profile_version": 2, "bodies": [],
        })
    );
    let mut bad = manifest;
    bad["program"]["pointer_width_bits"] = json!(32);
    assert!(std::panic::catch_unwind(|| evaluator_program(bad)).is_err());
}

// OrderedCases invokes these bodies, reads their local types or stops
// at the queue service. The definition census ignores numbering, so
// check the concrete slots in both emitted programs as well.
const EXAMPLE_BODIES: &[(usize, &str)] = &[
    (8, "<tree_store::btree_base::OwnedEntryBuffer as core::default::Default>::default"),
    (9, "<tree_store::btree_cursor::CursorState as core::default::Default>::default"),
    (44, QUEUE_DEREF),
    (169, "tree_store::btree_cursor::Branch::into_parts"),
    (173, "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::latch_errors::<bool>"),
    (179, "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::compare_position"),
    (192, "tree_store::btree_cursor::CursorMut::<'_, '_, &[u8], &[u8]>::check_pending_removals"),
    (211, "tree_store::btree_cursor::CursorPosition::into_parts"),
    (
        271,
        "tree_store::btree_iters::encode_bounds::<'_, &[u8], &[u8], core::ops::range::Range<&[u8]>>::{closure#0}",
    ),
    (
        272,
        "tree_store::btree_iters::encode_bounds::<'_, &[u8], &[u8], core::ops::range::Range<&[u8]>>",
    ),
    (
        273,
        "tree_store::btree_cursor_range::BtreeCursorRange::<&[u8], &[u8]>::new::<'_, core::ops::range::Range<&[u8]>, &[u8]>",
    ),
    (
        274,
        "tree_store::btree_iters::encode_bounds::<'_, &[u8], &[u8], core::ops::range::RangeFull>::{closure#0}",
    ),
    (
        275,
        "tree_store::btree_iters::encode_bounds::<'_, &[u8], &[u8], core::ops::range::RangeFull>",
    ),
    (
        276,
        "tree_store::btree_cursor_range::BtreeCursorRange::<&[u8], &[u8]>::new::<'_, core::ops::range::RangeFull, &[u8]>",
    ),
    (
        277,
        "tree_store::btree_iters::encode_bounds::<'_, u64, u64, core::ops::range::Range<u64>>::{closure#0}",
    ),
    (278, "tree_store::btree_iters::encode_bounds::<'_, u64, u64, core::ops::range::Range<u64>>"),
    (
        279,
        "tree_store::btree_cursor_range::BtreeCursorRange::<u64, u64>::new::<'_, core::ops::range::Range<u64>, u64>",
    ),
    (
        280,
        "tree_store::btree_iters::encode_bounds::<'_, u64, u64, core::ops::range::RangeFull>::{closure#0}",
    ),
    (281, "tree_store::btree_iters::encode_bounds::<'_, u64, u64, core::ops::range::RangeFull>"),
    (
        282,
        "tree_store::btree_cursor_range::BtreeCursorRange::<u64, u64>::new::<'_, core::ops::range::RangeFull, u64>",
    ),
    (399, "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::delete"),
    (400, "tree_store::btree::BtreeMut::<&[u8], &[u8]>::remove"),
    (411, "tree_store::btree_cursor::CursorMut::<'_, '_, &[u8], &[u8]>::remove_next"),
    (412, "tree_store::btree::BtreeMut::<&[u8], &[u8]>::pop_first::{closure#0}"),
    (413, "tree_store::btree::BtreeMut::<&[u8], &[u8]>::pop_first"),
    (414, "tree_store::btree_cursor::CursorMut::<'_, '_, &[u8], &[u8]>::remove_prev"),
    (415, "tree_store::btree::BtreeMut::<&[u8], &[u8]>::pop_last::{closure#0}"),
    (429, "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::delete"),
    (430, "tree_store::btree::BtreeMut::<u64, u64>::remove"),
    (478, "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::seek_to"),
    (505, "tree_store::btree_cursor_range::BtreeCursorRange::<&[u8], &[u8]>::prepare"),
];

fn check_example_bodies(bodies: &[serde_json::Value]) {
    for &(index, path) in EXAMPLE_BODIES {
        assert_eq!(
            bodies[index]["identity"],
            format!("rust-path-v1::{path}"),
            "OrderedCases body {index}",
        );
    }
}

#[test]
fn ordered_examples_reject_swapped_specializations() {
    let mut bodies = vec![serde_json::Value::Null; EXAMPLE_BODIES.last().unwrap().0 + 1];
    for &(i, path) in EXAMPLE_BODIES {
        bodies[i] = json!({"identity": format!("rust-path-v1::{path}")});
    }
    check_example_bodies(&bodies);
    bodies.swap(399, 429);
    assert!(std::panic::catch_unwind(|| check_example_bodies(&bodies)).is_err());
}

// Keep the public methods in their own graph. The evaluator and its
// examples address the original 518 B-tree bodies by number.
fn table_scan(tb: bool) -> (serde_json::Value, serde_json::Value) {
    let (dir, request) = stage_redb();
    let mut raw = super::mutator::scan(TABLE_READS.command(&dir, &request, tb), None);
    relative_locations(dir.path(), &mut raw);
    TABLE_READS.capture(&dir, &request, tb);
    let manifest =
        serde_json::from_slice(&fs::read(dir.path().join("capture/capture.json")).unwrap())
            .unwrap();
    let instances = inventory::instances(&manifest);
    assert_eq!(
        inventory::definition_digest(&instances),
        "1ad049f18720cbf3ead1c7a275cedfca9e68e40fc8c234bdb1a4c82a472dae91",
    );
    let sites = inventory::refusal_sites(&instances, &raw);
    let expected = if tb {
        "c9a631a0f676d023a41603e6f3d2edc8c8e84f9dfe4cb0812a609ff06e24f564"
    } else {
        "0df67d3dda5f59d92260ee7c794515baf93d51193ea6bd4a1c0cd4e29e2261d4"
    };
    assert_eq!(sites["sites_sha256"], expected, "changed table refusals: {sites}");
    let source = projection(&dir, include_str!("ordered/table_mir.rs"), TABLE_MIR);
    let (claims, api) = table_api::report(&manifest, &source, &instances);
    let table = json!({
        "capture": inventory::describe(&manifest),
        "definitions": instances,
        "ordered_claims": claims,
        "uncontracted": raw,
        "uncontracted_selection": sites,
    });
    (table, api)
}

// Without contracts, capture stops in the helpers behind the peeks.
// All three are non-generic. A refusal in a selected caller or a new
// helper must fail the scan even if the contracted capture succeeds.
fn insert_run_scan(tb: bool) -> serde_json::Value {
    let (dir, request) = stage_redb();
    let mut raw = super::mutator::scan(INSERT_RUN.command(&dir, &request, tb), None);
    relative_locations(dir.path(), &mut raw);
    INSERT_RUN.capture(&dir, &request, tb);
    let manifest =
        serde_json::from_slice(&fs::read(dir.path().join("capture/capture.json")).unwrap())
            .unwrap();
    let instances = inventory::instances(&manifest);
    assert_eq!(
        inventory::definition_digest(&instances),
        "8a4bc8058306dc58abece8a57fb92043a7fd014a5ab0587d462931adef242b42",
    );
    let helpers = INSERT_RUN
        .calls
        .iter()
        .map(|&(id, name)| (name, std::collections::BTreeMap::from([(name, id)])))
        .collect();
    let sites = inventory::refusal_sites(&helpers, &raw);
    let expected = if tb {
        "ac1b268b1076b297c432c05282e0c82114a20256a19deaff44449a93cd1e12ab"
    } else {
        "72d3f37d91567cad668d02f75d7f7b16aa282ce1577a1c4e92e1381d664e620c"
    };
    assert_eq!(sites["sites_sha256"], expected, "changed insert run refusals: {sites}");
    json!({
        "capture": inventory::describe(&manifest),
        "definitions": instances,
        "uncontracted": raw,
        "uncontracted_helpers": sites,
    })
}

pub(crate) fn ordered() {
    const ROOTS: usize = 162;
    const BODIES: usize = 518;
    // Shard planning assigns body ids in dependency order. Pin all
    // external identities in that order, with no spare declarations.
    const SERVICES: [&str; 41] = [
        CLONE_PAGE,
        PAGE_NUMBER,
        READ_PAGE,
        MUT_NUMBER,
        READ_MUT,
        CLONE_ALLOCATOR,
        CLONE_RESOLVER,
        DROP_PAGE,
        DROP_MUT,
        DROP_TRACKER,
        DROP_ALLOCATOR,
        DROP_RESOLVER,
        GUARD_DEREF,
        GUARD_DROP,
        GUARD_UNWRAP,
        MAP_GET,
        PATH_CLEAR,
        PATH_DROP,
        PATH_TRUNCATE,
        QUEUE_CLONE,
        QUEUE_DEREF,
        QUEUE_DROP,
        QUEUE_LOCK,
        CLONE_TX,
        DROP_TX,
        READ_SNAPSHOT,
        CLONE_SNAPSHOT,
        DROP_SNAPSHOT,
        MERGE,
        TO_ARC,
        WRITE_MUT,
        IGNORE_TRACKER,
        ALLOCATE,
        FREE,
        FREE_IF_UNCOMMITTED,
        GET_PAGE,
        GET_MUT,
        SIZE,
        RESOLVER,
        UNCOMMITTED,
        RESOLVE,
    ];
    for tb in [false, true] {
        let model = if tb { "Tb" } else { "V2" };
        let (dir, request) = stage_redb();
        let command = || {
            let mut cmd = page_capture(&dir, &request);
            if tb {
                cmd.arg("--experimental-tree-borrows");
            }
            ordered_roots(&mut cmd);
            cmd
        };
        eprintln!("Checking the ordered API in {model}");
        // The stand-alone projection is shared across profiles. Check
        // its public slots even when running only the API census.
        if !tb {
            cursor_projection(&dir);
        }
        focused(tb);
        let mut raw = super::mutator::scan(command(), None);
        relative_locations(dir.path(), &mut raw);
        let contracted = super::mutator::scan(command(), Some(&SERVICES));
        let manifest = super::mutator::checked_capture(&dir, command(), ROOTS, BODIES, &SERVICES);
        check_example_bodies(manifest["program"]["bodies"].as_array().unwrap());
        let graph = inventory::describe(&manifest);
        let instances = inventory::instances(&manifest);
        let (table, api) = table_scan(tb);
        let methods = api["methods"].as_object().unwrap();
        assert_eq!(methods.len(), 212);
        assert_eq!(methods.values().filter(|m| !m["projection"].is_null()).count(), 116);
        assert_eq!(methods.values().filter(|m| !m["cursor_projection"].is_null()).count(), 16);
        let insert = &methods["table::Table::<'txn, K, V>::insert"]["projection"];
        assert_eq!(insert["result"], "Update.Public.Insert");
        assert_eq!(insert["progress"], "TableProgress.Mutations");
        let key = "table::Table::<'txn, K, V>::retain_in";
        assert_eq!(methods[key]["projection"]["progress"], "TableProgress.Keep.Law");
        assert_eq!(api["supplementary"]["progress"], "Ordered.Calls");
        let owned = &methods["table::ReadOnlyTable::<K, V>::get_owned"]["projection"];
        assert_eq!(owned["result"], "TableApi.LookupAt");
        assert_eq!(owned["instances"].as_object().unwrap().len(), 2);
        assert_eq!(api["supplementary"]["lean_sha256"], TABLE_MIR);
        let run = insert_run_scan(tb);
        // Check every resolved root against its own production graph.
        let scanned: BTreeSet<_> = instances.values().flat_map(|v| v.keys().copied()).collect();
        for capture in ORDERED_CAPTURES {
            let roots = inventory::selected(capture);
            if capture.modules == TABLE_READS.modules {
                assert_eq!(table["capture"]["selected"], json!(roots));
            } else if capture.modules == INSERT_RUN.modules {
                assert_eq!(run["capture"]["selected"], json!(roots));
            } else {
                for root in roots {
                    assert!(scanned.contains(root.as_str()), "missing ordered root {root}");
                }
            }
        }
        // The issue names the families of 66 definitions. This larger
        // selection contains 38 singletons, 58 pairs and two methods
        // instantiated at four combinations of key and range type.
        assert_eq!(instances.len(), 98);
        assert_eq!(instances.values().filter(|v| v.len() == 4).count(), 2);
        assert_eq!(instances.values().filter(|v| v.len() == 2).count(), 58);
        // Both profiles select the same definitions and instances.
        assert_eq!(
            inventory::definition_digest(&instances),
            "d7848869703bd5407c29632a77e4b1683198ad57fd41752e5ec22496b6ae61a6",
        );
        let sites = inventory::refusal_sites(&instances, &raw);
        // The uncontracted run still rejects storage types at uses
        // inside the selected methods. Keep those failures visible
        // and catch a new one even if the contracted scan succeeds.
        // A missing report would lose all the known refusals at once.
        // Update this baseline explicitly when the raw scan succeeds.
        assert_eq!(raw["status"], "unsupported", "changed {model} raw scan status");
        {
            let refusals = &raw["report"]["by_item"];
            for key in ["u64", "&[u8]"] {
                for (owner, method) in [
                    ("Btree", "get"),
                    ("Btree", "range_bounds"),
                    ("BtreeMut", "insert"),
                    ("BtreeMut", "remove"),
                    ("BtreeMut", "relocate"),
                ] {
                    let path = format!("tree_store::btree::{owner}::<{key}, {key}>::{method}");
                    let failures = refusals[&path].as_array().unwrap();
                    assert!(
                        failures.iter().any(|failure| {
                            failure["reason"].as_str().unwrap().contains("alloc::sync::Arc<")
                        }),
                        "expected the page storage refusal in {path}: {failures:?}"
                    );
                }
            }
            let expected = if tb {
                "5cb401251f4f66e6b1d208597fbdfd69bfa99e3ea6b38893650d7c3eb714e0b9"
            } else {
                "8a6a34a3f240f65de03ea63c50f1b263000f9fd23401c677e54d50f013429cf6"
            };
            assert_eq!(sites["sites_sha256"], expected, "changed {model} refusals: {sites}");
        }
        super::mutator::admission(
            &dir.path().join("capture"),
            model,
            BODIES,
            None,
            &[
                ("AdapterCases", include_str!("writer/OrderedCases.lean")),
                ("EncodedCases", include_str!("writer/EncodedCases.lean")),
            ],
        );
        let report = json!({
            "redb_revision": REVISION,
            "capture": graph,
            "definitions": instances,
            "uncontracted": raw,
            "uncontracted_selection": sites,
            "with_service_contracts": contracted,
            "read_only_table": table,
            "insert_run": run,
            "table_api": api,
        });
        write_report(model, "scan", &serde_json::to_vec_pretty(&report).unwrap());
        if !tb && std::env::var_os("ANNEAL_TEST_REDB_RECEIPTS").is_some() {
            // Preserve the admitted program for the Profile v2 evaluator.
            let program = evaluator_program(manifest);
            write_report(model, "program", &serde_json::to_vec(&program).unwrap());
        }
    }
}

const REVISION: &str = "c64caaa41b960e0daa5bb3e06e91f88387c39dda";

// Preserve the verifier's exact output separately from the harness's
// description of the supplementary captures. The latter do not enlarge
// the primary unit's safety judgment. To retain the files, point
// ANNEAL_TEST_REDB_RECEIPTS at an existing empty directory.
pub(crate) fn record(
    outcome: &crate::common::VerifyOutcome,
    inventory: Inventory,
    common: Option<&BTreeSet<String>>,
) {
    let VerifyReceipt::Verified(receipt) = &outcome.receipt else { unreachable!() };
    let audit = &receipt.audit;
    let programs = inventory.bind(audit);
    assert!(receipt.taint_reasons.is_empty());
    assert_eq!(audit["sorryDeclarations"], json!([]));
    let theorem = audit["theorem"].as_str().unwrap();
    eprintln!(
        "{theorem} checked {} declarations, specification manifest {}",
        audit["replayedDeclarations"], receipt.specification_manifest_sha256
    );

    let scope = Scope::of(theorem);
    let stem = scope.stem;
    check_evidence(theorem, receipt, &programs);
    assert_eq!(common.is_some(), matches!(theorem, "Direct.verify" | "Ordered.verify"));
    let controller = common.map(|modules| {
        let fields = controller_fields(
            modules,
            audit,
            &receipt.capture_sha256,
            &receipt.model_manifest_sha256,
        );
        static SHARED: std::sync::OnceLock<serde_json::Value> = std::sync::OnceLock::new();
        compare_controller(&SHARED, &fields);
        fields
    });
    let bytes = &outcome.output.stdout;
    let summary = json!({
        "redb_revision": REVISION,
        "theorem": theorem,
        "controller": controller,
        "receipt_sha256": format!("{:x}", Sha256::digest(bytes)),
        "supplementary_programs": scope.disclose(&programs),
    });
    if let Some(dir) = std::env::var_os("ANNEAL_TEST_REDB_RECEIPTS") {
        let dir = std::path::Path::new(&dir);
        if let Some(digest) = publish(dir, stem, bytes, &summary, common)
            && let Some(reports) = ci_reports()
        {
            report(&reports, stem, &digest);
        }
    }
}

// Reconstruct both receipts' author disclosures from the checked-in
// specifications and the actual adapter calls. Only their intersection
// is shared. Ordered.verify also uses the point, edit, range and move
// programs, even when the two tests run in separate processes.
fn controller_notes(
    theorem: &str,
    programs: &std::collections::BTreeMap<String, serde_json::Value>,
) -> BTreeSet<String> {
    let mut notes: BTreeSet<_> =
        include_str!("../fixtures/profile_v2_branch_layout/EntrySuccessSpec.lean")
            .lines()
            .filter_map(|line| line.strip_prefix("-- anneal-assumes ").map(str::to_owned))
            .collect();
    for module in ["FillMir", "FlowMir"] {
        let services = programs[module]["external_bodies"].as_object().unwrap();
        assert!(!services.is_empty());
        for path in services.values() {
            let path = path.as_str().unwrap();
            notes.insert(format!("the {module} adapter contract for {path}"));
        }
    }
    for path in super::mutator::SERVICES {
        notes.insert(format!("the page-store contract for {path}"));
    }
    if theorem == "Ordered.verify" {
        disclose("OrderedSpec", include_str!("ordered/OrderedSpec.lean"), &mut notes);
    }
    notes
}

// The root includes the inherited controller and service assumptions.
// Recreate the exact submitted bytes before computing its digest.
fn update_digests(
    programs: &std::collections::BTreeMap<String, serde_json::Value>,
    mut check: impl FnMut(&str, &str, String),
) {
    update_modules(|role, name, source| {
        let root;
        let text = if name == "OrderedSpec" {
            let mut notes = controller_notes("Direct.verify", programs);
            root = disclose(name, source, &mut notes);
            &root
        } else {
            source
        };
        check(role, name, format!("{:x}", Sha256::digest(text)));
    });
}

fn check_evidence(
    theorem: &str,
    receipt: &VerifySuccessReceipt,
    programs: &std::collections::BTreeMap<String, serde_json::Value>,
) {
    let audit = &receipt.audit;
    let assumptions = &receipt.assumptions;
    if matches!(theorem, "Ordered.verify" | "RelocVerify.verify") {
        for clause in [
            "page size at most 2^32 and fixed widths below 2^64.",
            "all keys in each collection are valid, including unused keys.",
            "distinct keys within each collection are physically disjoint.",
            "each key equals or is disjoint from every live page.",
        ] {
            let note = format!("Specification author assumes {clause}");
            assert!(assumptions.contains(&note), "{theorem} omitted {note}");
        }
    }
    if matches!(theorem, "RelocVerify.verify" | "Ordered.verify") {
        for name in ["RelocCalls", "RelocPages", "RelocProgramSpec"] {
            assert!(
                audit["sources"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|file| { file["module"] == name && file["role"] == "specification" }),
                "missing relocation contract {name}"
            );
        }
    }
    if theorem == "Ordered.verify" {
        let sources = audit["sources"].as_array().unwrap();
        update_digests(programs, |role, name, digest| {
            let mut entries = sources.iter().filter(|file| file["module"] == name);
            let Some(file) = entries.next() else {
                panic!("missing update {role} {name}");
            };
            assert!(entries.next().is_none(), "duplicate update module {name}");
            assert_eq!(file["role"], role, "update role changed for {name}");
            assert_eq!(file["sourceSha256"], digest, "update source changed for {name}");
        });
    }
    if matches!(theorem, "Direct.verify" | "Ordered.verify") {
        inventory::check_generated(audit, programs, theorem == "Ordered.verify");
        closure::check(receipt, theorem == "Ordered.verify");
        let mut expected = controller_notes(theorem, programs);
        for line in assumptions {
            if let Some(note) = line.strip_prefix("Specification author assumes ") {
                assert!(expected.remove(note), "unexpected or repeated contract {note}");
            }
        }
        assert!(expected.is_empty(), "missing controller contracts {expected:?}");
    }
}

// Build the disclosures independently of the retained report. Use
// the same inventory and service checks at publication and readback.
struct Scope {
    stem: &'static str,
    contracts: Vec<&'static str>,
    external: BTreeSet<&'static str>,
    types: BTreeSet<&'static str>,
}

impl Scope {
    fn of(theorem: &str) -> Self {
        const POINT: &str = "PointSpec and GuardSpec require a stable root, a consistent resolver \
        or reported fault, and byte leases pinned through the last owner. The codec, \
        comparison, reference, field and projection assumptions are in PointSpec.";
        const TABLE: &str = "TableRead.Law covers an open ReadOnlyTable and its cached tree \
        sharing the same transaction. The get argument uses reflexive Borrow. \
        The count and cache describe the same immutable rows as the point lookup. \
        TableRead.Edge.Law uses the same field, page and lifetime contracts for \
        the first and last key and value guards. TableRead.Owned.Law covers \
        moving a supplied transaction handle into a guard and reading through \
        its live page. TableApi.Law checks the additional value and control projections \
        against the pinned table MIR. The shared read-only bodies agree with both \
        native captures. Read-only receivers forward the stored hint, including \
        PageHint::Clean from a read transaction. Writers request PageHint::None. \
        The projected calls use the same root slot, transaction, iterator, cursor \
        and mutable path handles across calls. The two key layouts \
        use reflexive Borrow, exact range endpoints and the checked codec. A clone \
        keeps the page or transaction live through the final guard read. Storage, \
        allocation, moves, drops, cleanup and callbacks obey their logged contracts. \
        The path iterator consumes each parent once in reverse; successful edits \
        require the local reservations in the update contract. An error is not a \
        rollback guarantee. This is not an additional safety judgment.";
        const PROGRESS: &str = "Ordered.Calls includes the three TableRead laws \
        and TableApi.Law with their read, wrapper and endpoint runs. \
        TableProgress.Law adds finite progress for the remaining \
        projected controllers. A lawful total order and valid encoded keys are required; \
        comparison, codec and predicate callbacks return without unwinding. The \
        page store, locks, leases, drops and release queues obey their contracts \
        and terminate. A read may report a fault at the requested page. Insert \
        and remove stop at the first denied read of the selected path, release \
        each admitted ancestor and forward the error. An initially empty insert \
        also covers a failed leaf allocation. Successful writes require the \
        reserved local buffers, page grants and disjoint new \
        levels in the update and splice contracts. Descent consumes height; ascent \
        and sibling repair consume path frames. Higher roots consume live groups. \
        The collection constructor and decoder share the same value guard. \
        From its page, span and bytes the decoder supplies the inline count \
        and key spans or a valid member subtree. The proof assumes this decoding \
        matches the storage format. The first seek in a lazy subtree can fail. \
        Fixed traversals charge remaining rows and nested members. Buffered scans \
        consume indexes and parked snapshots retain their bytes. A settled mutable \
        step consumes one live row or reports a fault. RangeMut peeks and moves \
        return legal loans even on error; the last loan feeds both end flushes. \
        A parked batch has valid detached indexes. Each seek sees a well-formed \
        current root. A stale-key erase can succeed with or without an old guard. \
        A miss leaves the root and queued pages unchanged. Resolution drains the \
        returned queue after every attempt, including on error; a fault poisons the \
        range and stops the batch. Only success permits a single retry. \
        A failed retain scan retries cleanup on the returned cursor, not a new \
        one. Cursor cleanup uses the updated root and retired pages even on error. \
        For each conditional release after a splice the allocator appends the page \
        unless freed immediately. Drains and retain's merge consume the resulting \
        queue. In pop, the local free handle is shared through merge; its contents \
        are a storage contract, not an independently computed queue. A seek or \
        removal error is forwarded, not a derivation of a backend failure. \
        Consuming close passes the returned receiver to the implicit drop. \
        Primitive drops terminate and preserve the projected control and live \
        loans. Iterator finalization drains finite lists and may fail. No \
        exhaustion is implied under cursor reversal. \
        A terminal error does not imply rollback. InsertRun.Law, \
        InsertRun.Resume.Law and MutCursor.Law give the additional cursor \
        guarantees below. The table progress laws alone do not establish \
        map semantics for entry, cursor, predicate or multimap calls.";
        const MULTIMAP: &str = "TableProgress.Multi.Map.Law connects successful \
        public multimap projections to ordered key and member splits. The caller \
        supplies a valid snapshot, exact pair count and legal bounds. Tree calls \
        must implement the lookup, range and single-slot edits at those splits. \
        Accessors supply the stored entries and exact positions. Builders encode \
        their append stream. For conversion, the decoder reads Spec.image, \
        the member store realizes Spec.edit, and a leaf read supplies that \
        edit's image plus arbitrary padding with its used length. The outer \
        root bytes identify the returned member tree. NestedChanges takes \
        valid trees and search paths with rebuilt rows. It derives both \
        structural changes and follows the published member root and count \
        through the outer edit and scan. Sizing, tags, roots, \
        checksums, allocation, page copies and page enumeration follow the \
        format and storage contracts. \
        The proof assumes validated input sizes, matching u64 or byte-slice \
        codecs, sufficient space and live transaction and guard handles. It \
        checks the count writes, duplicate and removal flags, inline rebuilds, \
        representation changes and finite execution for each supplied plan. \
        It does not establish Arc internals, backend execution or rollback.";
        const GAP: &str = "InsertRun.Law assumes an ordered gap with compatible encoded keys. \
        Buffer front and back return the logical end pairs. The next_key mapper takes the \
        key from buffered_next or the opening successor. Inserted describes the logical \
        change on acceptance. InsertRun.Resume.Law uses the M2 splice inputs and \
        saved path. It models the choice of resume key and checks the point probes \
        on the resulting tree.";
        const CURSOR: &str = "MutCursor.Law checks the specialized public calls \
        using the pinned value projection in MutMir. The proof assumes valid loans \
        and moves, finite allocation, matching encodings, no unmodeled drops \
        and the listed finite data and storage services. It tracks both mutable \
        inputs and outputs. The wrappers latch failures from the inner \
        cursor. Rejecting an unordered key or failing the length check \
        with ValueTooLarge leaves the cursor usable. \
        A poison call prevents commit. Consuming close records the header loan \
        through its implicit destructor. Standalone drop checks the same header. \
        The mutable bounds use a valid tree with an accurate count. The projected \
        descent uses the scan resolver with the mutable cursor's page hint. \
        With no pending edits, the advance service follows move_to_adjacent_leaf \
        and entry_ref supplies both ranges from the scan entry projection. \
        Guard reads require a live lease on the old allocation. Decode both \
        guards from the returned fields and the leased store. Check copies \
        against the writer constructor, read through the captured value \
        methods and replay the drop actions on the same guards. Removal uses \
        key_data at that slot and pop_leaf_entry on that path. Successful plans \
        supply ownership and allocation grants. Drop completes a pending leaf \
        edit before the next cursor operation. A failed page mutation \
        provides no resulting map. \
        Opening a run copies the adjacent keys and uses extend_from_leaf_range \
        on the decoded local prefix in ascending order. A nonempty flush \
        supplies the rest of that leaf, the saved path and the exact addition \
        count to splice_insert_run. Installation requires a matching directory, \
        routes, separators and storage plan. Reseeking uses the new root. \
        A failed splice poisons the cursor and consumes the run. Insertions \
        reuse or reverse the run, compare with the current neighbors, update \
        the deque and flush at the byte limit. Each call uses the supplied \
        read decisions and allocation grants or errors. Removal grants include \
        the deletion and installation plans. Peeks preserve the logical gap. \
        They can copy a buffered pair, read the saved predecessor or seek to \
        the opening successor in a detached cursor with PageHint::None. A \
        detached read error leaves the original run for close or drop. \
        Moves and removals use the installed tree after applying the run. \
        Sessions compose finite public calls up to the first latched error. \
        Further peeks, moves, insertions and removals report PreviousIo. \
        Close and drop still run cleanup. After successful finalization \
        of a normal history, lookup at each key and the row count reflect \
        the edits in reply order. A read failure preserves that replay \
        on successful cleanup, with one possible extra row. If a flush at \
        the byte limit succeeds and its reseek fails, the tree includes \
        the insertion that reported the error. This describes the installed \
        tree and makes no promise that a later read or commit succeeds.";
        const MUTATOR: &str = "EntrySuccessSpec requires local reads, reservations and service \
        contracts on an isolated transaction. The verifier lists the individual clauses.";
        const EDIT: &str = "UpdateCheckSpec adds the wrapper and guard contracts, \
        exclusive writable pages, a coherent allocator, valid separators and release effects. \
        Check EntryNamesSpec for controller services and RouteCodeSpec for the adapter \
        callbacks, including deferred release, search and guard construction. Each \
        frame consumes the stated service replies. Page services must publish \
        the effects of each local callback as in EntrySuccessSpec. The builder \
        size bounds apply to the initial tree and are preserved across successful edits. \
        The release-list merge transfers releases without changing the tree. Temporary \
        readers see the same transaction and preserve the guard's cloned lease on close. \
        Preserve old snapshots and exclusive loans until drop. Observe a delayed deletion \
        after the single guard drop. Its byte trace uses EraseTrace.SingleLaw from the \
        separate leaf removal receipt. Machine traces require faithful register, root, \
        argument and payload observations. The block ABI must preserve live \
        values. Compare the transaction at the endpoints of statement prefixes \
        and passive calls. Worker transfers also require the publication count \
        to stay fixed across the preceding statements. This includes the final \
        block. The count at wrapper block entry must agree with the count at \
        the jump destination, passive call exit, child entry or return. Each \
        pop preserves it. Derive zero at public entry and the exact count of \
        issued requests at every reached public return, even for repeated \
        private images. Machine.Ready and Memory.Start require at most one \
        successor across ordinary steps and service replies, and none at a \
        successful return. Both finish decoders observe the same call steps. \
        Opaque page handles resolve to their live, leased images. FromReturn derives \
        the stack bounds for both interpreters on the abort target. Depth drops by \
        at most one per step and equals one at the successful return. \
        Table.Law derives the schedule from ownership and grants. \
        Table.Checked uses the finite check of that same operation to \
        derive the invocation, unique output and a ready table after every \
        release. It requires no local ABI proof. Compare the live image of a \
        pending guard with the entire held page, then read the value from the \
        handle. Recover the issued work, including its root choice. \
        The remaining table routes \
        use successful invocations and local contracts. They interpret pending \
        guard reads in the held private version. Ordinary calls \
        must publish their scheduled writes in the same transaction. Table.Run \
        and Table.ByService assume the full ordered subtree batch on descent. \
        Table.ByService permits \
        different replies to an unsupported external call. Its local ABI must \
        cover every permitted reply before selecting a run. Table.Readback \
        identifies the live bytes without a transaction read when no erase \
        is pending. Otherwise it identifies the writable handle, page, slot, \
        width and value span. It distinguishes agreement on the value from \
        agreement on the entire page. Table.GuardDrop ties the returned span \
        to the erased slot and replays the projected destructor. Read the \
        key and value from the held leaf at that slot. Check the exact page \
        after release. A guard without a pending erase follows the quiet path. \
        Table.Recursive reads the helper return slots before each pop. \
        Child results must reach their \
        callers unchanged, and local frame replay must account for the observed \
        publications. This derives the recursive reply and subtree batch. \
        The block check derives a replay from the observed block entries, \
        native return instructions and register zero reads. Each return group \
        must match the page writes of its local calls. \
        The physical check instead reads a version counter starting at zero on \
        descent. It checks each primitive operation against the previous private \
        version, the page number and the new image or retirement. It derives \
        the transition of each private state and the complete return groups. \
        Table.ByHistory requires local checks on every permitted reply \
        and reads private versions at worker transfers. Derive the subtree \
        batch from the frame observations. At each successful terminal state \
        identify the held version, publication count and result slot, even \
        if the local rules supply no slot reader. \
        Ordered.Edit.Native uses these same local rules. Pending edit tokens \
        must resolve in the held private version. Recover the exact history \
        prefix and the live old value. Ordered.Edit.Checked obtains the live \
        read from the finite check. Both routes use the original receiver's \
        header and the released store for length and point reads. Every M2 \
        decoding of that root gives the same tree and preserves both ordered \
        sides of the edited key. Ordered.Edit.Completes characterizes the \
        public return for a fixed handler. Require enabled machine steps \
        and terminating passive calls and recursive helpers below the \
        worker for progress. Derive completion of the forwarding calls \
        and worker. Every successful invocation supplies these conditions. \
        Table.ByVersions starts the worker at version zero. It requires that \
        worker transitions identify their private versions and that ordinary \
        calls honor each primitive root operation. It derives the matching \
        prefix and the version held by the public caller. The supplied history \
        can be longer because later writes may follow the public return. \
        On the versioned routes, track the worker result and root from entry. \
        Check new values after their stores and at the transfer destination. \
        Retained values agree across the transfer. A finisher can supply the root. \
        Derive both values at the empty return block from these earlier reads. \
        Check emptiness in the installed code and recover the same return \
        in the projected controller. \
        Decode the old guard in the live results and caller destinations. \
        Read the root from the original table address in live memory. \
        Check the table field offsets passed to the constructor and carried \
        by the helper. Read the typed arguments and encoded bytes from \
        the live operands of these calls. \
        Resolve the mutable page and compare its range to the inserted \
        bytes at both returns and when the public wrapper drops the loan. \
        Match the page number to the unique leaf write containing that row, \
        including the final drop of the writable page. \
        Read the release queue and vector from the same receiver. \
        Read all remaining wrapper arguments and replies from the frames. \
        Inspect delete_key inputs and replies and read the recursive return \
        slots in live memory. Decode both PartialBranch vectors using the \
        captured element layouts. Read the insertion worker's leaf pair, \
        child and key queues, allocator and tracker. Check the key and \
        both boundaries of the value at each mutable loan. Use the installed \
        view for local values and arguments on both update paths. \
        Accept the observed successor and header result as before. \
        The following observations let the installed interpreter derive \
        them instead. The installed route of the finite checker validates \
        the observations and the results against the same trace. \
        For a switch with distinct targets, match the projected scalar \
        to the live operand at the switch width. Derive wrapper and worker \
        jumps from the installed interpreter on the versioned routes. \
        Check the target of each successful worker assertion. A switch \
        whose arms all reach the default needs no value agreement. \
        Before each mutable child pops, check the saved call site (caller \
        ID, block and ordinary frame), return place and continuation. \
        Derive the stack depth, caller and continuation on resumption. \
        For a worker call, finisher or passive wrapper call, check the \
        site. Derive the resume block from the immediate reply or from the \
        saved caller and the child return link before the final pop. Derive \
        a drop's target from the installed destructor or the service that \
        consumes the owner. \
        For BtreeHeader::new during insertion, check the three input slots, \
        the call length and the copy back to the worker. Derive the header \
        from ten statements in the installed constructor. \
        Read the returned values and private state locally. \
        Require wrapper stores to expose the result before cleanup. Preserve \
        live values through the later transfers. Check each wrapper return block \
        in the capture for storage markers on unrelated locals only. \
        Table.BySlot reads local zero and extracts caller memory. Under Tree \
        Borrows the read and frame cleanup determine the surviving allocations. \
        The slot and memory must agree with the local block projection. A \
        successful invocation derives the terminal step at the public return. \
        On a hit, Table.ByRoot reads the finisher's arguments, block entries, \
        exit and root at entry and across the pop. Every step must supply \
        both event projections. Derive them from the same steps of the \
        installed view. Check each finisher call against its captured target, \
        operands and continuation. For builders, check capacities and \
        the returned lease in both frames, with matching live images. \
        The page protocol supplies builder contents and callback behavior. \
        Replay must match the visits and final cell. \
        Derive the edit from those arguments and the issued reservation. \
        Use the exact sibling and builder grants from the same descent. \
        Each replay partitions the writes uniquely between helper returns. \
        The optional group checks include the returning edge and require no writes \
        after the outermost return within that descent. The groups alone do not \
        identify the publishing instruction. The split and merge examples \
        separately check the full stack at each publication. \
        Each route derives which writes remain after each callback. Under the local ABI \
        contracts, every permitted guard release restores a ready table after \
        a successful return. \
        EditCheck checks the block ABI and the timing and contents of publications. \
        Its private versions must record the actual publications in call order, \
        and the transaction counters must identify those same versions.";
        const SCAN: &str = "ScanSpec requires legal encoded endpoints and stable leased pages, \
        including path frames. Resolution may report a storage error. Valid references, \
        moves and encodings, successful allocation including path growth, nonoverflowing \
        handle clones, no extra observable retag, free or drop effects, and the core and \
        alloc contracts of ScanBlockSpec are required. A replacement drop has exclusive \
        access at the original field address. Its effects depend on the handle and \
        store independently of the address of that field.";
        const MOVE: &str = "RelocPages.Grants requires valid, separate map and uncommitted-set \
        keys and stable live bytes. Every requested live source, including one skipped \
        under an unmapped ancestor, has an uncommitted destination of equal order and \
        correct extent, disjoint from all sources and other destinations. RelocCalls \
        assumes no concurrent changes, no savepoints or pending removals, a live \
        shared allocator and queue, available unpoisoned shard and queue locks, \
        sufficient stack and heap, successful I/O, valid allocation geometry and \
        representable offsets. Blocks do not alias. New blocks are fresh, exclusively \
        writable and have no stale cache entry. Debug assertions are off. An uncommitted \
        page may retire after its buffer's last use and before its immutable handle \
        drops. Queue and release effects follow the sequential contracts.";
        let (stem, captures, contracts): (_, &[Capture], &[_]) = match theorem {
            "Point.verify" => ("point", &[LOOKUP], &[POINT]),
            "Scan.verify" => ("range", &[LOOKUP, RANGE], &[POINT, SCAN]),
            "RelocVerify.verify" => ("relocate", &[RELOCATE], &[MOVE]),
            "Direct.verify" => ("mutator", &[], &[MUTATOR]),
            "Ordered.verify" => (
                "ordered",
                ORDERED_CAPTURES,
                &[POINT, TABLE, PROGRESS, MULTIMAP, GAP, CURSOR, MUTATOR, EDIT, SCAN, MOVE],
            ),
            _ => panic!("unrecognized redb theorem {theorem}"),
        };
        if matches!(theorem, "RelocVerify.verify" | "Ordered.verify") {
            assert!(contracts.contains(&MOVE));
        }
        let mut external: BTreeSet<_> =
            captures.iter().flat_map(|c| c.calls.iter().map(|&(_, name)| name)).collect();
        if matches!(theorem, "Direct.verify" | "Ordered.verify") {
            external.extend(super::mutator::SERVICES);
        }
        let types: BTreeSet<_> = captures
            .iter()
            .flat_map(|c| c.types.iter().copied())
            .filter(|name| !external.contains(name))
            .collect();
        Self { stem, contracts: contracts.to_vec(), external, types }
    }

    fn disclose(
        &self,
        programs: &std::collections::BTreeMap<String, serde_json::Value>,
    ) -> serde_json::Value {
        inventory::check_services(programs, &self.external);
        json!({
            "inputs": programs,
            "native_external_bodies": self.external,
            "declarations_for_types_only": self.types,
            "assumptions": self.contracts,
            "scope": "Functional properties of the stated MIR projections, assuming faithful \
                projection of calls, values and effects. Only the receipt's selected unit has \
                a safety judgment. Ordered reads and edits require a well-formed tree, a \
                representable count, lawful total comparison and compatible codecs. The \
                general encoding proof is symbolic. Relating another Key implementation \
                to that projection is a separate obligation."
        })
    }
}

fn controller_fields(
    modules: &BTreeSet<String>,
    audit: &serde_json::Value,
    capture_sha256: &str,
    model_manifest_sha256: &str,
) -> serde_json::Value {
    // moduleIdentities covers the specification. The replay source
    // list also binds the proofs, including EntryCheckVerify.
    let mut inputs = std::collections::BTreeMap::new();
    for file in audit["sources"].as_array().unwrap() {
        let name = file["module"].as_str().unwrap();
        if modules.contains(name) {
            let role = file["role"].as_str().unwrap();
            let hash = file["sourceSha256"].as_str().unwrap();
            assert!(inputs.insert(name, (role, hash)).is_none());
        }
    }
    assert_eq!(inputs.len(), modules.len());
    assert_eq!(inputs["EntryCheckVerify"].0, "proof");
    for module in ["EntryCheckSpec", "EntrySuccessSpec", "WordProgram", "ByteProgram"] {
        assert_eq!(inputs[module].0, "specification");
    }
    let hash = Sha256::digest(serde_json::to_vec(&inputs).unwrap());
    json!({
        "theorem": "Direct.verify",
        "composition": "Ordered.verify",
        "capture_sha256": capture_sha256,
        "model_manifest_sha256": model_manifest_sha256,
        "common_modules": inputs.len(),
        "common_sources_sha256": format!("{hash:x}"),
    })
}

fn ci_reports() -> Option<std::path::PathBuf> {
    // The shell and its shard planner treat an empty value as unset.
    std::env::var_os("ANNEAL_TEST_REDB_CI_REPORTS").filter(|path| !path.is_empty()).map(Into::into)
}

fn report(dir: &std::path::Path, stem: &str, digest: &str) {
    use std::io::Write;

    let path = dir.join(format!("{stem}.sha256"));
    fs::File::create_new(&path).unwrap().write_all(digest.as_bytes()).unwrap();
    eprintln!("{stem} digest {digest}");
}

fn write_report(stem: &str, suffix: &str, data: &[u8]) {
    let Some(dir) = std::env::var_os("ANNEAL_TEST_REDB_RECEIPTS") else { return };
    write_report_in(std::path::Path::new(&dir), stem, suffix, data);
}

fn write_report_in(dir: &std::path::Path, stem: &str, suffix: &str, data: &[u8]) {
    use std::io::Write;

    // Never let the other process observe a partially written report
    // or overwrite an earlier result in a reused directory.
    let path = dir.join(format!("{stem}.{suffix}.json"));
    let mut tmp = tempfile::NamedTempFile::new_in(dir).unwrap();
    tmp.write_all(data).unwrap();
    tmp.persist_noclobber(&path)
        .unwrap_or_else(|e| panic!("writing {} failed with {e}", path.display()));
}

// Lock the output directory only during publication. The two pinned
// runs may finish concurrently or in separate test processes. A peer
// that has published neither file can still be running.
fn publish(
    dir: &std::path::Path,
    stem: &str,
    receipt: &[u8],
    summary: &serde_json::Value,
    common: Option<&BTreeSet<String>>,
) -> Option<String> {
    let _lock = common.map(|_| {
        let file = fs::File::open(dir).unwrap();
        file.lock().unwrap();
        file
    });
    let contracts = serde_json::to_vec_pretty(summary).unwrap();
    let digest = common.map(|modules| validate_pair(dir, stem, receipt, summary, modules));
    for suffix in ["receipt", "contracts"] {
        let path = dir.join(format!("{stem}.{suffix}.json"));
        assert!(!path.try_exists().unwrap(), "refusing to overwrite {}", path.display());
    }
    write_report_in(dir, stem, "receipt", receipt);
    write_report_in(dir, stem, "contracts", &contracts);
    digest
}

// Check the incoming evidence in memory. A mismatch with a retained
// peer must leave both destination names available for a corrected run.
fn validate_pair(
    dir: &std::path::Path,
    stem: &str,
    receipt: &[u8],
    summary: &serde_json::Value,
    modules: &BTreeSet<String>,
) -> String {
    assert!(matches!(stem, "ordered" | "mutator"));
    let pair = std::sync::OnceLock::new();
    let inputs_digest = std::sync::OnceLock::new();
    for (name, theorem) in [("ordered", "Ordered.verify"), ("mutator", "Direct.verify")] {
        let saved_report;
        let saved_receipt;
        let (report, bytes) = if name == stem {
            (summary, receipt)
        } else {
            let path = dir.join(format!("{name}.contracts.json"));
            let bytes = match fs::read(&path) {
                Ok(bytes) => bytes,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    assert!(
                        !dir.join(format!("{name}.receipt.json")).try_exists().unwrap(),
                        "retained {name} summary missing"
                    );
                    continue;
                }
                Err(e) => panic!("reading {} failed with {e}", path.display()),
            };
            saved_report = serde_json::from_slice(&bytes).unwrap();
            let path = dir.join(format!("{name}.receipt.json"));
            saved_receipt = fs::read(&path).unwrap_or_else(|e| {
                panic!("reading retained receipt {} failed with {e}", path.display())
            });
            (&saved_report, saved_receipt.as_slice())
        };
        assert_eq!(report["theorem"], theorem);
        assert_eq!(report["redb_revision"], REVISION);
        assert_eq!(
            report["receipt_sha256"],
            format!("{:x}", Sha256::digest(bytes)),
            "retained {name} receipt changed"
        );
        let parsed = VerifyReceipt::from_json_slice(bytes).unwrap();
        let receipt = assert_verified_untainted(&parsed).unwrap();
        crate::common::check_claim(name, receipt, "selected_unit_verified", &[]);
        crate::common::check_profile_v2(name, receipt);
        let audit = &receipt.audit;
        assert_eq!(audit["sorryDeclarations"], json!([]));
        assert_eq!(audit["theorem"], theorem);
        let listed = &report["supplementary_programs"];
        let inputs = inventory::retained(audit, &listed["inputs"]);
        check_evidence(theorem, receipt, &inputs);
        assert_eq!(listed, &Scope::of(theorem).disclose(&inputs), "retained disclosures changed");
        let fields = controller_fields(
            modules,
            audit,
            &receipt.capture_sha256,
            &receipt.model_manifest_sha256,
        );
        assert_eq!(fields, report["controller"], "retained controller summary changed");
        for key in ["capture_sha256", "model_manifest_sha256", "common_sources_sha256"] {
            let digest = fields[key].as_str().unwrap();
            assert!(digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()));
        }
        // Compare capture metadata to the peer produced from a live
        // run. Its selection was checked against capture.json.
        let ambient: Vec<_> = receipt
            .assumptions
            .iter()
            .filter(|s| !s.starts_with("Specification author assumes "))
            .collect();
        let digest = Sha256::digest(
            serde_json::to_vec(&(
                &receipt.selected,
                &receipt.census,
                &receipt.sources,
                &receipt.configuration,
                &receipt.capture_binary_sha256,
                &receipt.correspondence_provenance,
                &receipt.toolchain_identity,
                ambient,
            ))
            .unwrap(),
        );
        assert_eq!(inputs_digest.get_or_init(|| digest), &digest, "different capture metadata");
        compare_controller(&pair, &fields);
        // The replay binds the Lean sources. Use the other invocation's
        // independent capture for metadata absent from those sources.
        let live = &summary["supplementary_programs"]["inputs"];
        for (module, item) in &inputs {
            if modules.contains(module) {
                assert_eq!(item, &live[module], "controller capture changed for {module}");
            } else {
                assert!(
                    name == "ordered"
                        && (PROJECTIONS.iter().any(|(n, _)| module == n)
                            || ORDERED_CAPTURES
                                .iter()
                                .any(|c| c.modules.contains(&module.as_str()))),
                    "unexpected generated input {module}"
                );
            }
        }
    }

    // Separate runners cannot read each other's retained reports. Bind
    // every operand of the three comparisons above, including the live
    // records for the shared supplementary captures. Each runner still
    // checks its own complete receipt before emitting this digest.
    let shared: std::collections::BTreeMap<_, _> = summary["supplementary_programs"]["inputs"]
        .as_object()
        .unwrap()
        .iter()
        .filter(|(name, _)| modules.contains(*name))
        .collect();
    let metadata = inputs_digest.get().unwrap().as_slice();
    let bytes = serde_json::to_vec(&(modules, pair.get().unwrap(), metadata, shared)).unwrap();
    format!("{:x}", Sha256::digest(bytes))
}

fn compare_controller(pair: &std::sync::OnceLock<serde_json::Value>, fields: &serde_json::Value) {
    assert_eq!(pair.get_or_init(|| fields.clone()), fields, "controller receipts disagree");
}

#[test]
fn ordered_disclosures_cover_each_specification() {
    let source = include_str!("ordered/OrderedSpec.lean");
    let mut notes = BTreeSet::new();
    let text = disclose("OrderedSpec", source, &mut notes);
    let (head, body) = text.split_once("\nprelude\n").unwrap();
    assert_eq!(body, source.split_once("\nprelude\n").unwrap().1);
    let lines: Vec<_> = head.lines().filter(|s| s.starts_with("-- anneal-assumes ")).collect();
    assert_eq!(lines.len(), notes.len());
    // The CLI reads the specification header, independently of the
    // supplementary contract summary checked below.
    for assumption in [
        "-- anneal-assumes multimap searches split ordered keys and members at the query.",
        "-- anneal-assumes builders encode appended pairs and report exact sizes.",
        "-- anneal-assumes tree edits realize their ordered splits behind live handles.",
        "-- anneal-assumes each retired subtree page is enumerated exactly once.",
        "-- anneal-assumes successful multimap edits fit validated sizes and counts.",
        "-- anneal-assumes pending edit tokens resolve in the held private version.",
        "-- anneal-assumes enabled steps for edit progress until the public return.",
        "-- anneal-assumes passive calls and nested worker helpers finish for progress.",
        "-- anneal-assumes the open read-only table shares its tree's transaction.",
        "-- anneal-assumes public get uses reflexive Borrow on u64 or byte slices.",
        "-- anneal-assumes mutable table loans preserve the root and cursor state.",
        "-- anneal-assumes faithful cursor values, tags, box addresses and moves.",
        "-- anneal-assumes finite allocations and no unmodeled drop effects.",
        "-- anneal-assumes removal guards drop before the next cursor operation.",
        "-- anneal-assumes reflexive Borrow, matching encodings and widths for edits.",
        "-- anneal-assumes the finite data and storage services in mutable traces.",
        "-- anneal-assumes cursor guard handles pin the old bytes through release.",
        "-- anneal-assumes detached reads use the scan resolver with PageHint::None.",
        "-- anneal-assumes removal grants meet the delete and install contracts.",
        "-- anneal-assumes poisoning a transaction prevents commit.",
        "-- anneal-assumes buffer front and back return the stored end pairs.",
        "-- anneal-assumes next_key maps buffered_next or uses the opening key.",
        "-- anneal-assumes typed range projection keeps loans, tags and vector contents.",
        "-- anneal-assumes table MIR keeps operands, field order and call identities.",
        "-- anneal-assumes wrapper references share live handles across service calls.",
        "-- anneal-assumes a table and its tree share the root slot and transaction.",
        "-- anneal-assumes guards retain the transaction and pin pages until release.",
        "-- anneal-assumes table callbacks, clones, drops and storage calls terminate.",
        "-- anneal-assumes successful loans, copies and releases have enough space.",
        "-- anneal-assumes the saved path iterator yields every frame once, leaf to root.",
        "-- anneal-assumes local free handles retain queued pages through the merge.",
        "-- anneal-assumes the allocator appends only pages not freed immediately.",
        "-- anneal-assumes primitive drops preserve projected control and live loans.",
        "-- anneal-assumes cursor cleanup merges pending frees before it returns.",
        "-- anneal-assumes the selected range and Borrow instances preserve keys.",
        "-- anneal-assumes comparisons and predicates return without unwinding.",
        "-- anneal-assumes a live box projects its pointee through the data pointer.",
        "-- anneal-assumes a mutable step consumes one live row or reports a fault.",
        "-- anneal-assumes decoding yields stored group bytes, counts and valid roots.",
        "-- anneal-assumes returned tree loans identify the current readable header.",
        "-- anneal-assumes parked batches retain key bytes and distinct indexes.",
        "-- anneal-assumes stale-key erase returns an optional old guard or a fault.",
        "-- anneal-assumes an erase returns root and retired pages; a miss keeps both.",
        "-- anneal-assumes reborrowed writes reach the following service transition.",
        "-- anneal-assumes page locks succeed and page iterators visit each item once.",
        "-- anneal-assumes codec, storage and primitive page grants terminate.",
        "-- anneal-assumes Table.Run and Table.ByService assume an ordered subtree batch.",
        "-- anneal-assumes Table.ByService allows replies only at unsupported calls.",
        "-- anneal-assumes Table.ByHistory requires local checks on all service replies.",
        "-- anneal-assumes Table.ByHistory reads private versions at worker transfers.",
        "-- anneal-assumes the local ABI covers every allowed reply of that service.",
        "-- anneal-assumes Machine.Ready and Memory.Start allow at most one successor.",
        "-- anneal-assumes Machine.Ready and Memory.Start forbid steps after return.",
        "-- anneal-assumes Table.Recursive reads all helper return slots before each pop.",
        "-- anneal-assumes child results pass to their callers without a change.",
        "-- anneal-assumes frame replay accounts for the observed page publications.",
        "-- anneal-assumes each helper follows the projected blocks and return slot.",
        "-- anneal-assumes each return group matches the page writes of its local calls.",
        "-- anneal-assumes physical checks use a counter starting at zero on descent.",
        "-- anneal-assumes the worker starts at version zero of the supplied history.",
        "-- anneal-assumes worker transitions identify their private versions.",
        "-- anneal-assumes worker entry exposes the initial root.",
        "-- anneal-assumes new results and roots match their stores or finisher reply.",
        "-- anneal-assumes unchanged results and roots agree across worker transfers.",
        "-- anneal-assumes writable handles resolve to page numbers and live images.",
        "-- anneal-assumes ABI clients read pending guards in the held private version.",
        "-- anneal-assumes child results enter the indicated wrapper destinations.",
        "-- anneal-assumes wrapper result stores expose their values before cleanup.",
        "-- anneal-assumes wrappers preserve the live reply and root after each call.",
        "-- anneal-assumes ordinary calls honor each primitive root operation.",
        "-- anneal-assumes each finisher step supplies both event projections.",
        "-- anneal-assumes finisher block entries and its final cell match local replay.",
        "-- anneal-assumes the exit slot and memory match the local block projection.",
        "-- anneal-assumes statement prefixes preserve private state and write count.",
        "-- anneal-assumes entering a mutable child preserves the private version.",
        "-- anneal-assumes wrapper counts agree at block and child entry and across pops.",
        "-- anneal-assumes branching wrappers expose the selector or successor.",
        "-- anneal-assumes worker switches expose the selector or successor.",
        "-- anneal-assumes worker calls expose the site and return link or successor.",
        "-- anneal-assumes insert exposes the header result or its inputs, span and copy.",
        "-- anneal-assumes passive calls expose the site and return link or successor.",
        "-- anneal-assumes child exit exposes the saved site and link or pop result.",
        "-- anneal-assumes wrapper jumps and passive calls preserve the write count.",
        "-- anneal-assumes passive calls start and end in the same private state.",
    ] {
        assert!(lines.contains(&assumption), "{assumption}");
    }
    for derived in [
        "-- anneal-assumes a reached worker return block has no statements.",
        "-- anneal-assumes wrapper return blocks only end storage for other locals.",
    ] {
        assert!(!lines.contains(&derived), "{derived}");
    }
    let scope = Scope::of("Ordered.verify");
    for &(_, name) in INSERT_RUN.calls {
        assert!(notes.contains(&format!("the insert run contract for {name}")));
    }
    // All fragments must occur in the edit contract itself. Report
    // the first one missing, even when a different contract mentions it.
    let edit = scope
        .contracts
        .iter()
        .find(|note| note.starts_with("UpdateCheckSpec "))
        .expect("missing edit contract");
    for fragment in [
        "FromReturn derives",
        "at most one per step",
        "one at the successful return",
        "Table.Law derives",
        "Table.Checked uses the finite check",
        "a ready table after every",
        "requires no local ABI proof",
        "endpoints of statement prefixes",
        "publication count to stay fixed across the preceding statements",
        "count at wrapper block entry",
        "issued requests at every reached public return",
        "must publish their scheduled writes",
        "Table.Run and Table.ByService assume the full ordered subtree batch",
        "Machine.Ready and Memory.Start require at most one",
        "Table.ByService permits different replies",
        "Table.ByHistory requires local checks on every permitted reply",
        "reads private versions at worker transfers",
        "if the local rules supply no slot reader",
        "Ordered.Edit.Native uses these same local rules",
        "Ordered.Edit.Checked obtains the live read from the finite check",
        "preserves both ordered sides of the edited key",
        "Ordered.Edit.Completes characterizes the public return for a fixed handler",
        "terminating passive calls and recursive helpers below the worker",
        "cover every permitted reply before selecting a run",
        "Table.Readback identifies the live bytes",
        "agreement on the entire page",
        "Table.GuardDrop ties the returned span to the erased slot",
        "replays the projected destructor",
        "key and value from the held leaf at that slot",
        "Table.Recursive reads the helper return slots before each pop",
        "local frame replay must account for the observed publications",
        "derives the recursive reply and subtree batch",
        "derives a replay from the observed block entries",
        "native return instructions and register zero reads",
        "must match the page writes of its local calls",
        "counter starting at zero on descent",
        "page number and the new image or retirement",
        "transition of each private state",
        "starts the worker at version zero",
        "worker transitions identify their private versions",
        "ordinary calls honor each primitive root operation",
        "version held by the public caller",
        "later writes may follow",
        "Check new values after their stores",
        "empty return block from these earlier reads",
        "old guard in the live results",
        "original table address in live memory",
        "table field offsets",
        "live operands of these calls",
        "compare its range to the inserted",
        "public wrapper drops the loan",
        "unique leaf write containing that row",
        "final drop of the writable page",
        "pending guard with the entire held page",
        "guard reads in the held private version",
        "issued work, including its root choice",
        "release queue and vector",
        "remaining wrapper arguments",
        "delete_key inputs and replies",
        "both PartialBranch vectors",
        "child and key queues",
        "boundaries of the value",
        "installed view for local values",
        "result before cleanup",
        "Check emptiness in the installed code",
        "Check each wrapper return block",
        "Accept the observed successor and header result as before",
        "live operand at the switch width",
        "Derive wrapper and worker jumps",
        "target of each successful worker assertion",
        "from the immediate reply",
        "child return link before the final pop",
        "service that consumes the owner",
        "three input slots, the call length",
        "ten statements in the installed constructor",
        "finisher or passive wrapper call",
        "check the saved call site",
        "caller ID, block and ordinary frame",
        "return place and continuation",
        "reads local zero and extracts caller memory",
        "agree with the local block projection",
        "derives the terminal step",
        "Table.ByRoot reads the finisher's arguments",
        "both event projections",
        "same steps of the",
        "finisher call against its captured target",
        "returned lease in both frames",
        "builder contents and callback behavior",
        "exact sibling and builder grants",
        "partitions the writes uniquely between helper returns",
        "groups alone do not identify the publishing instruction",
        "separately check the full stack at each publication",
        "include the returning edge",
        "no writes after the outermost return",
        "derives which writes remain",
        "restores a ready table",
    ] {
        assert!(edit.contains(fragment), "missing edit disclosure {fragment:?}");
    }
    for spec in [
        source,
        include_str!("point/PointSpec.lean"),
        include_str!("update/UpdateCheckSpec.lean"),
        include_str!("cursor/ScanSpec.lean"),
        include_str!("relocate/RelocSpec.lean"),
    ] {
        for line in spec.lines().filter(|s| s.starts_with("-- anneal-assumes ")) {
            assert!(lines.contains(&line), "{line}");
        }
    }
}

fn retained_controller(dir: &std::path::Path, ordered: bool, sources: &str) -> String {
    let (stem, theorem) =
        if ordered { ("ordered", "Ordered.verify") } else { ("mutator", "Direct.verify") };
    let modules: BTreeSet<_> = [
        "EntryCheckVerify",
        "EntryCheckSpec",
        "EntrySuccessSpec",
        "WordProgram",
        "ByteProgram",
        "FlowMir",
        "FillMir",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let scope = Scope::of(theorem);
    let shared = Scope::of("Direct.verify");
    let mut programs = std::collections::BTreeMap::new();
    let mut add = |name: &str, origin: &str, names: Vec<&str>| {
        let external: serde_json::Map<_, _> =
            names.iter().enumerate().map(|(i, path)| (i.to_string(), json!(path))).collect();
        programs.insert(
            name.to_owned(),
            json!({
                "origin": origin, "rustc": "compiler", "target": "target",
                "profile": if name.ends_with("Mir") {
                    "experimental-tree-borrows"
                } else { "v2" },
                "lean_sha256":sources.repeat(64), "external_bodies":external,
            }),
        );
    };
    for name in ["WordProgram", "ByteProgram"] {
        add(name, "redb", shared.external.iter().copied().collect());
    }
    for name in ["FlowMir", "FillMir"] {
        add(name, "redb_packing", vec!["adapter"]);
    }
    let mut sources_in_receipt = modules.clone();
    if ordered {
        for capture in ORDERED_CAPTURES {
            let mut stubs: Vec<_> = capture
                .calls
                .iter()
                .map(|&(_, path)| path)
                .chain(capture.types.iter().copied())
                .collect();
            stubs.sort_unstable();
            let external: serde_json::Map<_, _> =
                capture.calls.iter().map(|&(i, path)| (i.to_string(), json!(path))).collect();
            let roots = inventory::selected(capture);
            for module in capture.modules {
                sources_in_receipt.insert(module.to_owned());
                programs.insert(
                    module.to_owned(),
                    json!({
                        "origin": "redb", "rustc": "compiler", "target": "target",
                        "profile": if module.ends_with("Mir") {
                            "experimental-tree-borrows"
                        } else { "v2" },
                        "selected": roots, "bodies": capture.bodies,
                        "external_bodies": external, "stub_declarations": stubs,
                        "lean_sha256": sources.repeat(64),
                    }),
                );
            }
        }
        for (name, digest) in PROJECTIONS {
            sources_in_receipt.insert(name.to_owned());
            programs.insert(name.to_owned(), json!({"lean_sha256":digest}));
        }
    }
    let identities: serde_json::Map<_, _> = programs
        .iter()
        .map(|(name, item)| (name.clone(), json!({"sourceSha256": item["lean_sha256"]})))
        .collect();
    let mut files: Vec<_> = sources_in_receipt
        .iter()
        .map(|module| {
            json!({
                "module": module,
                "role": if module == "EntryCheckVerify" { "proof" } else { "specification" },
                "sourceSha256": if let Some(id) = identities.get(module) {
                    id["sourceSha256"].clone()
                } else {
                    json!(sources.repeat(64))
                },
            })
        })
        .collect();
    if ordered {
        update_digests(&programs, |role, name, digest| {
            files.push(json!({
                "module": name, "role": role, "sourceSha256": digest,
            }));
        });
    }
    let declarations: Vec<_> = closure::required(ordered)
        .map(|(module, name)| json!({"module": module, "name": name}))
        .collect();
    let capture = "a".repeat(64);
    let manifest = "b".repeat(64);
    let request = "e".repeat(64);
    let spec = "f".repeat(64);
    let audit = json!({
        "theorem": theorem,
        "moduleIdentities": identities,
        "sources": files,
        "sorryDeclarations": [],
        "canonicalRoot": "Trusted.MirSemantics.UnitTheoremV2",
        "specification": if ordered { "Ordered.specs" } else { "Direct.specs" },
        "specificationClosure": declarations,
        "subject": "Captured.program",
        "exactType": true, "replay": true, "axioms": ["propext"],
        "bindings": {
            "captureSha256": capture, "modelManifestSha256": manifest,
            "requestSha256": request, "specificationManifestSha256": spec,
        },
    });
    let programs = inventory::retained(&audit, &json!(programs));
    let mut assumptions: Vec<_> = controller_notes(theorem, &programs)
        .iter()
        .map(|note| format!("Specification author assumes {note}"))
        .collect();
    assumptions.push(format!(
        "{} {}",
        crate::common::PROFILE_V2_LABEL,
        crate::common::PROFILE_V2_MARKERS.join(" ")
    ));
    let receipt = serde_json::to_vec(&json!({
        "schema_version": 3, "experimental": true, "candidate_features": [],
        "status": "selected_unit_verified", "taint_reasons": [],
        "assumptions": assumptions, "deferred": [], "audit": audit,
        "capture_sha256": capture, "capture_binary_sha256": "1".repeat(64),
        "model_manifest_sha256": manifest, "request_sha256": request,
        "specification_manifest_sha256": spec,
        "toolchain_identity": {}, "correspondence_provenance": {"applicable": false},
        "scope": {"kind":"selected_unit", "roots":[closure::ROOT]},
        "selected": [{"body_index": 0, "def_id": 1, "path":closure::ROOT}],
        "census": [{
            "def_id": 1, "path": closure::ROOT, "kind": "AssocFn",
            "has_body": true, "required": true, "selected": true,
        }],
        "sources": [], "configuration": {},
        "timing_ms": {"capture": 0, "proof_and_audit": 0, "total": 0},
    }))
    .unwrap();
    let data = json!({
        "redb_revision": REVISION,
        "theorem": theorem,
        "receipt_sha256": format!("{:x}", Sha256::digest(&receipt)),
        "controller": controller_fields(&modules, &audit, &capture, &manifest),
        "supplementary_programs": scope.disclose(&programs),
    });
    publish(dir, stem, &receipt, &data, Some(&modules)).unwrap()
}

#[test]
fn independent_controller_digests_detect_a_changed_source() {
    let run = |ordered, sources| {
        let dir = tempfile::tempdir().unwrap();
        retained_controller(dir.path(), ordered, sources)
    };
    let direct = run(false, "c");
    assert_eq!(direct, run(true, "c"));
    assert_ne!(direct, run(true, "d"));
}

#[test]
fn retained_controller_pair_matches_in_either_order() {
    for first in [true, false] {
        let dir = tempfile::TempDir::new().unwrap();
        retained_controller(dir.path(), first, "c");
        retained_controller(dir.path(), !first, "c");
    }
}

#[test]
fn retained_controller_pair_allows_retry_after_disagreement() {
    for (first, second) in [(true, "mutator"), (false, "ordered")] {
        let dir = tempfile::TempDir::new().unwrap();
        retained_controller(dir.path(), first, "c");
        let attempt = std::panic::catch_unwind(|| retained_controller(dir.path(), !first, "d"));
        assert!(attempt.is_err());
        for suffix in ["receipt", "contracts"] {
            assert!(!dir.path().join(format!("{second}.{suffix}.json")).try_exists().unwrap());
        }
        retained_controller(dir.path(), !first, "c");
    }
}

#[test]
fn retained_controller_pair_keeps_existing_summary() {
    let dir = tempfile::TempDir::new().unwrap();
    let path = dir.path().join("ordered.contracts.json");
    fs::write(&path, b"previous").unwrap();
    assert!(std::panic::catch_unwind(|| retained_controller(dir.path(), true, "c")).is_err());
    assert_eq!(fs::read(path).unwrap(), b"previous");
    assert!(!dir.path().join("ordered.receipt.json").try_exists().unwrap());
}

#[test]
#[should_panic(expected = "retained ordered summary missing")]
fn retained_controller_pair_rejects_missing_summary() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), true, "c");
    fs::remove_file(dir.path().join("ordered.contracts.json")).unwrap();
    retained_controller(dir.path(), false, "c");
}

#[test]
#[should_panic(expected = "unlisted capture WordProgram")]
fn retained_controller_pair_requires_all_programs() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), false, "c");
    let path = dir.path().join("mutator.contracts.json");
    let mut report: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    report["supplementary_programs"]["inputs"].as_object_mut().unwrap().remove("WordProgram");
    fs::write(path, serde_json::to_vec(&report).unwrap()).unwrap();
    retained_controller(dir.path(), true, "c");
}

#[test]
#[should_panic(expected = "retained disclosures changed")]
fn retained_controller_pair_requires_contracts() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), true, "c");
    let path = dir.path().join("ordered.contracts.json");
    let mut report: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    report["supplementary_programs"]["assumptions"] = json!([]);
    fs::write(path, serde_json::to_vec(&report).unwrap()).unwrap();
    retained_controller(dir.path(), false, "c");
}

#[test]
#[should_panic(expected = "controller capture changed for WordProgram")]
fn retained_controller_pair_checks_shared_capture_metadata() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), true, "c");
    let path = dir.path().join("ordered.contracts.json");
    let mut report: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    report["supplementary_programs"]["inputs"]["WordProgram"]["profile"] =
        json!("experimental-tree-borrows");
    fs::write(path, serde_json::to_vec(&report).unwrap()).unwrap();
    retained_controller(dir.path(), false, "c");
}

// Simulate an older matching pair of files, with an intact receipt
// digest but incomplete evidence for the current specification.
fn revise_ordered_receipt(edit: impl FnOnce(&mut serde_json::Value)) {
    revise_receipt(true, edit);
}

fn revise_receipt(ordered: bool, edit: impl FnOnce(&mut serde_json::Value)) {
    revise_pair(ordered, |receipt, _| edit(receipt));
}

fn revise_pair(ordered: bool, edit: impl FnOnce(&mut serde_json::Value, &mut serde_json::Value)) {
    let dir = tempfile::TempDir::new().unwrap();
    let stem = if ordered { "ordered" } else { "mutator" };
    retained_controller(dir.path(), ordered, "c");
    let path = dir.path().join(format!("{stem}.receipt.json"));
    let mut receipt: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let summary = dir.path().join(format!("{stem}.contracts.json"));
    let mut report: serde_json::Value =
        serde_json::from_slice(&fs::read(&summary).unwrap()).unwrap();
    edit(&mut receipt, &mut report["supplementary_programs"]["inputs"]);
    let bytes = serde_json::to_vec(&receipt).unwrap();
    fs::write(path, &bytes).unwrap();
    report["receipt_sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
    fs::write(summary, serde_json::to_vec(&report).unwrap()).unwrap();
    retained_controller(dir.path(), !ordered, "c");
}

#[test]
#[should_panic(expected = "retained disclosures changed")]
fn retained_progress_rejects_a_missing_call() {
    revise_pair(true, |_, inputs| {
        let calls = inputs["TableApiMir"]["progress_claims"].as_object_mut().unwrap();
        let removed = calls.remove("writeInsert").unwrap();
        assert_eq!(removed["progress"], "TableProgress.Mutations");
    });
}

#[test]
#[should_panic(expected = "retained disclosures changed")]
fn retained_progress_rejects_session_as_extraction_result() {
    revise_pair(true, |_, inputs| {
        let call = &mut inputs["TableApiMir"]["progress_claims"]["extract"];
        assert_eq!(call["result"], "TableProgress.Filter.Open");
        assert_eq!(call["progress"], "TableProgress.Park.Extraction");
        call["result"] = json!("TableProgress.Filter.Session");
    });
}

#[test]
#[should_panic(expected = "retained disclosures changed")]
fn retained_progress_rejects_inner_seek_as_public_result() {
    revise_pair(true, |_, inputs| {
        let call = &mut inputs["TableApiMir"]["progress_claims"]["makeCursor"];
        assert_eq!(call["result"], "TableApi.BoundLaw");
        call["result"] = json!("TableApi.Positioned");
    });
}

#[test]
fn retained_progress_covers_the_actual_call_domains() {
    let scope = Scope::of("Ordered.verify");
    let progress = scope
        .contracts
        .iter()
        .find(|s| s.starts_with("Ordered.Calls "))
        .expect("missing progress contract");
    for fragment in [
        "TableApi.Law",
        "TableProgress.Law",
        "InsertRun.Law",
        "InsertRun.Resume.Law",
        "MutCursor.Law",
        "comparison, codec and predicate callbacks",
        "fault",
        "reserved",
        "height",
        "remaining",
        "first denied read",
        "failed leaf allocation",
        "cursor reversal",
        "collection constructor",
        "updated root and retired pages",
        "parked",
        "with or without an old guard",
        "drains the returned queue after every attempt",
        "a fault poisons the range",
        "finalization",
        "implicit drop",
        "local free handle",
        "conditional release",
        "decoder supplies",
        "share the same value guard",
    ] {
        assert!(progress.contains(fragment), "missing progress disclosure: {fragment}");
    }
}

fn omit_program(name: &str) {
    revise_pair(true, |receipt, inputs| {
        inputs.as_object_mut().unwrap().remove(name).unwrap();
        let audit = &mut receipt["audit"];
        audit["moduleIdentities"].as_object_mut().unwrap().remove(name).unwrap();
        audit["sources"].as_array_mut().unwrap().retain(|s| s["module"] != name);
    });
}

#[test]
fn ordered_inputs_leave_transaction_controllers_free() {
    // The joint replay imports the transaction cursor and table
    // controllers alongside the ordered captures and projections.
    let check = |name: &str| {
        assert!(!matches!(name, "GapMir" | "TableMir"), "{name} belongs to redb_transactions");
    };
    for name in ORDERED_CAPTURES.iter().flat_map(|capture| capture.modules) {
        check(name);
    }
    for (name, _) in PROJECTIONS {
        check(name);
    }
    update_modules(|_, name, _| check(name));
}

#[test]
#[should_panic(expected = "missing generated input TableApiMir")]
fn retained_ordered_pair_requires_table_projection() {
    omit_program("TableApiMir");
}

#[test]
#[should_panic(expected = "changed projection TableApiMir")]
fn retained_ordered_pair_checks_table_operands() {
    replace_generated("TableApiMir", true);
}

#[test]
#[should_panic(expected = "missing generated input ScanMir")]
fn retained_pair_requires_scan_even_when_both_files_omit_it() {
    omit_program("ScanMir");
}

#[test]
#[should_panic(expected = "missing generated input MutMir")]
fn retained_pair_requires_mutable_cursor_even_when_both_files_omit_it() {
    omit_program("MutMir");
}

#[test]
#[should_panic(expected = "missing generated input RelocInput")]
fn retained_pair_requires_relocation_even_when_both_files_omit_it() {
    omit_program("RelocInput");
}

#[test]
#[should_panic(expected = "missing generated input PublicSeq")]
fn retained_pair_requires_ordinary_table_capture() {
    omit_program("PublicSeq");
}

#[test]
#[should_panic(expected = "missing generated input GetSeq")]
fn retained_pair_requires_both_profiles_even_with_the_same_services() {
    omit_program("GetSeq");
}

fn replace_generated(name: &str, identity: bool) {
    revise_pair(true, |receipt, inputs| {
        let digest = json!("0".repeat(64));
        inputs[name]["lean_sha256"] = digest.clone();
        let audit = &mut receipt["audit"];
        if identity {
            audit["moduleIdentities"][name]["sourceSha256"] = digest.clone();
        }
        let files = audit["sources"].as_array_mut().unwrap();
        let entry = files.iter_mut().find(|s| s["module"] == name).unwrap();
        entry["sourceSha256"] = digest;
    });
}

#[test]
#[should_panic(expected = "changed projection ScanMir")]
fn retained_pair_checks_the_scan_pin() {
    replace_generated("ScanMir", true);
}

#[test]
#[should_panic(expected = "changed projection MutMir")]
fn retained_pair_checks_the_mutable_cursor_pin() {
    replace_generated("MutMir", true);
}

#[test]
#[should_panic(expected = "retained disclosures changed")]
fn retained_pair_checks_mutable_cursor_method_claims() {
    revise_pair(true, |_, inputs| {
        let path = "table::CursorMut::<'a, K, V>::peek_prev";
        inputs["MutMir"]["methods"][path]["progress"] = json!("MutCursor.Inserting");
    });
}

#[test]
#[should_panic(expected = "changed projection RelocInput")]
fn retained_pair_checks_the_relocation_pin() {
    replace_generated("RelocInput", true);
}

#[test]
#[should_panic(expected = "changed module identity for RangeSeq")]
fn retained_pair_checks_generated_module_identity() {
    replace_generated("RangeSeq", false);
}

#[test]
#[should_panic(expected = "duplicate generated input WriteMir")]
fn retained_pair_rejects_a_second_role_for_the_same_capture() {
    revise_ordered_receipt(|r| {
        let files = r["audit"]["sources"].as_array_mut().unwrap();
        let mut extra = files.iter().find(|s| s["module"] == "WriteMir").unwrap().clone();
        extra["role"] = json!("proof");
        files.push(extra);
    });
}

#[test]
#[should_panic(expected = "changed services for GetSeq")]
fn retained_pair_checks_service_indices_before_taking_the_union() {
    revise_pair(true, |_, inputs| {
        let calls = &mut inputs["GetSeq"]["external_bodies"];
        let old = calls["12"].clone();
        calls["12"] = calls["15"].clone();
        calls["15"] = old;
    });
}

#[test]
#[should_panic(expected = "changed profile for MoveMir")]
fn retained_pair_rejects_a_repeated_profile() {
    revise_pair(true, |_, inputs| inputs["MoveMir"]["profile"] = json!("v2"));
}

#[test]
#[should_panic(expected = "changed services for InsertRunMir")]
fn retained_pair_rejects_swapped_buffer_ends() {
    revise_pair(true, |_, inputs| {
        for module in INSERT_RUN.modules {
            inputs[module]["external_bodies"]["4"] = json!(INSERT_RUN.calls[1].1);
            inputs[module]["external_bodies"]["5"] = json!(INSERT_RUN.calls[0].1);
        }
    });
}

#[test]
#[should_panic(expected = "unexpected selected roots for PublicMir")]
fn retained_pair_requires_both_owned_guard_decoders() {
    revise_pair(true, |_, inputs| {
        for module in TABLE_READS.modules {
            let selected = inputs[module]["selected"].as_array_mut().unwrap();
            selected.retain(|s| s != "table::OwnedAccessGuard::<&[u8]>::value");
            assert_eq!(selected.len(), TABLE_READS.roots - 1);
        }
    });
}

#[test]
#[should_panic(expected = "unexpected selected roots for PublicMir")]
fn retained_pair_requires_the_default_is_empty_in_both_profiles() {
    revise_pair(true, |_, inputs| {
        for module in TABLE_READS.modules {
            let selected = inputs[module]["selected"].as_array_mut().unwrap();
            selected.retain(|s| !s.as_str().unwrap().ends_with("::is_empty"));
            assert_eq!(selected.len(), TABLE_READS.roots - 2);
        }
    });
}

#[test]
#[should_panic(expected = "different roots for RangeMir")]
fn retained_pair_checks_the_range_selection() {
    revise_pair(true, |_, inputs| inputs["RangeSeq"]["selected"][0] = json!("changed"));
}

#[test]
#[should_panic(expected = "unexpected selected roots for RangeMir")]
fn retained_pair_rejects_the_same_wrong_root_in_both_profiles() {
    revise_pair(true, |_, inputs| {
        for module in ["RangeMir", "RangeSeq"] {
            let selected = inputs[module]["selected"].as_array_mut().unwrap();
            selected[0] = json!(
                "<core::ops::range::Range<u64> as core::iter::traits::iterator::Iterator>::next"
            );
            assert!(selected.iter().map(|s| s.as_str().unwrap()).is_sorted_by(|a, b| a < b));
        }
    });
}

#[test]
#[should_panic(expected = "changed stubs for WriteSeq")]
fn retained_pair_checks_each_stub_list() {
    revise_pair(true, |_, inputs| inputs["WriteSeq"]["stub_declarations"] = json!([]));
}

#[test]
#[should_panic(expected = "unexpected generated input OtherSeq")]
fn retained_pair_rejects_a_program_outside_the_selection() {
    revise_pair(true, |receipt, inputs| {
        inputs["OtherSeq"] = inputs["GetSeq"].clone();
        let audit = &mut receipt["audit"];
        audit["moduleIdentities"]["OtherSeq"] = audit["moduleIdentities"]["GetSeq"].clone();
        let files = audit["sources"].as_array_mut().unwrap();
        let mut extra = files.iter().find(|s| s["module"] == "GetSeq").unwrap().clone();
        extra["module"] = json!("OtherSeq");
        files.push(extra);
    });
}

#[test]
#[should_panic(expected = "missing ByteMir declaration ByteMir.tbProgramMeta")]
fn retained_mutator_pair_requires_separator_metadata() {
    revise_receipt(false, |receipt| {
        let declarations = receipt["audit"]["specificationClosure"].as_array_mut().unwrap();
        declarations.retain(|entry| entry["name"] != "ByteMir.tbProgramMeta");
    });
}

#[test]
#[should_panic(expected = "Ordered.specs")]
fn retained_ordered_pair_requires_correct_specification() {
    revise_ordered_receipt(|receipt| receipt["audit"]["specification"] = json!("Direct.specs"));
}

#[test]
#[should_panic(expected = "Trusted.MirSemantics.UnitTheoremV2")]
fn retained_mutator_pair_requires_unit_theorem() {
    revise_receipt(false, |receipt| receipt["audit"]["canonicalRoot"] = json!("another"));
}

#[test]
#[should_panic(expected = "Captured.program")]
fn retained_mutator_pair_requires_captured_subject() {
    revise_receipt(false, |r| r["audit"]["subject"] = json!("Other.program"));
}

#[test]
#[should_panic(expected = "expected audit.replay == true")]
fn retained_ordered_pair_requires_replay() {
    revise_ordered_receipt(|r| r["audit"]["replay"] = json!(false));
}

#[test]
#[should_panic(expected = "missing Profile v2 assumption")]
fn retained_mutator_pair_requires_semantics() {
    revise_receipt(false, |r| {
        r["assumptions"]
            .as_array_mut()
            .unwrap()
            .retain(|a| !a.as_str().unwrap().starts_with("experimental Profile v2"));
    });
}

#[test]
#[should_panic(expected = "inconsistent audit binding specificationManifestSha256")]
fn retained_ordered_pair_checks_specification_binding() {
    revise_ordered_receipt(|r| r["specification_manifest_sha256"] = json!("0".repeat(64)));
}

#[test]
#[should_panic(expected = "different capture metadata")]
fn retained_ordered_pair_checks_selected_definition() {
    revise_ordered_receipt(|r| r["selected"][0]["def_id"] = json!(2));
}

#[test]
#[should_panic(expected = "different capture metadata")]
fn retained_mutator_pair_checks_census() {
    revise_receipt(false, |r| r["census"][0]["path"] = json!("other"));
}

#[test]
#[should_panic(expected = "missing relocation contract RelocPages")]
fn retained_controller_pair_checks_relocation_sources() {
    revise_ordered_receipt(|receipt| {
        receipt["audit"]["sources"].as_array_mut().unwrap().retain(|s| s["module"] != "RelocPages");
    });
}

// The auditor rejects statement constants named after a proof module.
// Check simple namespace declarations in both local and inherited
// sources before elaboration. The auditor checks the exported terms.
pub(crate) fn check_update_names<'a>(extra: impl IntoIterator<Item = &'a str>) {
    let mut proofs = BTreeSet::new();
    let mut specs: Vec<&'a str> = Vec::new();
    update_modules(|role, module, source| match role {
        "proof" => {
            proofs.insert(module);
        }
        "specification" => specs.push(source),
        other => panic!("unexpected update role {other}"),
    });
    assert!(!specs.is_empty() && !proofs.is_empty());
    for source in specs.into_iter().chain(extra) {
        for line in source.lines() {
            if let Some(path) = line.trim().strip_prefix("namespace ") {
                let name = path.split(['.', ' ']).next().unwrap();
                assert!(
                    !proofs.contains(name),
                    "update proof module shadows specification namespace {name}"
                );
            }
        }
    }
}

#[test]
fn update_proof_names_leave_spec_namespaces_free() {
    let sources = crate::core_contracts::packing_input_specs();
    assert!(sources.iter().any(|(name, _)| *name == "PlanQuerySpec"));
    assert!(!sources.iter().any(|(name, _)| *name == "AssemblySpec"));
    check_update_names(sources.into_iter().map(|(_, source)| source));
}

#[test]
#[should_panic(expected = "update proof module shadows specification namespace EditController")]
fn check_inherited_namespace_before_verification() {
    check_update_names(["namespace EditController.Detail\nend EditController.Detail"]);
}

#[test]
#[should_panic(expected = "missing update proof TypedRange")]
fn retained_controller_pair_requires_mapper_proof() {
    revise_ordered_receipt(|receipt| {
        receipt["audit"]["sources"].as_array_mut().unwrap().retain(|s| s["module"] != "TypedRange");
    });
}

#[test]
#[should_panic(expected = "update role changed for TypedRangeSpec")]
fn retained_controller_pair_checks_mapper_spec_role() {
    revise_ordered_receipt(|receipt| {
        let files = receipt["audit"]["sources"].as_array_mut().unwrap();
        let spec = files.iter_mut().find(|s| s["module"] == "TypedRangeSpec").unwrap();
        spec["role"] = json!("proof");
    });
}

#[test]
#[should_panic(expected = "duplicate update module TypedRange")]
fn retained_controller_pair_rejects_duplicate_mapper_proof() {
    revise_ordered_receipt(|receipt| {
        let files = receipt["audit"]["sources"].as_array_mut().unwrap();
        let proof = files.iter().find(|s| s["module"] == "TypedRange").unwrap().clone();
        files.push(proof);
    });
}

// Keep these expectations independent of the verifier's lists. Each
// case edits a staged receipt and checks the expected diagnostic.
// Generate separate tests so a failure names the individual case.
macro_rules! receipt_rejections {
    ($change:ident; $($test:ident($input:literal) => $diagnostic:literal;)+) => {
        $(
            #[test]
            #[should_panic(expected = $diagnostic)]
            fn $test() {
                $change($input);
            }
        )+
    };
}

fn revise_source(module: &str) {
    revise_ordered_receipt(|receipt| {
        let files = receipt["audit"]["sources"].as_array_mut().unwrap();
        let file = files.iter_mut().find(|s| s["module"] == module).unwrap();
        file["sourceSha256"] = json!("0".repeat(64));
    });
}

receipt_rejections! {
    revise_source;
    retained_controller_pair_checks_mapper_spec_digest("TypedRangeSpec") =>
        "update source changed for TypedRangeSpec";
    retained_controller_pair_checks_mapper_proof_digest("TypedRange") =>
        "update source changed for TypedRange";
    retained_controller_pair_checks_point_digest("PointSpec") =>
        "update source changed for PointSpec";
    retained_controller_pair_checks_cursor_digest("ScanLinksSpec") =>
        "update source changed for ScanLinksSpec";
    retained_controller_pair_checks_move_digest("RelocPages") =>
        "update source changed for RelocPages";
    retained_controller_pair_checks_composition_digest("OrderedSpec") =>
        "update source changed for OrderedSpec";
    retained_controller_pair_checks_edit_source("PaymentHistory") =>
        "update source changed for PaymentHistory";
}

#[test]
#[should_panic(expected = "missing update specification EditFrameSpec")]
fn retained_controller_pair_checks_edit_spec() {
    revise_ordered_receipt(|receipt| {
        receipt["audit"]["sources"]
            .as_array_mut()
            .unwrap()
            .retain(|s| s["module"] != "EditFrameSpec");
    });
}

#[test]
#[should_panic(expected = "update role changed for EditController")]
fn retained_controller_pair_checks_edit_proof_role() {
    revise_ordered_receipt(|receipt| {
        let files = receipt["audit"]["sources"].as_array_mut().unwrap();
        let proof = files.iter_mut().find(|s| s["module"] == "EditController").unwrap();
        proof["role"] = json!("specification");
    });
}

#[test]
#[should_panic(expected = "duplicate update module EditAdvanceSpec")]
fn retained_controller_pair_checks_duplicate_spec() {
    revise_ordered_receipt(|receipt| {
        let files = receipt["audit"]["sources"].as_array_mut().unwrap();
        let file = files.iter().find(|s| s["module"] == "EditAdvanceSpec").unwrap().clone();
        files.push(file);
    });
}

#[test]
#[should_panic(expected = "unexpected or repeated contract Table.Run matches the ordered subtree")]
fn retained_controller_pair_rejects_run_only_disclosure() {
    revise_ordered_receipt(|receipt| {
        let claim = "Table.Run and Table.ByService assume an ordered subtree batch.";
        let old = "Table.Run matches the ordered subtree batch on descent.";
        let assumptions = receipt["assumptions"].as_array_mut().unwrap();
        let item = assumptions.iter_mut().find(|s| s.as_str().unwrap().contains(claim)).unwrap();
        *item = json!(item.as_str().unwrap().replace(claim, old));
    });
}

fn omit_ordered_assumption(fragment: &str) {
    revise_ordered_receipt(|receipt| {
        let assumptions = receipt["assumptions"].as_array_mut().unwrap();
        let before = assumptions.len();
        assumptions.retain(|s| !s.as_str().unwrap().contains(fragment));
        assert_eq!(before - assumptions.len(), 1, "expected one matching assumption");
    });
}

receipt_rejections! {
    omit_ordered_assumption;
    retained_controller_pair_checks_stale_key("stale-key erase returns") =>
        "stale-key erase returns an optional old guard or a fault.";
    retained_controller_pair_checks_erase_owner("an erase returns root") =>
        "an erase returns root and retired pages; a miss keeps both.";
    retained_controller_pair_checks_box_loans("box addresses and moves") =>
        "faithful cursor values, tags, box addresses and moves.";
    retained_controller_pair_checks_cursor_services("services in mutable traces") =>
        "the finite data and storage services in mutable traces.";
    retained_pair_checks_cursor_guard_lease("pin the old bytes through release") =>
        "cursor guard handles pin the old bytes through release.";
    retained_pair_checks_cursor_detached_resolver("detached reads use") =>
        "detached reads use the scan resolver with PageHint::None.";
    retained_pair_checks_cursor_removal_plan("removal grants meet") =>
        "removal grants meet the delete and install contracts.";
    retained_pair_checks_cursor_poison("poisoning a transaction") =>
        "poisoning a transaction prevents commit.";
    retained_controller_pair_checks_flush_gap("the gap uses the earlier leaf") =>
        "the gap uses the earlier leaf at a leaf boundary.";
    retained_controller_pair_checks_relocation_assumptions("page size at most 2^32") =>
        "Ordered.verify omitted Specification author assumes page size";
    retained_controller_pair_checks_recursive_batch("Table.Run and Table.ByService assume") =>
        "Table.Run and Table.ByService assume an ordered subtree batch.";
    retained_controller_pair_checks_frame_replay("frame replay accounts") =>
        "frame replay accounts for the observed page publications.";
    retained_controller_pair_checks_helper_blocks("each helper follows") =>
        "each helper follows the projected blocks and return slot.";
    retained_controller_pair_checks_group_charges("each return group matches") =>
        "each return group matches the page writes of its local calls.";
    retained_controller_pair_checks_descent_counter("counter starting at zero") =>
        "physical checks use a counter starting at zero on descent.";
    retained_controller_pair_checks_worker_start("the worker starts at") =>
        "the worker starts at version zero of the supplied history.";
    retained_controller_pair_checks_worker_versions("worker transitions identify their") =>
        "worker transitions identify their private versions.";
    retained_controller_pair_checks_primitive_root("ordinary calls honor each") =>
        "ordinary calls honor each primitive root operation.";
    retained_controller_pair_checks_exit_projection("the exit slot and memory") =>
        "the exit slot and memory match the local block projection.";
    retained_controller_pair_checks_statement_publications("statement prefixes preserve") =>
        "statement prefixes preserve private state and write count.";
    retained_controller_pair_checks_child_version("entering a mutable child") =>
        "entering a mutable child preserves the private version.";
    retained_controller_pair_checks_finisher_projections("each finisher step") =>
        "each finisher step supplies both event projections.";
    retained_controller_pair_checks_child_counter("wrapper counts agree") =>
        "wrapper counts agree at block and child entry and across pops.";
    retained_controller_pair_checks_branching_wrapper("branching wrappers") =>
        "branching wrappers expose the selector or successor.";
    retained_controller_pair_checks_worker_callback("worker calls expose the site") =>
        "worker calls expose the site and return link or successor.";
    retained_controller_pair_checks_insert_header("insert exposes the header result") =>
        "insert exposes the header result or its inputs, span and copy.";
    retained_controller_pair_checks_passive_callback("passive calls expose the site") =>
        "passive calls expose the site and return link or successor.";
    retained_controller_pair_checks_worker_switch("worker switches expose") =>
        "worker switches expose the selector or successor.";
    retained_controller_pair_checks_saved_caller("child exit exposes the saved site") =>
        "child exit exposes the saved site and link or pop result.";
    retained_controller_pair_checks_passive_counter("wrapper jumps and passive calls") =>
        "wrapper jumps and passive calls preserve the write count.";
    retained_pair_requires_public_borrow("public get uses reflexive Borrow") =>
        "public get uses reflexive Borrow on u64 or byte slices.";
    retained_controller_pair_checks_range_projection("typed range projection") =>
        "typed range projection keeps loans, tags and vector contents.";
    retained_controller_pair_checks_worker_stores("match their stores") =>
        "new results and roots match their stores or finisher reply.";
    retained_controller_pair_checks_wrapper_stores("wrapper result stores") =>
        "wrapper result stores expose their values before cleanup.";
    retained_controller_pair_checks_writable_images("writable handles") =>
        "writable handles resolve to page numbers and live images.";
    retained_controller_pair_requires_held_image("ABI clients read pending guards") =>
        "ABI clients read pending guards in the held private version.";
    retained_pair_requires_edit_lease("pending edit tokens") =>
        "pending edit tokens resolve in the held private version.";
    retained_pair_requires_enabled_edit_steps("enabled steps for edit progress") =>
        "enabled steps for edit progress until the public return.";
    retained_pair_requires_helper_progress("passive calls and nested worker helpers") =>
        "passive calls and nested worker helpers finish for progress.";
    retained_controller_pair_checks_history_replies("Table.ByHistory requires") =>
        "Table.ByHistory requires local checks on all service replies.";
    retained_controller_pair_checks_history_version("Table.ByHistory reads") =>
        "Table.ByHistory reads private versions at worker transfers.";
    retained_controller_pair_checks_service_boundary("Table.ByService allows") =>
        "Table.ByService allows replies only at unsupported calls.";
    retained_controller_pair_checks_service_replies("the local ABI covers every allowed") =>
        "the local ABI covers every allowed reply of that service.";
    retained_controller_pair_checks_finisher_blocks("finisher block entries") =>
        "finisher block entries and its final cell match local replay.";
    retained_controller_pair_checks_publication_order("private versions record") =>
        "private versions record each publication in call order.";
    retained_controller_pair_checks_publication_counters("transaction counters identify") =>
        "transaction counters identify those same private versions.";
    retained_controller_pair_checks_adapter_assumptions("the FlowMir adapter contract") =>
        "missing controller contracts";
}

fn omit_ordered_declaration(name: &str) {
    revise_ordered_receipt(|receipt| {
        let declarations = receipt["audit"]["specificationClosure"].as_array_mut().unwrap();
        let before = declarations.len();
        declarations.retain(|entry| entry["name"] != name);
        assert_eq!(before - declarations.len(), 1, "expected one matching declaration");
    });
}

receipt_rejections! {
    omit_ordered_declaration;
    retained_controller_pair_requires_flush("TreeEdit.Flush.Preserve") =>
        "missing SpliceTreeSpec declaration TreeEdit.Flush.Preserve";
    retained_controller_pair_requires_flush_install("TreeFlow.SpliceRun.Batch.Installed") =>
        "missing SpliceRunSpec declaration TreeFlow.SpliceRun.Batch.Installed";
    retained_ordered_pair_requires_controller("Direct.Mutator") =>
        "missing EntryCheckSpec declaration Direct.Mutator";
    retained_controller_pair_requires_held_version("Update.Descent.Versioned.Returned") =>
        "missing VersionedSpec declaration Update.Descent.Versioned.Returned";
    retained_controller_pair_requires_versioned_caller("Update.Table.ByVersions") =>
        "missing TableRunSpec declaration Update.Table.ByVersions";
    retained_controller_pair_requires_controller_projection("Update.Machine.Projected") =>
        "missing ForwardClientSpec declaration Update.Machine.Projected";
    retained_controller_pair_requires_forward_exit_check("EditCheck.endFrame") =>
        "missing EditLayerSpec declaration EditCheck.endFrame";
    retained_controller_pair_requires_tagged_return_read(
        "Update.Machine.Caller.ReturnSlot.readTb"
    ) =>
        "missing ExitSpec declaration Update.Machine.Caller.ReturnSlot.readTb";
    retained_controller_pair_requires_slot_law("Update.Table.BySlot") =>
        "missing TableRunSpec declaration Update.Table.BySlot";
    retained_pair_requires_progress_walk_budget("WalkProgress.Budget") =>
        "missing WalkProgressSpec declaration WalkProgress.Budget";
    retained_pair_requires_progress_walk_ranges("WalkProgress.Ranges") =>
        "missing WalkProgressSpec declaration WalkProgress.Ranges";
    retained_pair_requires_progress_walk_crossing("WalkProgress.Crossing") =>
        "missing WalkProgressSpec declaration WalkProgress.Crossing";
    retained_pair_requires_progress_walk_cursors("WalkProgress.Cursors") =>
        "missing WalkProgressSpec declaration WalkProgress.Cursors";
    retained_pair_requires_progress_walk_law("WalkProgress.Law") =>
        "missing WalkProgressSpec declaration WalkProgress.Law";
    retained_pair_requires_progress_batch_spine("TreeFlow.SpliceRun.Progress.Spine") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Spine";
    retained_pair_requires_progress_batch_root("TreeFlow.SpliceRun.Progress.Root") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Root";
    retained_pair_requires_progress_batch_groups("TreeFlow.SpliceRun.Progress.Groups") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Groups";
    retained_pair_requires_progress_batch_leafpass_runs("TreeFlow.SpliceRun.Progress.LeafPass.Runs") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.LeafPass.Runs";
    retained_pair_requires_progress_batch_complete("TreeFlow.SpliceRun.Progress.Complete") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Complete";
    retained_pair_requires_progress_batch_empty("TreeFlow.SpliceRun.Progress.Empty") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Empty";
    retained_pair_requires_progress_batch_rejected("TreeFlow.SpliceRun.Progress.Rejected") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Rejected";
    retained_pair_requires_progress_batch_law("TreeFlow.SpliceRun.Progress.Law") =>
        "missing BatchProgressSpec declaration TreeFlow.SpliceRun.Progress.Law";
    retained_pair_requires_progress_edit("TableProgress.Edits") =>
        "missing ProgressEditSpec declaration TableProgress.Edits";
    retained_pair_requires_progress_all("TableProgress.Law") =>
        "missing ProgressSpec declaration TableProgress.Law";
    retained_pair_requires_progress_cut("TableProgress.Cut") =>
        "missing ProgressEditSpec declaration TableProgress.Cut";
    retained_pair_requires_progress_add("TableProgress.Add") =>
        "missing ProgressEditSpec declaration TableProgress.Add";
    retained_pair_requires_progress_miss("TableProgress.Miss") =>
        "missing ProgressEditSpec declaration TableProgress.Miss";
    retained_pair_requires_progress_applied("TableProgress.Applied") =>
        "missing ProgressEditSpec declaration TableProgress.Applied";
    retained_pair_requires_progress_added("TableProgress.Added") =>
        "missing ProgressEditSpec declaration TableProgress.Added";
    retained_pair_requires_progress_removed("TableProgress.Removed") =>
        "missing ProgressEditSpec declaration TableProgress.Removed";
    retained_pair_requires_progress_validation("TableProgress.Validation") =>
        "missing ProgressEditSpec declaration TableProgress.Validation";
    retained_pair_requires_progress_calls("TableProgress.Calls") =>
        "missing ProgressEditSpec declaration TableProgress.Calls";
    retained_pair_requires_progress_public_steps("TableProgress.Ranges") =>
        "missing ProgressSpec declaration TableProgress.Ranges";
    retained_pair_requires_api_session_range("TableApi.Scanned") =>
        "missing TableApiSessionSpec declaration TableApi.Scanned";
    retained_pair_requires_api_session_equality("TableApi.Partition") =>
        "missing TableApiSessionSpec declaration TableApi.Partition";
    retained_pair_requires_api_session_state("TableApi.Continue") =>
        "missing TableApiSessionSpec declaration TableApi.Continue";
    retained_pair_requires_api_session_seek("TableApi.Enter") =>
        "missing TableApiSessionSpec declaration TableApi.Enter";
    retained_pair_requires_api_session_law("TableApi.SessionLaw") =>
        "missing TableApiSessionSpec declaration TableApi.SessionLaw";
    retained_pair_requires_api_get_owned("TableApi.LookupAt") =>
        "missing TableApiReadSpec declaration TableApi.LookupAt";
    retained_pair_requires_api_empty_hint("TableApi.emptyTree") =>
        "missing TableApiReadSpec declaration TableApi.emptyTree";
    retained_pair_requires_api_cached_hint("TableApi.treeAt") =>
        "missing TableApiReadSpec declaration TableApi.treeAt";
    retained_pair_requires_api_position_hint("TableApi.positioning") =>
        "missing TableApiBoundSpec declaration TableApi.positioning";
    retained_pair_requires_api_both_iterators("TableApi.PublicSteps") =>
        "missing TableApiRangeSpec declaration TableApi.PublicSteps";
    retained_pair_requires_api_default_iter("TableApi.Full") =>
        "missing TableApiOpenSpec declaration TableApi.Full";
    retained_pair_requires_api_bound_position("TableApi.Positioned") =>
        "missing TableApiBoundSpec declaration TableApi.Positioned";
    retained_pair_requires_api_cursor_peek("TableApi.CursorStep") =>
        "missing TableApiCursorSpec declaration TableApi.CursorStep";
    retained_pair_requires_api_check_lengths("TableApi.Checked") =>
        "missing TableApiEditSpec declaration TableApi.Checked";
    retained_pair_requires_api_insert("TableApi.Insert") =>
        "missing TableApiEditSpec declaration TableApi.Insert";
    retained_pair_requires_api_remove("TableApi.Remove") =>
        "missing TableApiEditSpec declaration TableApi.Remove";
    retained_pair_requires_pop_endpoint_reserve("TableApi.Pop.Reserve") =>
        "missing TableApiPopFeedSpec declaration TableApi.Pop.Reserve";
    retained_pair_requires_pop_endpoint_route("TableApi.Pop.FromStore") =>
        "missing TableApiPopFeedSpec declaration TableApi.Pop.FromStore";
    retained_pair_requires_pop_endpoint_fault("TableApi.Pop.Stops") =>
        "missing TableApiPopFeedSpec declaration TableApi.Pop.Stops";
    retained_pair_requires_pop_endpoint_law("TableApi.Pop.Progress") =>
        "missing TableApiPopFeedSpec declaration TableApi.Pop.Progress";
    retained_pair_requires_progress_multi_written("TableProgress.Written") =>
        "missing MultiStepSpec declaration TableProgress.Written";
    retained_pair_requires_progress_multi_writes("TableProgress.Writes") =>
        "missing MultiStepSpec declaration TableProgress.Writes";
    retained_pair_requires_progress_drop_site("TableProgress.DropSite") =>
        "missing MultiStepSpec declaration TableProgress.DropSite";
    retained_pair_requires_progress_multi_both("TableProgress.Multi.Both") =>
        "missing MultiStepSpec declaration TableProgress.Multi.Both";
    retained_pair_requires_progress_multi_inline("TableProgress.Multi.Inline") =>
        "missing MultiInlineSpec declaration TableProgress.Multi.Inline";
    retained_pair_requires_progress_multi_inline_law("TableProgress.Multi.InlineLaw") =>
        "missing MultiInlineSpec declaration TableProgress.Multi.InlineLaw";
    retained_pair_requires_progress_multi_drain("TableProgress.Multi.Drain") =>
        "missing MultiFreeSpec declaration TableProgress.Multi.Drain";
    retained_pair_requires_progress_multi_final("TableProgress.Multi.Final") =>
        "missing MultiFreeSpec declaration TableProgress.Multi.Final";
    retained_pair_requires_progress_multi_free_law("TableProgress.Multi.FreeLaw") =>
        "missing MultiFreeSpec declaration TableProgress.Multi.FreeLaw";
    retained_pair_requires_progress_multi_steps("TableProgress.Multi.Steps") =>
        "missing MultiWalkSpec declaration TableProgress.Multi.Steps";
    retained_pair_requires_progress_multi_values("TableProgress.Multi.Values") =>
        "missing MultiWalkSpec declaration TableProgress.Multi.Values";
    retained_pair_requires_progress_multi_walk("TableProgress.Multi.Walk") =>
        "missing MultiWalkSpec declaration TableProgress.Multi.Walk";
    retained_pair_requires_progress_multi_linked("TableProgress.Multi.Linked") =>
        "missing MultiGroupSpec declaration TableProgress.Multi.Linked";
    retained_pair_requires_progress_multi_visit("TableProgress.Multi.Visit") =>
        "missing MultiGroupSpec declaration TableProgress.Multi.Visit";
    retained_pair_requires_progress_multi_nested("TableProgress.Multi.Nested") =>
        "missing MultiGroupSpec declaration TableProgress.Multi.Nested";
    retained_pair_requires_progress_multi_law("TableProgress.Multi.Law") =>
        "missing MultiGroupSpec declaration TableProgress.Multi.Law";
    retained_pair_requires_multimap_pairs("TableProgress.Multi.Map.pairs") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.pairs";
    retained_pair_requires_multimap_atkey("TableProgress.Multi.Map.atKey") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.atKey";
    retained_pair_requires_multimap_represents("TableProgress.Multi.Map.Represents") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Represents";
    retained_pair_requires_multimap_snapshot("TableProgress.Multi.Map.Snapshot") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Snapshot";
    retained_pair_requires_multimap_reads("TableProgress.Multi.Map.Reads") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Reads";
    retained_pair_requires_multimap_bounds("TableProgress.Multi.Map.Bounds") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Bounds";
    retained_pair_requires_multimap_missing("TableProgress.Multi.Map.Missing") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Missing";
    retained_pair_requires_multimap_hit("TableProgress.Multi.Map.Hit") =>
        "missing MultiMapSpec declaration TableProgress.Multi.Map.Hit";
    retained_pair_requires_multimap_insert("TableProgress.Multi.Map.Insert") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.Insert";
    retained_pair_requires_multimap_remove("TableProgress.Multi.Map.Remove") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.Remove";
    retained_pair_requires_multimap_duplicate("TableProgress.Multi.Map.duplicate") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.duplicate";
    retained_pair_requires_multimap_treeinsert("TableProgress.Multi.Map.treeInsert") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.treeInsert";
    retained_pair_requires_multimap_miss("TableProgress.Multi.Map.miss") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.miss";
    retained_pair_requires_multimap_last("TableProgress.Multi.Map.last") =>
        "missing MultiEditSpec declaration TableProgress.Multi.Map.last";
    retained_pair_requires_multimap_singleton("TableProgress.Multi.Map.singleton") =>
        "missing MultiResizeSpec declaration TableProgress.Multi.Map.singleton";
    retained_pair_requires_multimap_promotion("TableProgress.Multi.Map.promotion") =>
        "missing MultiResizeSpec declaration TableProgress.Multi.Map.promotion";
    retained_pair_requires_multimap_reduction("TableProgress.Multi.Map.reduction") =>
        "missing MultiResizeSpec declaration TableProgress.Multi.Map.reduction";
    retained_pair_requires_multimap_removed("TableProgress.Multi.Map.Removed") =>
        "missing MultiRetireSpec declaration TableProgress.Multi.Map.Removed";
    retained_pair_requires_multimap_retireleaf("TableProgress.Multi.Map.RetireLeaf") =>
        "missing MultiRetireSpec declaration TableProgress.Multi.Map.RetireLeaf";
    retained_pair_requires_multimap_retiretree("TableProgress.Multi.Map.RetireTree") =>
        "missing MultiRetireSpec declaration TableProgress.Multi.Map.RetireTree";
    retained_pair_requires_multimap_collect("TableProgress.Multi.Map.collect") =>
        "missing MultiRetireSpec declaration TableProgress.Multi.Map.collect";
    retained_pair_requires_multimap_inserts("TableProgress.Multi.Map.Inserts") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Inserts";
    retained_pair_requires_multimap_removes("TableProgress.Multi.Map.Removes") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Removes";
    retained_pair_requires_multimap_removals("TableProgress.Multi.Map.Removals") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Removals";
    retained_pair_requires_multimap_law("TableProgress.Multi.Map.Law") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Law";
    retained_pair_requires_multimap_grow("TableProgress.Multi.Map.Grow") =>
        "missing MultiBuildSpec declaration TableProgress.Multi.Map.Grow";
    retained_pair_requires_multimap_shrink("TableProgress.Multi.Map.Shrink") =>
        "missing MultiBuildSpec declaration TableProgress.Multi.Map.Shrink";
    retained_pair_requires_multimap_rebuilds("TableProgress.Multi.Map.Rebuilds") =>
        "missing MultiBuildSpec declaration TableProgress.Multi.Map.Rebuilds";
    retained_pair_requires_multimap_rebuild("TableProgress.Multi.Map.rebuild") =>
        "missing MultiBuildSpec declaration TableProgress.Multi.Map.rebuild";
    retained_pair_requires_multimap_appended("TableProgress.Multi.Map.appended") =>
        "missing MultiBuildSpec declaration TableProgress.Multi.Map.appended";
    retained_pair_requires_multimap_place("TableProgress.Multi.Map.Place") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Place";
    retained_pair_requires_multimap_ordered("TableProgress.Multi.Map.Ordered") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Ordered";
    retained_pair_requires_multimap_exact("TableProgress.Multi.Map.Exact") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Exact";
    retained_pair_requires_multimap_frames("TableProgress.Multi.Map.Frames") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Frames";
    retained_pair_requires_multimap_split("TableProgress.Multi.Map.Split") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Split";
    retained_pair_requires_multimap_pairchange("TableProgress.Multi.Map.PairChange") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.PairChange";
    retained_pair_requires_multimap_changes("TableProgress.Multi.Map.Changes") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Changes";
    retained_pair_requires_multimap_clear("TableProgress.Multi.Map.Clear") =>
        "missing MultiModelSpec declaration TableProgress.Multi.Map.Clear";
    retained_pair_requires_multimap_linkededits("TableProgress.Multi.Map.LinkedEdits") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.LinkedEdits";
    retained_pair_requires_multimap_examples("TableProgress.Multi.Map.Examples") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Examples";
    retained_pair_requires_multimap_treestep("TableProgress.Multi.Map.TreeStep") =>
        "missing MultiTreeSpec declaration TableProgress.Multi.Map.TreeStep";
    retained_pair_requires_multimap_changed("TableProgress.Multi.Map.Changed") =>
        "missing MultiTreeSpec declaration TableProgress.Multi.Map.Changed";
    retained_pair_requires_multimap_installed("TableProgress.Multi.Map.Installed") =>
        "missing MultiTreeSpec declaration TableProgress.Multi.Map.Installed";
    retained_pair_requires_multimap_rootvalue("TableProgress.Multi.Map.rootValue") =>
        "missing MultiTreeSpec declaration TableProgress.Multi.Map.rootValue";
    retained_pair_requires_multimap_nestedchanges("TableProgress.Multi.Map.NestedChanges") =>
        "missing MultiTreeSpec declaration TableProgress.Multi.Map.NestedChanges";
    retained_pair_requires_multimap_entries("TableProgress.Multi.Map.entries") =>
        "missing MultiStorageSpec declaration TableProgress.Multi.Map.entries";
    retained_pair_requires_multimap_replaced("TableProgress.Multi.Map.Replaced") =>
        "missing MultiStorageSpec declaration TableProgress.Multi.Map.Replaced";
    retained_pair_requires_multimap_stored("TableProgress.Multi.Map.Stored") =>
        "missing MultiStorageSpec declaration TableProgress.Multi.Map.Stored";
    retained_pair_requires_multimap_transitions("TableProgress.Multi.Map.Transitions") =>
        "missing MultiStorageSpec declaration TableProgress.Multi.Map.Transitions";
    retained_pair_requires_multimap_edits("TableProgress.Multi.Map.Edits") =>
        "missing MultiSetSpec declaration TableProgress.Multi.Map.Edits";
    retained_pair_requires_progress_layout_memberwords("Scan.Mir.memberWords") =>
        "missing ScanMir declaration Scan.Mir.memberWords";
    retained_pair_requires_progress_layout_memberslices("Scan.Mir.memberSlices") =>
        "missing ScanMir declaration Scan.Mir.memberSlices";
    retained_pair_requires_progress_layout_groupwords("Scan.Mir.groupWords") =>
        "missing ScanMir declaration Scan.Mir.groupWords";
    retained_pair_requires_progress_layout_groupslices("Scan.Mir.groupSlices") =>
        "missing ScanMir declaration Scan.Mir.groupSlices";
    retained_pair_requires_progress_layout_valuewidth("Scan.Mir.valueWidth") =>
        "missing ScanMir declaration Scan.Mir.valueWidth";
    retained_pair_requires_progress_buffer_copy("TableProgress.Buffer.Copy") =>
        "missing BufferProgressSpec declaration TableProgress.Buffer.Copy";
    retained_pair_requires_progress_buffer_extend("TableProgress.Buffer.Extend") =>
        "missing BufferProgressSpec declaration TableProgress.Buffer.Extend";
    retained_pair_requires_progress_buffer_completed("TableProgress.Buffer.Completed") =>
        "missing BufferProgressSpec declaration TableProgress.Buffer.Completed";
    retained_pair_requires_progress_flush_ready("TableProgress.Flush.Ready") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.Ready";
    retained_pair_requires_progress_flush_idle("TableProgress.Flush.Idle") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.Idle";
    retained_pair_requires_progress_flush_applied("TableProgress.Flush.Applied") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.Applied";
    retained_pair_requires_progress_flush_seek("TableProgress.Flush.Seek") =>
        "missing FlushSeekSpec declaration TableProgress.Flush.Seek";
    retained_pair_requires_progress_flush_reached("TableProgress.Flush.Reached") =>
        "missing FlushSeekSpec declaration TableProgress.Flush.Reached";
    retained_pair_requires_progress_flush_refocus("TableProgress.Flush.Refocus") =>
        "missing FlushSeekSpec declaration TableProgress.Flush.Refocus";
    retained_pair_requires_progress_flush_reset("TableProgress.Flush.Reset") =>
        "missing FlushCloseSpec declaration TableProgress.Flush.Reset";
    retained_pair_requires_progress_flush_finalize("TableProgress.Flush.Finalize") =>
        "missing FlushCloseSpec declaration TableProgress.Flush.Finalize";
    retained_pair_requires_progress_flush_closed("TableProgress.Flush.Closed") =>
        "missing FlushCloseSpec declaration TableProgress.Flush.Closed";
    retained_pair_requires_progress_flush_quiet("TableProgress.Flush.Quiet") =>
        "missing FlushCloseSpec declaration TableProgress.Flush.Quiet";
    retained_pair_requires_progress_flush_selected("TableProgress.Flush.Selected") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Selected";
    retained_pair_requires_progress_flush_prepared("TableProgress.Flush.Prepared") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Prepared";
    retained_pair_requires_progress_flush_buffered("TableProgress.Flush.Buffered") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Buffered";
    retained_pair_requires_progress_flush_published("TableProgress.Flush.Published") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Published";
    retained_pair_requires_progress_flush_retirement("TableProgress.Flush.Retirement") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Retirement";
    retained_pair_requires_progress_flush_retires("TableProgress.Flush.Retires") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Retires";
    retained_pair_requires_progress_flush_law("TableProgress.Flush.Law") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.Law";
    retained_pair_requires_progress_filter_shutdown("TableProgress.Filter.Shutdown") =>
        "missing FilterCloseSpec declaration TableProgress.Filter.Shutdown";
    retained_pair_requires_progress_after_close("TableProgress.Filter.AfterClose") =>
        "missing FilterCloseSpec declaration TableProgress.Filter.AfterClose";
    retained_pair_requires_progress_filter_finalize("TableProgress.Filter.Finalize") =>
        "missing FilterCloseSpec declaration TableProgress.Filter.Finalize";
    retained_pair_requires_progress_filter_latch("TableProgress.Filter.Latch") =>
        "missing FilterCloseSpec declaration TableProgress.Filter.Latch";
    retained_pair_requires_progress_filter_trip("TableProgress.Filter.Trip") =>
        "missing FilterLoopSpec declaration TableProgress.Filter.Trip";
    retained_pair_requires_progress_filter_scan_call("TableProgress.Filter.ScanCall") =>
        "missing FilterLoopSpec declaration TableProgress.Filter.ScanCall";
    retained_pair_requires_progress_filter_bound("TableProgress.Filter.Bound") =>
        "missing FilterLoopSpec declaration TableProgress.Filter.Bound";
    retained_pair_requires_progress_filter_call("TableProgress.Filter.Call") =>
        "missing FilterLoopSpec declaration TableProgress.Filter.Call";
    retained_pair_requires_progress_filter_advance("TableProgress.Filter.Advance") =>
        "missing FilterClientSpec declaration TableProgress.Filter.Advance";
    retained_pair_requires_progress_filter_open("TableProgress.Filter.Open") =>
        "missing FilterClientSpec declaration TableProgress.Filter.Open";
    retained_pair_requires_progress_filter_session("TableProgress.Filter.Session") =>
        "missing FilterClientSpec declaration TableProgress.Filter.Session";
    retained_pair_requires_progress_filter_law("TableProgress.Filter.Law") =>
        "missing FilterClientSpec declaration TableProgress.Filter.Law";
    retained_pair_requires_progress_retain_pass("TableProgress.Keep.Pass") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Pass";
    retained_pair_requires_progress_retain_scan("TableProgress.Keep.Scan") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Scan";
    retained_pair_requires_progress_retain_loop_law("TableProgress.Keep.LoopLaw") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.LoopLaw";
    retained_pair_requires_progress_retain_cleanup("TableProgress.Keep.Cleanup") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Cleanup";
    retained_pair_requires_progress_retain_retry("TableProgress.Keep.Retry") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Retry";
    retained_pair_requires_progress_retain_helper("TableProgress.Keep.Helper") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Helper";
    retained_pair_requires_progress_retain_forward("TableProgress.Keep.Forward") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Forward";
    retained_pair_requires_progress_retain_law("TableProgress.Keep.Law") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Law";
    retained_pair_requires_progress_park_valid("TableProgress.Park.Valid") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Valid";
    retained_pair_requires_progress_park_complete("TableProgress.Park.Complete") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Complete";
    retained_pair_requires_progress_park_law("TableProgress.Park.Law") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Law";
    retained_pair_requires_progress_park_ends("TableProgress.Park.Ends") =>
        "missing ParkEndSpec declaration TableProgress.Park.Ends";
    retained_pair_requires_progress_park_bound("TableProgress.Park.Bound") =>
        "missing ParkEndSpec declaration TableProgress.Park.Bound";
    retained_pair_requires_progress_park_parked("TableProgress.Park.Parked") =>
        "missing ParkEndSpec declaration TableProgress.Park.Parked";
    retained_pair_requires_progress_park_saved("TableProgress.Park.Saved") =>
        "missing ParkEndSpec declaration TableProgress.Park.Saved";
    retained_pair_requires_progress_focus_page("TableProgress.Park.Focus.page") =>
        "missing ParkEndSpec declaration TableProgress.Park.Focus.page";
    retained_pair_requires_progress_park_seek("TableProgress.Park.Seek") =>
        "missing ParkActivateSpec declaration TableProgress.Park.Seek";
    retained_pair_requires_progress_park_activate("TableProgress.Park.Activate") =>
        "missing ParkActivateSpec declaration TableProgress.Park.Activate";
    retained_pair_requires_progress_park_repair("TableProgress.Park.Repair") =>
        "missing ParkActivateSpec declaration TableProgress.Park.Repair";
    retained_pair_requires_progress_park_resume("TableProgress.Park.Resume") =>
        "missing ParkActivateSpec declaration TableProgress.Park.Resume";
    retained_pair_requires_progress_park_apply("TableProgress.Park.Apply") =>
        "missing ParkCloseSpec declaration TableProgress.Park.Apply";
    retained_pair_requires_progress_park_flush_end("TableProgress.Park.FlushEnd") =>
        "missing ParkCloseSpec declaration TableProgress.Park.FlushEnd";
    retained_pair_requires_progress_park_close("TableProgress.Park.Close") =>
        "missing ParkCloseSpec declaration TableProgress.Park.Close";
    retained_pair_requires_progress_park_both("TableProgress.Park.Both") =>
        "missing ParkCloseSpec declaration TableProgress.Park.Both";
    retained_pair_requires_progress_park_progress("TableProgress.Park.Progress") =>
        "missing ParkCloseSpec declaration TableProgress.Park.Progress";
    retained_pair_requires_progress_park_chain("TableProgress.Park.Chain") =>
        "missing ParkChainSpec declaration TableProgress.Park.Chain";
    retained_pair_requires_progress_focus_matches("TableProgress.Park.agrees") =>
        "missing ParkChainSpec declaration TableProgress.Park.agrees";
    retained_pair_requires_progress_park_settles("TableProgress.Park.Settles") =>
        "missing ParkChainSpec declaration TableProgress.Park.Settles";
    retained_pair_requires_progress_park_pinned("TableProgress.Park.Pinned") =>
        "missing ParkChainSpec declaration TableProgress.Park.Pinned";
    retained_pair_requires_progress_park_entry("TableProgress.Park.Entry") =>
        "missing ParkChainSpec declaration TableProgress.Park.Entry";
    retained_pair_requires_progress_park_facing("TableProgress.Park.Facing") =>
        "missing ParkChainSpec declaration TableProgress.Park.Facing";
    retained_pair_requires_progress_park_released("TableProgress.Park.Released") =>
        "missing ParkChainSpec declaration TableProgress.Park.Released";
    retained_pair_requires_progress_park_image("TableProgress.Park.Image") =>
        "missing ParkChainSpec declaration TableProgress.Park.Image";
    retained_pair_requires_progress_park_devices("TableProgress.Park.Devices") =>
        "missing ParkChainSpec declaration TableProgress.Park.Devices";
    retained_pair_requires_progress_park_can_save("TableProgress.Park.CanSave") =>
        "missing ParkChainSpec declaration TableProgress.Park.CanSave";
    retained_pair_requires_progress_park_spot("TableProgress.Park.Spot") =>
        "missing ParkChainSpec declaration TableProgress.Park.Spot";
    retained_pair_requires_progress_park_still("TableProgress.Park.Still") =>
        "missing ParkChainSpec declaration TableProgress.Park.Still";
    retained_pair_requires_progress_park_read_at("TableProgress.Park.ReadAt") =>
        "missing ParkChainSpec declaration TableProgress.Park.ReadAt";
    retained_pair_requires_progress_park_link("TableProgress.Park.Link") =>
        "missing ParkChainSpec declaration TableProgress.Park.Link";
    retained_pair_requires_progress_park_atomic("TableProgress.Park.Atomic") =>
        "missing ParkChainSpec declaration TableProgress.Park.Atomic";
    retained_pair_requires_progress_park_supported("TableProgress.Park.Supported") =>
        "missing ParkClientSpec declaration TableProgress.Park.Supported";
    retained_pair_requires_progress_park_coherent("TableProgress.Park.Coherent") =>
        "missing ParkClientSpec declaration TableProgress.Park.Coherent";
    retained_pair_requires_progress_park_consumer("TableProgress.Park.Consumer") =>
        "missing ParkClientSpec declaration TableProgress.Park.Consumer";
    retained_pair_requires_progress_park_extraction("TableProgress.Park.Extraction") =>
        "missing ParkClientSpec declaration TableProgress.Park.Extraction";
    retained_pair_requires_progress_park_terminal("TableProgress.Park.terminal") =>
        "missing ParkClientSpec declaration TableProgress.Park.terminal";
    retained_pair_requires_progress_retain_motion("TableProgress.Keep.Motion") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Motion";
    retained_pair_requires_progress_retain_pending("TableProgress.Keep.Pending") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Pending";
    retained_pair_requires_progress_retain_result("TableProgress.Keep.Result") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Result";
    retained_pair_requires_progress_retain_plan("TableProgress.Keep.Plan") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Plan";
    retained_pair_requires_progress_retain_guarded("TableProgress.Keep.Guarded") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Guarded";
    retained_pair_requires_progress_retain_process("TableProgress.Keep.process") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.process";
    retained_pair_requires_progress_retain_finish("TableProgress.Keep.finish") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.finish";
    retained_pair_requires_progress_retain_body("TableProgress.Keep.Body") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Body";
    retained_pair_requires_progress_retain_landing("TableProgress.Keep.Landing") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Landing";
    retained_pair_requires_progress_flush_install("TableProgress.Flush.Install") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.Install";
    retained_pair_requires_progress_flush_end("TableProgress.Flush.End") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.End";
    retained_pair_requires_progress_flush_end_post("TableProgress.Flush.End.post") =>
        "missing FlushFrameSpec declaration TableProgress.Flush.End.post";
    retained_pair_requires_progress_flush_installed("TableProgress.Flush.installed") =>
        "missing FlushStoredSpec declaration TableProgress.Flush.installed";
    retained_pair_requires_progress_fault_unchanged("TableProgress.Fault.Unchanged") =>
        "missing EditFaultSpec declaration TableProgress.Fault.Unchanged";
    retained_pair_requires_progress_fault_refused("TableProgress.Fault.Refused") =>
        "missing EditFaultSpec declaration TableProgress.Fault.Refused";
    retained_pair_requires_progress_fault_denied("TableProgress.Fault.Denied") =>
        "missing EditFaultSpec declaration TableProgress.Fault.Denied";
    retained_pair_requires_progress_fault_failed_insert("TableProgress.Fault.FailedInsert") =>
        "missing EditFaultSpec declaration TableProgress.Fault.FailedInsert";
    retained_pair_requires_progress_fault_failed_remove("TableProgress.Fault.FailedRemove") =>
        "missing EditFaultSpec declaration TableProgress.Fault.FailedRemove";
    retained_pair_requires_progress_fault_no_leaf("TableProgress.Fault.NoLeaf") =>
        "missing EditFaultSpec declaration TableProgress.Fault.NoLeaf";
    retained_pair_requires_progress_fault_frame("TableProgress.Fault.Frame") =>
        "missing EditFaultSpec declaration TableProgress.Fault.Frame";
    retained_pair_requires_progress_fault_failure("TableProgress.Fault.failure") =>
        "missing FaultRouteSpec declaration TableProgress.Fault.failure";
    retained_pair_requires_progress_fault_chain("TableProgress.Fault.Chain") =>
        "missing FaultRouteSpec declaration TableProgress.Fault.Chain";
    retained_pair_requires_progress_fault_attempts("TableProgress.Fault.Attempts") =>
        "missing FaultRouteSpec declaration TableProgress.Fault.Attempts";
    retained_pair_requires_progress_fault_law("TableProgress.Fault.Law") =>
        "missing FaultRouteSpec declaration TableProgress.Fault.Law";
    retained_pair_requires_progress_fault_mutations("TableProgress.Mutations") =>
        "missing ProgressSpec declaration TableProgress.Mutations";
    retained_pair_requires_edit_conserved("Ordered.Edit.Conserved") =>
        "missing MapEditSpec declaration Ordered.Edit.Conserved";
    retained_pair_requires_edit_length("Ordered.Edit.Length") =>
        "missing MapEditSpec declaration Ordered.Edit.Length";
    retained_pair_requires_edit_published("Ordered.Edit.Published") =>
        "missing MapEditSpec declaration Ordered.Edit.Published";
    retained_pair_requires_edit_result("Ordered.Edit.Result") =>
        "missing MapEditSpec declaration Ordered.Edit.Result";
    retained_pair_requires_edit_leased("Ordered.Edit.Leased") =>
        "missing MapEditSpec declaration Ordered.Edit.Leased";
    retained_pair_requires_edit_through("Ordered.Edit.through") =>
        "missing MapEditSpec declaration Ordered.Edit.through";
    retained_pair_requires_edit_native("Ordered.Edit.Native") =>
        "missing MapEditSpec declaration Ordered.Edit.Native";
    retained_pair_requires_edit_enabled("Ordered.Edit.Enabled") =>
        "missing MapEditSpec declaration Ordered.Edit.Enabled";
    retained_pair_requires_edit_below("Ordered.Edit.Below") =>
        "missing MapEditSpec declaration Ordered.Edit.Below";
    retained_pair_requires_edit_passive("Ordered.Edit.Passive") =>
        "missing MapEditSpec declaration Ordered.Edit.Passive";
    retained_pair_requires_edit_method("Ordered.Edit.method") =>
        "missing MapEditSpec declaration Ordered.Edit.method";
    retained_pair_requires_edit_available("Ordered.Edit.Available") =>
        "missing MapEditSpec declaration Ordered.Edit.Available";
    retained_pair_requires_edit_completes("Ordered.Edit.Completes") =>
        "missing MapEditSpec declaration Ordered.Edit.Completes";
    retained_pair_requires_edit_checked("Ordered.Edit.Checked") =>
        "missing MapEditSpec declaration Ordered.Edit.Checked";
    retained_pair_requires_edit_edits("Ordered.Edit.Edits") =>
        "missing MapEditSpec declaration Ordered.Edit.Edits";
    retained_pair_requires_edit_law("Ordered.Edit.Law") =>
        "missing MapEditSpec declaration Ordered.Edit.Law";
    retained_pair_requires_progress_summary_calls("Ordered.Calls") =>
        "missing OrderedSpec declaration Ordered.Calls";
    retained_pair_requires_progress_multi_opening("TableProgress.Multi.Opening") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.Opening";
    retained_pair_requires_progress_multi_constructed("TableProgress.Multi.Constructed") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.Constructed";
    retained_pair_requires_progress_multi_targets("TableProgress.Multi.Targets") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.Targets";
    retained_pair_requires_progress_multi_created("TableProgress.Multi.Created") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.Created";
    retained_pair_requires_progress_multi_group_row("TableProgress.Multi.groupRow") =>
        "missing MultiGroupSpec declaration TableProgress.Multi.groupRow";
    retained_pair_requires_progress_multi_at_index("TableProgress.Multi.AtIndex") =>
        "missing MultiInlineSpec declaration TableProgress.Multi.AtIndex";
    retained_pair_requires_progress_retain_loans("TableProgress.Keep.Loans") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Loans";
    retained_pair_requires_progress_retain_pendingowner("TableProgress.Keep.Pending.owner") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Pending.owner";
    retained_pair_requires_progress_retain_pendingclosed("TableProgress.Keep.Pending.closed") =>
        "missing RetainLoopSpec declaration TableProgress.Keep.Pending.closed";
    retained_pair_requires_progress_retain_output("TableProgress.Keep.Output") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.Output";
    retained_pair_requires_progress_retain_collect("TableProgress.Keep.collect") =>
        "missing RetainFinishSpec declaration TableProgress.Keep.collect";
    retained_pair_requires_api_pop_slot("TableApi.Pop.Slot") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.Slot";
    retained_pair_requires_api_pop_slot_events("TableApi.Pop.slotEvents") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.slotEvents";
    retained_pair_requires_api_pop_slot_move("TableApi.Pop.slotMove") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.slotMove";
    retained_pair_requires_api_pop_factories("TableApi.Pop.NativeGuards") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.NativeGuards";
    retained_pair_requires_api_pop_constructors("TableApi.Pop.Constructors") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.Constructors";
    retained_pair_requires_progress_park_request("TableProgress.Park.Request") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Request";
    retained_pair_requires_progress_park_attempts("TableProgress.Park.AtIndexes") =>
        "missing ParkResolveSpec declaration TableProgress.Park.AtIndexes";
    retained_pair_requires_progress_park_erase("TableProgress.Park.erase") =>
        "missing ParkResolveSpec declaration TableProgress.Park.erase";
    retained_pair_requires_progress_park_outcome("TableProgress.Park.Outcome") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Outcome";
    retained_pair_requires_progress_park_resolve("TableProgress.Park.resolve") =>
        "missing ParkResolveSpec declaration TableProgress.Park.resolve";
    retained_pair_requires_progress_park_drained("TableProgress.Park.drained") =>
        "missing ParkResolveSpec declaration TableProgress.Park.drained";
    retained_pair_requires_progress_park_work("TableProgress.Park.work") =>
        "missing ParkEndSpec declaration TableProgress.Park.work";
    retained_pair_requires_progress_park_readable("TableProgress.Park.Readable") =>
        "missing ParkChainSpec declaration TableProgress.Park.Readable";
    retained_pair_requires_progress_park_imageheader("TableProgress.Park.Image.header") =>
        "missing ParkChainSpec declaration TableProgress.Park.Image.header";
    retained_pair_requires_progress_park_live("TableProgress.Park.Live") =>
        "missing ParkCloseSpec declaration TableProgress.Park.Live";
    retained_pair_requires_progress_park_released_pages("TableProgress.Park.ReleasedPages") =>
        "missing ParkResolveSpec declaration TableProgress.Park.ReleasedPages";
    retained_pair_requires_progress_park_loan("TableProgress.Park.Request.loan") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Request.loan";
    retained_pair_requires_progress_park_requestnext("TableProgress.Park.Request.next") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Request.next";
    retained_pair_requires_progress_park_requestedited("TableProgress.Park.Request.edited") =>
        "missing ParkResolveSpec declaration TableProgress.Park.Request.edited";
    retained_pair_requires_progress_park_change("TableProgress.Park.Change") =>
        "missing ParkChainSpec declaration TableProgress.Park.Change";
    retained_pair_requires_progress_park_devicesedit("TableProgress.Park.Devices.edit") =>
        "missing ParkChainSpec declaration TableProgress.Park.Devices.edit";
    retained_pair_requires_progress_park_deviceserase("TableProgress.Park.Devices.erase") =>
        "missing ParkChainSpec declaration TableProgress.Park.Devices.erase";
    retained_pair_requires_progress_multi_group("TableProgress.Multi.Group") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.Group";
    retained_pair_requires_progress_multi_collection_guard("TableProgress.Multi.collectionGuard") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.collectionGuard";
    retained_pair_requires_progress_multi_held("TableProgress.Multi.held") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.held";
    retained_pair_requires_progress_multi_embedded("TableProgress.Multi.embedded") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.embedded";
    retained_pair_requires_progress_multi_initial("TableProgress.Multi.initial") =>
        "missing MultiOpenSpec declaration TableProgress.Multi.initial";
    retained_pair_requires_progress_multi_yields("TableProgress.Multi.yields") =>
        "missing MultiStepSpec declaration TableProgress.Multi.yields";
    retained_pair_requires_progress_multi_metadata("TableProgress.Multi.metadata") =>
        "missing MultiStepSpec declaration TableProgress.Multi.metadata";
    retained_pair_requires_progress_multi_finished("TableProgress.Multi.Finished") =>
        "missing MultiFreeSpec declaration TableProgress.Multi.Finished";
    retained_pair_requires_api_pop_last("TableApi.Pop.Popped") =>
        "missing TableApiPopSpec declaration TableApi.Pop.Popped";
    retained_pair_requires_api_pop_release("TableApi.Pop.Published") =>
        "missing TableApiPopSpec declaration TableApi.Pop.Published";
    retained_pair_requires_api_pop_loop("TableApi.Pop.PopLoop") =>
        "missing TableApiPopLoopSpec declaration TableApi.Pop.PopLoop";
    retained_pair_requires_api_pop_empty("TableApi.Pop.Empty") =>
        "missing TableApiPopCursorSpec declaration TableApi.Pop.Empty";
    retained_pair_requires_api_pop_guard("TableApi.Pop.KeyBuilt") =>
        "missing TableApiPopKeySpec declaration TableApi.Pop.KeyBuilt";
    retained_pair_requires_api_projections("TableApi.Subjects") =>
        "missing TableApiSpec declaration TableApi.Subjects";
    retained_pair_requires_api_interpreter("TableApi.execute") =>
        "missing TableApiRunSpec declaration TableApi.execute";
    retained_pair_requires_api_calls("TableApi.Mir.words") =>
        "missing TableApiMir declaration TableApi.Mir.words";
    retained_pair_requires_public_get("TableRead.Get") =>
        "missing TableReadSpec declaration TableRead.Get";
    retained_pair_requires_guard_value("Point.ValueRead") =>
        "missing GuardSpec declaration Point.ValueRead";
    retained_pair_requires_live_guard_read("Point.Delivers") =>
        "missing GuardSpec declaration Point.Delivers";
    retained_pair_requires_public_is_empty("TableRead.IsEmpty") =>
        "missing TableReadSpec declaration TableRead.IsEmpty";
    retained_pair_requires_endpoint_run("TableRead.Edge.Read") =>
        "missing EndpointSpec declaration TableRead.Edge.Read";
    retained_pair_requires_first("TableRead.Edge.First") =>
        "missing EndpointSpec declaration TableRead.Edge.First";
    retained_pair_requires_last("TableRead.Edge.Last") =>
        "missing EndpointSpec declaration TableRead.Edge.Last";
    retained_pair_requires_endpoint_law("TableRead.Edge.Law") =>
        "missing EndpointSpec declaration TableRead.Edge.Law";
    retained_pair_requires_gap_services("InsertRun.services") =>
        "missing GapCodeSpec declaration InsertRun.services";
    retained_pair_requires_gap_peeks("InsertRun.Peeks") =>
        "missing GapSpec declaration InsertRun.Peeks";
    retained_pair_requires_gap_rejection("InsertRun.Rejects") =>
        "missing GapSpec declaration InsertRun.Rejects";
    retained_pair_requires_gap_insertion("InsertRun.Inserted") =>
        "missing GapSpec declaration InsertRun.Inserted";
    retained_pair_requires_gap_law("InsertRun.Law") =>
        "missing GapSpec declaration InsertRun.Law";
    retained_pair_requires_resume_target("InsertRun.Resume.target") =>
        "missing ResumeSpec declaration InsertRun.Resume.target";
    retained_pair_requires_resume_cut("InsertRun.Resume.Restores") =>
        "missing ResumeSpec declaration InsertRun.Resume.Restores";
    retained_pair_requires_resume_publication("InsertRun.Resume.Published") =>
        "missing ResumeSpec declaration InsertRun.Resume.Published";
    retained_pair_requires_resume_law("InsertRun.Resume.Law") =>
        "missing ResumeSpec declaration InsertRun.Resume.Law";
    retained_pair_requires_mutable_instances("MutCursor.Both") =>
        "missing MutLinkSpec declaration MutCursor.Both";
    retained_pair_requires_mutable_return("MutCursor.resume") =>
        "missing MutCallSpec declaration MutCursor.resume";
    retained_pair_requires_mutable_runs("MutCursor.Run") =>
        "missing MutRunSpec declaration MutCursor.Run";
    retained_pair_requires_mutable_errors("MutCursor.Blocked") =>
        "missing MutStateSpec declaration MutCursor.Blocked";
    retained_pair_requires_mutable_finalization("MutCursor.Finished") =>
        "missing MutStateSpec declaration MutCursor.Finished";
    retained_pair_requires_consumed_header("MutCursor.Consumed") =>
        "missing MutStateSpec declaration MutCursor.Consumed";
    retained_pair_requires_mutable_wrappers("MutCursor.Wrappers") =>
        "missing MutWrapperSpec declaration MutCursor.Wrappers";
    retained_pair_requires_mutable_opening("MutCursor.Opening") =>
        "missing MutTreeSpec declaration MutCursor.Opening";
    retained_pair_requires_mutable_path("MutCursor.Path") =>
        "missing MutTreeSpec declaration MutCursor.Path";
    retained_pair_requires_mutable_advance("MutCursor.Adjacent") =>
        "missing MutVisitSpec declaration MutCursor.Adjacent";
    retained_pair_requires_mutable_lease("MutCursor.Delivers") =>
        "missing MutReadSpec declaration MutCursor.Delivers";
    retained_pair_requires_mutable_removal("MutCursor.Removing") =>
        "missing MutDeleteSpec declaration MutCursor.Removing";
    retained_pair_requires_mutable_removed_key("MutCursor.KeyReads") =>
        "missing MutDeleteSpec declaration MutCursor.KeyReads";
    retained_pair_requires_mutable_install("MutCursor.Applied") =>
        "missing MutDeleteSpec declaration MutCursor.Applied";
    retained_pair_requires_mutable_reseek("MutCursor.Deleted") =>
        "missing MutDeleteSpec declaration MutCursor.Deleted";
    retained_pair_requires_mutable_anchor("MutCursor.Anchored") =>
        "missing MutHomeSpec declaration MutCursor.Anchored";
    retained_pair_requires_mutable_pending_gap("MutCursor.OpenedRun") =>
        "missing MutNeighborSpec declaration MutCursor.OpenedRun";
    retained_pair_requires_mutable_open_run("MutCursor.Normalizing") =>
        "missing MutNeighborSpec declaration MutCursor.Normalizing";
    retained_pair_requires_mutable_locals("MutCursor.overlay") =>
        "missing MutFrameSpec declaration MutCursor.overlay";
    retained_pair_requires_mutable_splice("MutCursor.Spliced") =>
        "missing MutBatchSpec declaration MutCursor.Spliced";
    retained_pair_requires_mutable_resume("MutCursor.ResumeAt") =>
        "missing MutFlushSpec declaration MutCursor.ResumeAt";
    retained_pair_requires_mutable_loss("MutCursor.LostRun") =>
        "missing MutFlushSpec declaration MutCursor.LostRun";
    retained_pair_requires_mutable_flush("MutCursor.Flushing") =>
        "missing MutFlushSpec declaration MutCursor.Flushing";
    retained_pair_requires_mutable_window("MutCursor.Window") =>
        "missing MutPushSpec declaration MutCursor.Window";
    retained_pair_requires_mutable_ready("MutCursor.Ready") =>
        "missing MutPushSpec declaration MutCursor.Ready";
    retained_pair_requires_mutable_allocation("MutCursor.Allocation") =>
        "missing MutServiceSpec declaration MutCursor.Allocation";
    retained_pair_requires_mutable_interruption("MutCursor.Interrupted") =>
        "missing MutServiceSpec declaration MutCursor.Interrupted";
    retained_pair_requires_mutable_recovery("MutCursor.Recovery") =>
        "missing MutServiceSpec declaration MutCursor.Recovery";
    retained_pair_requires_mutable_after_flush("MutCursor.afterFlush") =>
        "missing MutServiceSpec declaration MutCursor.afterFlush";
    retained_pair_requires_mutable_reversal("MutCursor.Source") =>
        "missing MutOfferSpec declaration MutCursor.Source";
    retained_pair_requires_mutable_offer("MutCursor.Offer") =>
        "missing MutOfferSpec declaration MutCursor.Offer";
    retained_pair_requires_mutable_put("MutCursor.Put") =>
        "missing MutInsertSpec declaration MutCursor.Put";
    retained_pair_requires_mutable_fault("MutCursor.InsertFault") =>
        "missing MutInsertSpec declaration MutCursor.InsertFault";
    retained_pair_requires_mutable_insert_map("MutCursor.InsertMap") =>
        "missing MutInsertSpec declaration MutCursor.InsertMap";
    retained_pair_requires_mutable_inserting("MutCursor.Inserting") =>
        "missing MutInsertSpec declaration MutCursor.Inserting";
    retained_pair_requires_mutable_owned_guard("MutCursor.OwnedRead") =>
        "missing MutPeekSpec declaration MutCursor.OwnedRead";
    retained_pair_requires_mutable_detached_seek("MutCursor.ReadSeek") =>
        "missing MutPeekSpec declaration MutCursor.ReadSeek";
    retained_pair_requires_mutable_detached_fault("MutCursor.DetachedFault") =>
        "missing MutPeekSpec declaration MutCursor.DetachedFault";
    retained_pair_requires_mutable_pending_peek("MutCursor.Peeking") =>
        "missing MutPeekSpec declaration MutCursor.Peeking";
    retained_pair_requires_mutable_installed_path("MutCursor.Located") =>
        "missing MutChangeSpec declaration MutCursor.Located";
    retained_pair_requires_mutable_changes("MutCursor.Changing") =>
        "missing MutChangeSpec declaration MutCursor.Changing";
    retained_pair_requires_mutable_close("MutCursor.Closing") =>
        "missing MutCloseSpec declaration MutCursor.Closing";
    retained_pair_requires_mutable_cleanup("MutCursor.CleanUp") =>
        "missing MutCloseSpec declaration MutCursor.CleanUp";
    retained_pair_requires_mutable_progress("MutCursor.Progress") =>
        "missing MutHistorySpec declaration MutCursor.Progress";
    retained_pair_requires_mutable_history("MutCursor.History") =>
        "missing MutHistorySpec declaration MutCursor.History";
    retained_pair_requires_mutable_replay("MutCursor.replay") =>
        "missing MutHistorySpec declaration MutCursor.replay";
    retained_pair_requires_mutable_exact("MutCursor.ExactlyOnce") =>
        "missing MutHistorySpec declaration MutCursor.ExactlyOnce";
    retained_pair_requires_mutable_sessions("MutCursor.Sessions") =>
        "missing MutHistorySpec declaration MutCursor.Sessions";
    retained_pair_requires_mutable_kept("MutCursor.Kept") =>
        "missing MutRecoverySpec declaration MutCursor.Kept";
    retained_pair_requires_mutable_extra("MutCursor.Extra") =>
        "missing MutRecoverySpec declaration MutCursor.Extra";
    retained_pair_requires_mutable_recovered("MutCursor.Recovered") =>
        "missing MutRecoverySpec declaration MutCursor.Recovered";
    retained_pair_requires_mutable_after_error("MutCursor.AfterError") =>
        "missing MutRecoverySpec declaration MutCursor.AfterError";
    retained_pair_requires_cursor_guard_decoder("MutCursor.decodeGuard") =>
        "missing MutGuardSpec declaration MutCursor.decodeGuard";
    retained_pair_requires_cursor_pair_decoder("MutCursor.decodePair") =>
        "missing MutGuardSpec declaration MutCursor.decodePair";
    retained_pair_requires_cursor_guard_law("MutCursor.GuardLaw") =>
        "missing MutGuardSpec declaration MutCursor.GuardLaw";
    retained_pair_requires_guard_reads("Update.Guard.Reads") =>
        "missing GuardExitSpec declaration Update.Guard.Reads";
    retained_pair_requires_guard_drops("Update.Guard.Drops") =>
        "missing GuardExitSpec declaration Update.Guard.Drops";
    retained_pair_requires_owned_build("TableRead.Owned.Build") =>
        "missing OwnedSpec declaration TableRead.Owned.Build";
    retained_pair_requires_owned_decoder("TableRead.Owned.inner") =>
        "missing OwnedSpec declaration TableRead.Owned.inner";
    retained_pair_requires_owned_read("TableRead.Owned.Read") =>
        "missing OwnedSpec declaration TableRead.Owned.Read";
    retained_pair_requires_owned_law("TableRead.Owned.Law") =>
        "missing OwnedSpec declaration TableRead.Owned.Law";
    retained_controller_pair_requires_range_named("Scan.Typed.Named") =>
        "missing TypedRangeSpec declaration Scan.Typed.Named";
    retained_controller_pair_requires_range_map_bound("Scan.Typed.mapBound") =>
        "missing TypedRangeSpec declaration Scan.Typed.mapBound";
    retained_controller_pair_requires_range_primitive("Scan.Typed.primitive") =>
        "missing TypedRangeSpec declaration Scan.Typed.primitive";
    retained_controller_pair_requires_range_body("Scan.Typed.body") =>
        "missing TypedRangeSpec declaration Scan.Typed.body";
    retained_controller_pair_requires_range_invoke("Scan.Typed.invoke") =>
        "missing TypedRangeSpec declaration Scan.Typed.invoke";
    retained_controller_pair_requires_range_encoded("Scan.Typed.Encoded") =>
        "missing TypedRangeSpec declaration Scan.Typed.Encoded";
    retained_controller_pair_requires_range_forward("Scan.Typed.Forward") =>
        "missing TypedRangeSpec declaration Scan.Typed.Forward";
    retained_controller_pair_requires_range_opens("Scan.Typed.Opens") =>
        "missing TypedRangeSpec declaration Scan.Typed.Opens";
    retained_controller_pair_requires_range_law("Scan.Typed.Law") =>
        "missing TypedRangeSpec declaration Scan.Typed.Law";
    retained_controller_pair_requires_range_constructed("Ordered.Constructed") =>
        "missing OrderedSpec declaration Ordered.Constructed";
    retained_controller_pair_requires_range_constructors("Ordered.Constructors") =>
        "missing OrderedSpec declaration Ordered.Constructors";
    retained_controller_pair_requires_key_encoding("Ordered.Encoding") =>
        "missing OrderedSpec declaration Ordered.Encoding";
    retained_controller_pair_requires_encoded_endpoint("Ordered.Encoding.bound") =>
        "missing OrderedSpec declaration Ordered.Encoding.bound";
    retained_controller_pair_requires_typed_lower_bound("Ordered.Encoding.fromKey") =>
        "missing OrderedSpec declaration Ordered.Encoding.fromKey";
    retained_controller_pair_requires_typed_upper_bound("Ordered.Encoding.toKey") =>
        "missing OrderedSpec declaration Ordered.Encoding.toKey";
    retained_controller_pair_requires_encoded_row("Ordered.Encoding.entry") =>
        "missing OrderedSpec declaration Ordered.Encoding.entry";
    retained_controller_pair_requires_scan_domain("Ordered.Represents") =>
        "missing OrderedSpec declaration Ordered.Represents";
    retained_controller_pair_requires_half_open_interval("Ordered.interval") =>
        "missing OrderedSpec declaration Ordered.interval";
    retained_controller_pair_requires_typed_scan("Ordered.Bounds") =>
        "missing OrderedSpec declaration Ordered.Bounds";
    retained_controller_pair_requires_wrapper_counter("Update.Machine.FrameClock") =>
        "missing ForwardFrameSpec declaration Update.Machine.FrameClock";
    retained_controller_pair_requires_return_counter("Update.Descent.Versioned.Counted") =>
        "missing VersionedSpec declaration Update.Descent.Versioned.Counted";
    retained_controller_pair_requires_worker_early_read("Update.Machine.StoreFlow.Written") =>
        "missing StoreFlowSpec declaration Update.Machine.StoreFlow.Written";
    retained_controller_pair_requires_worker_transfer("Update.Machine.StoreFlow.Cross") =>
        "missing StoreFlowSpec declaration Update.Machine.StoreFlow.Cross";
    retained_controller_pair_requires_worker_live_fields("Update.Machine.StoreFlow.Rules") =>
        "missing VersionedSpec declaration Update.Machine.StoreFlow.Rules";
    retained_controller_pair_requires_worker_reads("EditCheck.written") =>
        "missing StoreCheckSpec declaration EditCheck.written";
    retained_controller_pair_requires_worker_end("EditCheck.Worker.emptyExit") =>
        "missing StoreCheckSpec declaration EditCheck.Worker.emptyExit";
    retained_controller_pair_requires_worker_links("EditCheck.Worker.links") =>
        "missing StoreCheckSpec declaration EditCheck.Worker.links";
    retained_controller_pair_requires_worker_leave("EditCheck.Worker.leave") =>
        "missing EditCheckSpec declaration EditCheck.Worker.leave";
    retained_controller_pair_requires_wrapper_loans("Update.Machine.Memory.Receiver.loans") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.Receiver.loans";
    retained_controller_pair_requires_engine_operands("Update.Machine.Engine.operands") =>
        "missing MachineRunSpec declaration Update.Machine.Engine.operands";
    retained_controller_pair_requires_sequential_operands("Update.Machine.argumentsV2") =>
        "missing MachineRunSpec declaration Update.Machine.argumentsV2";
    retained_controller_pair_requires_tagged_operands("Update.Machine.argumentsTb") =>
        "missing MachineRunSpec declaration Update.Machine.argumentsTb";
    retained_controller_pair_requires_wrapper_arguments("Update.Machine.Memory.fromOperands") =>
        "missing LiveReadSpec declaration Update.Machine.Memory.fromOperands";
    retained_controller_pair_requires_wrapper_constructor("Update.Machine.Memory.fromLocal") =>
        "missing LiveReadSpec declaration Update.Machine.Memory.fromLocal";
    retained_controller_pair_requires_wrapper_memory("Update.Machine.Memory.localValue") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.localValue";
    retained_controller_pair_requires_wrapper_pair("Update.Machine.Memory.pairValue") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.pairValue";
    retained_controller_pair_requires_wrapper_slots("Update.Machine.Memory.selectSlot") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.selectSlot";
    retained_controller_pair_requires_wrapper_result("Update.Machine.Memory.fromFrame") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.fromFrame";
    retained_controller_pair_requires_wrapper_control_source("Update.Machine.Caller.FrameSource") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.FrameSource";
    retained_controller_pair_requires_wrapper_choice("Update.Machine.Caller.choice") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.choice";
    retained_controller_pair_requires_wrapper_scalar("Update.Machine.Caller.sameDiscr") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.sameDiscr";
    retained_controller_pair_requires_wrapper_switch("Update.Machine.Caller.checkSwitch") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.checkSwitch";
    retained_controller_pair_requires_suspended("Update.Machine.Engine.suspended") =>
        "missing MachineRunSpec declaration Update.Machine.Engine.suspended";
    retained_controller_pair_requires_suspended_tb("Update.Machine.suspendedTb") =>
        "missing MachineRunSpec declaration Update.Machine.suspendedTb";
    retained_controller_pair_requires_local_step("EditCheck.Worker.localStep") =>
        "missing EditAdvanceSpec declaration EditCheck.Worker.localStep";
    retained_controller_pair_requires_worker_switch("Update.Machine.Caller.workerSwitch") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.workerSwitch";
    retained_controller_pair_requires_case_source("EditCheck.Case.source") =>
        "missing EditFrameSpec declaration EditCheck.Case.source";
    retained_controller_pair_requires_control_evidence("EditCheck.Case.control") =>
        "missing EditFrameSpec declaration EditCheck.Case.control";
    retained_controller_pair_requires_call_path("EditCheck.Case.trail") =>
        "missing EditFrameSpec declaration EditCheck.Case.trail";
    retained_controller_pair_requires_worker_callback("EditCheck.callback") =>
        "missing EditFrameSpec declaration EditCheck.callback";
    retained_controller_pair_requires_worker_release("EditCheck.release") =>
        "missing EditFrameSpec declaration EditCheck.release";
    retained_controller_pair_requires_header_page_val("Update.Machine.Header.Fields.pageVal") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.pageVal";
    retained_controller_pair_requires_header_sum_val("Update.Machine.Header.Fields.sumVal") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.sumVal";
    retained_controller_pair_requires_header_count_val("Update.Machine.Header.Fields.countVal") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.countVal";
    retained_controller_pair_requires_header_valid("Update.Machine.Header.Fields.valid") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.valid";
    retained_controller_pair_requires_header_initial("Update.Machine.Header.Fields.initial") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.initial";
    retained_controller_pair_requires_header_args("Update.Machine.Header.Fields.args") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.Fields.args";
    retained_controller_pair_requires_header_unpack("Update.Machine.Header.unpack") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.unpack";
    retained_controller_pair_requires_header_returned("Update.Machine.Header.returned") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.returned";
    retained_controller_pair_requires_header_observed("Update.Machine.Header.observed") =>
        "missing HeaderFrameSpec declaration Update.Machine.Header.observed";
    retained_controller_pair_requires_worker_resume("Update.Descent.Versioned.Resume") =>
        "missing VersionedSpec declaration Update.Descent.Versioned.Resume";
    retained_controller_pair_requires_parked("Update.Machine.Caller.parked") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.parked";
    retained_controller_pair_requires_wrapper_transfers("Update.Machine.Caller.FrameLocal") =>
        "missing ReturnFrameSpec declaration Update.Machine.Caller.FrameLocal";
    retained_controller_pair_requires_wrapper_destination_rule(
        "Update.Machine.Caller.WrapperStore.Destination"
    ) =>
        "missing WrapperStoreSpec declaration Update.Machine.Caller.WrapperStore.Destination";
    retained_controller_pair_requires_wrapper_destination_check("EditCheck.destination") =>
        "missing WrapperCheckSpec declaration EditCheck.destination";
    retained_controller_pair_requires_wrapper_links("Update.Machine.Caller.WrapperStore.Links") =>
        "missing WrapperStoreSpec declaration Update.Machine.Caller.WrapperStore.Links";
    retained_controller_pair_requires_wrapper_input("Update.Machine.Caller.WrapperStore.Read") =>
        "missing WrapperStoreSpec declaration Update.Machine.Caller.WrapperStore.Read";
    retained_controller_pair_requires_wrapper_frame("Update.Machine.Caller.WrapperStore.Kept") =>
        "missing WrapperStoreSpec declaration Update.Machine.Caller.WrapperStore.Kept";
    retained_controller_pair_requires_wrapper_observation("EditCheck.assigned") =>
        "missing WrapperCheckSpec declaration EditCheck.assigned";
    retained_controller_pair_requires_wrapper_across("EditCheck.checkAcross") =>
        "missing WrapperCheckSpec declaration EditCheck.checkAcross";
    retained_controller_pair_requires_source_live("Update.Machine.Memory.Source.live") =>
        "missing PublicLoanSpec declaration Update.Machine.Memory.Source.live";
    retained_controller_pair_requires_source_agrees("Update.Machine.Memory.Source.agrees") =>
        "missing PublicLoanSpec declaration Update.Machine.Memory.Source.agrees";
    retained_controller_pair_requires_read_with("Update.Machine.Memory.readWith") =>
        "missing PublicLoanSpec declaration Update.Machine.Memory.readWith";
    retained_controller_pair_requires_live("Update.Machine.Memory.live") =>
        "missing PublicLoanSpec declaration Update.Machine.Memory.live";
    retained_controller_pair_requires_agrees("Update.Machine.Memory.agrees") =>
        "missing PublicLoanSpec declaration Update.Machine.Memory.agrees";
    retained_controller_pair_requires_destination("Update.Machine.Memory.destination") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.destination";
    retained_controller_pair_requires_check("EditCheck.Worker.check") =>
        "missing EditCheckSpec declaration EditCheck.Worker.check";
    retained_controller_pair_requires_returned("EditCheck.Worker.returned") =>
        "missing EditCheckSpec declaration EditCheck.Worker.returned";
    retained_controller_pair_requires_report("EditCheck.Worker.report") =>
        "missing EditCheckSpec declaration EditCheck.Worker.report";
    retained_controller_pair_requires_scheduled_case("EditCheck.Worker.t") =>
        "missing EditAdvanceSpec declaration EditCheck.Worker.t";
    retained_controller_pair_requires_confirms("Update.Table.confirms") =>
        "missing TableRunSpec declaration Update.Table.confirms";
    retained_controller_pair_requires_loan_input("Update.Machine.Memory.inputBytes") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.inputBytes";
    retained_controller_pair_requires_loan_page("Update.Machine.Memory.writableImage") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.writableImage";
    retained_controller_pair_requires_loan_span("Update.Machine.Memory.exclusive") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.exclusive";
    retained_controller_pair_requires_loan_queue("Update.Machine.Memory.Receiver.queue") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.Receiver.queue";
    retained_controller_pair_requires_loan_cleanup("Update.Machine.Memory.Receiver.cleanup") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.Receiver.cleanup";
    retained_controller_pair_requires_loan_encoding("Update.Machine.Memory.encodedValue") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.encodedValue";
    retained_controller_pair_requires_deletion_operands("Update.Machine.Memory.Receiver.remove") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.Receiver.remove";
    retained_controller_pair_requires_deletion_pinned("Update.Machine.Memory.Removal.pinned") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.pinned";
    retained_controller_pair_requires_deletion_layout("Update.Machine.Memory.Removal.pairType") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.pairType";
    retained_controller_pair_requires_deletion_page("Update.Machine.Memory.Removal.number") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.number";
    retained_controller_pair_requires_deletion_vectors("Update.Machine.Memory.Removal.elements") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.elements";
    retained_controller_pair_requires_deletion_selection(
        "Update.Machine.Memory.Removal.selection"
    ) =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.selection";
    retained_controller_pair_requires_deletion_worker("Update.Machine.Memory.Removal.worker") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.worker";
    retained_controller_pair_requires_deletion_result("Update.Machine.Memory.Removal.result") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.result";
    retained_controller_pair_requires_deletion_reply("Update.Machine.Memory.Removal.reply") =>
        "missing RemovalReadSpec declaration Update.Machine.Memory.Removal.reply";
    retained_controller_pair_requires_insertion_row("Update.Machine.Memory.atRow") =>
        "missing ReturnReadSpec declaration Update.Machine.Memory.atRow";
    retained_controller_pair_requires_insertion_tracker("Update.Machine.Memory.Receiver.payload") =>
        "missing ReceiverSpec declaration Update.Machine.Memory.Receiver.payload";
    retained_controller_pair_requires_insertion_queue(
        "Update.Machine.Memory.Insertion.View.leafBuilderAt"
    ) =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.View.leafBuilderAt";
    retained_controller_pair_requires_insertion_children(
        "Update.Machine.Memory.Insertion.View.branchBuilderAt"
    ) =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.View.branchBuilderAt";
    retained_controller_pair_requires_insertion_keys(
        "Update.Machine.Memory.Insertion.borrowedKey"
    ) =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.borrowedKey";
    retained_controller_pair_requires_insertion_split("Update.Machine.Memory.Insertion.split") =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.split";
    retained_controller_pair_requires_insertion_reply(
        "Update.Machine.Memory.Insertion.View.reply"
    ) =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.View.reply";
    retained_controller_pair_requires_insertion_span(
        "Update.Machine.Memory.Insertion.View.fresh"
    ) =>
        "missing InsertionReadSpec declaration Update.Machine.Memory.Insertion.View.fresh";
    retained_controller_pair_requires_insertion_worker(
        "Update.Machine.Memory.Insertion.View.worker"
    ) =>
        "missing InsertionCallSpec declaration Update.Machine.Memory.Insertion.View.worker";
    retained_controller_pair_requires_insertion_singleton(
        "Update.Machine.Memory.Insertion.View.singleton"
    ) =>
        "missing InsertionCallSpec declaration Update.Machine.Memory.Insertion.View.singleton";
    retained_controller_pair_requires_insertion_parent(
        "Update.Machine.Memory.Insertion.View.parent"
    ) =>
        "missing InsertionCallSpec declaration Update.Machine.Memory.Insertion.View.parent";
    retained_controller_pair_requires_insertion_args("Update.Machine.Memory.Insertion.View.args") =>
        "missing InsertionCallSpec declaration Update.Machine.Memory.Insertion.View.args";
    retained_controller_pair_requires_finisher_labels("Update.Machine.Memory.Finish.event") =>
        "missing FinishReadSpec declaration Update.Machine.Memory.Finish.event";
    retained_controller_pair_requires_finisher_snapshot("Update.Machine.Memory.Finish.snapshot") =>
        "missing FinishReadSpec declaration Update.Machine.Memory.Finish.snapshot";
    retained_controller_pair_requires_finisher_builder("Update.Machine.Memory.Finish.builder") =>
        "missing FinishReadSpec declaration Update.Machine.Memory.Finish.builder";
    retained_controller_pair_requires_finisher_leaf("Update.Machine.Memory.Finish.leafCall") =>
        "missing FinishReadSpec declaration Update.Machine.Memory.Finish.leafCall";
    retained_controller_pair_requires_finisher_branch("Update.Machine.Memory.Finish.branchCall") =>
        "missing FinishReadSpec declaration Update.Machine.Memory.Finish.branchCall";
    retained_controller_pair_requires_finisher_arguments("Update.Machine.Memory.Finish.called") =>
        "missing FinishObserveSpec declaration Update.Machine.Memory.Finish.called";
    retained_controller_pair_requires_finisher_handle("Update.Machine.Memory.Finish.sameHandle") =>
        "missing FinishObserveSpec declaration Update.Machine.Memory.Finish.sameHandle";
    retained_controller_pair_requires_finisher_issued("Update.Machine.Memory.Finish.produced") =>
        "missing FinishObserveSpec declaration Update.Machine.Memory.Finish.produced";
    retained_controller_pair_requires_finisher_continuation(
        "Update.Machine.Memory.Finish.follows"
    ) =>
        "missing FinishObserveSpec declaration Update.Machine.Memory.Finish.follows";
    retained_controller_pair_requires_finisher_record("Update.Machine.Memory.Finish.record") =>
        "missing FinishObserveSpec declaration Update.Machine.Memory.Finish.record";
    retained_controller_pair_requires_table_work("Update.Table.issue") =>
        "missing TableSpec declaration Update.Table.issue";
    retained_controller_pair_requires_table_checker("Update.Table.validates") =>
        "missing TableRunSpec declaration Update.Table.validates";
    retained_controller_pair_requires_table_call("Update.Table.invocation") =>
        "missing TableRunSpec declaration Update.Table.invocation";
    retained_controller_pair_requires_table_release("Update.Table.Checked") =>
        "missing TableRunSpec declaration Update.Table.Checked";
    retained_controller_pair_requires_caller_entry("Update.Machine.Caller.Connected") =>
        "missing ReturnWorkerSpec declaration Update.Machine.Caller.Connected";
    retained_controller_pair_requires_service_boundary("Update.Machine.Caller.External") =>
        "missing ReturnWorkerSpec declaration Update.Machine.Caller.External";
    retained_controller_pair_requires_caller_service("Update.Machine.Caller.ByService") =>
        "missing ReturnWorkerSpec declaration Update.Machine.Caller.ByService";
    retained_controller_pair_requires_entry_publications("Update.Machine.Publications.Connected") =>
        "missing PublicationsSpec declaration Update.Machine.Publications.Connected";
    retained_controller_pair_requires_table_service_call("Update.Table.ServiceCall") =>
        "missing TableRunSpec declaration Update.Table.ServiceCall";
    retained_controller_pair_requires_installed_handler("Update.Table.Invocation.serviceCall") =>
        "missing TableRunSpec declaration Update.Table.Invocation.serviceCall";
    retained_controller_pair_requires_service_outcome("Update.Table.Outcome") =>
        "missing TableRunSpec declaration Update.Table.Outcome";
    retained_controller_pair_requires_guard_drop("Update.Table.GuardDrop") =>
        "missing TableRunSpec declaration Update.Table.GuardDrop";
    retained_controller_pair_requires_guard_span("Update.Guard.payload") =>
        "missing GuardExitSpec declaration Update.Guard.payload";
    retained_controller_pair_requires_quiet_drop("Update.Guard.Quiet") =>
        "missing GuardExitSpec declaration Update.Guard.Quiet";
    retained_controller_pair_requires_erase_events("Update.Guard.erase") =>
        "missing GuardExitSpec declaration Update.Guard.erase";
    retained_controller_pair_requires_erased_image("Update.Guard.erased") =>
        "missing GuardPublishSpec declaration Update.Guard.erased";
    retained_controller_pair_requires_single_erase_plan("EraseTrace.SinglePlan") =>
        "missing EraseTraceSpec declaration EraseTrace.SinglePlan";
    retained_controller_pair_requires_erased_entry("TreeFlow.entryAt") =>
        "missing SingleFlowSpec declaration TreeFlow.entryAt";
    retained_controller_pair_requires_pending_leaf("Update.Guard.Pending") =>
        "missing GuardPublishSpec declaration Update.Guard.Pending";
    retained_controller_pair_requires_guard_readback("Update.Table.Readback") =>
        "missing TableRunSpec declaration Update.Table.Readback";
    retained_controller_pair_requires_table_abi("Update.Table.Connected") =>
        "missing TableRunSpec declaration Update.Table.Connected";
    retained_controller_pair_requires_table_service("Update.Table.ByService") =>
        "missing TableRunSpec declaration Update.Table.ByService";
    retained_controller_pair_checks_on_history("Update.Descent.Versioned.OnHistory") =>
        "missing VersionedSpec declaration Update.Descent.Versioned.OnHistory";
    retained_controller_pair_checks_from_history("Update.Table.FromHistory") =>
        "missing TableRunSpec declaration Update.Table.FromHistory";
    retained_controller_pair_checks_by_history("Update.Table.ByHistory") =>
        "missing TableRunSpec declaration Update.Table.ByHistory";
    retained_controller_pair_requires_edit_value_comparison("EditCheck.sameValue") =>
        "missing EditDataSpec declaration EditCheck.sameValue";
    retained_controller_pair_requires_edit_argument_comparison("EditCheck.compare") =>
        "missing EditDataSpec declaration EditCheck.compare";
    retained_controller_pair_requires_issued_route("Update.Publish.Route.issued") =>
        "missing PublishDeleteSpec declaration Update.Publish.Route.issued";
    retained_controller_pair_requires_repair_grant("Update.Publish.repairCall") =>
        "missing PublishRepairSpec declaration Update.Publish.repairCall";
    retained_controller_pair_requires_root_writer("Update.Table.ByRoot") =>
        "missing TableRunSpec declaration Update.Table.ByRoot";
    retained_controller_pair_requires_finisher_trace("Update.Descent.Finisher.Seen") =>
        "missing FinisherSpec declaration Update.Descent.Finisher.Seen";
    retained_controller_pair_requires_edge_decoder("Update.Machine.Layout.valid") =>
        "missing MachineStepSpec declaration Update.Machine.Layout.valid";
    retained_controller_pair_requires_physical_replay("Update.Descent.Physical.Law") =>
        "missing PhysicalSpec declaration Update.Descent.Physical.Law";
    retained_controller_pair_requires_helper_law("Update.Descent.Blocks.Law") =>
        "missing BlocksRuleSpec declaration Update.Descent.Blocks.Law";
}

#[test]
#[should_panic(expected = "missing BlocksSpec declaration Update.Descent.Blocks.Inspect")]
fn retained_controller_pair_checks_declaring_module() {
    revise_ordered_receipt(|receipt| {
        let declarations = receipt["audit"]["specificationClosure"].as_array_mut().unwrap();
        let entry = declarations
            .iter_mut()
            .find(|entry| entry["name"] == "Update.Descent.Blocks.Inspect")
            .unwrap();
        entry["module"] = json!("BlocksReplay");
    });
}

#[test]
#[should_panic(expected = "duplicate declaration Ordered.specs")]
fn retained_controller_pair_rejects_duplicate_declarations() {
    revise_ordered_receipt(|receipt| {
        let declarations = receipt["audit"]["specificationClosure"].as_array_mut().unwrap();
        declarations.push(json!({"module": "OrderedSpec", "name": "Ordered.specs"}));
    });
}

#[test]
#[should_panic(expected = "unexpected program ExtraMir.program in Ordered.specs")]
fn retained_controller_pair_checks_program_set() {
    revise_ordered_receipt(|receipt| {
        let declarations = receipt["audit"]["specificationClosure"].as_array_mut().unwrap();
        declarations.push(json!({"module": "ExtraMir", "name": "ExtraMir.program"}));
    });
}

#[test]
#[should_panic(expected = "retained mutator receipt changed")]
fn retained_controller_pair_rejects_replaced_receipt() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), false, "c");
    fs::write(dir.path().join("mutator.receipt.json"), b"{}").unwrap();
    retained_controller(dir.path(), true, "c");
}

#[test]
#[should_panic(expected = "reading retained receipt")]
fn retained_controller_pair_rejects_missing_receipt() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), true, "c");
    fs::remove_file(dir.path().join("ordered.receipt.json")).unwrap();
    retained_controller(dir.path(), false, "c");
}

#[test]
#[should_panic(expected = "retained controller summary changed")]
fn retained_controller_pair_recomputes_sources() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), true, "c");
    let path = dir.path().join("ordered.contracts.json");
    let mut report: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    report["controller"]["common_sources_sha256"] = json!("f".repeat(64));
    fs::write(path, serde_json::to_vec(&report).unwrap()).unwrap();
    retained_controller(dir.path(), false, "c");
}

#[test]
#[should_panic(expected = "controller receipts disagree")]
fn retained_controller_pair_rejects_a_different_source() {
    let dir = tempfile::TempDir::new().unwrap();
    retained_controller(dir.path(), false, "c");
    retained_controller(dir.path(), true, "d");
}

#[test]
#[should_panic(expected = "controller receipts disagree")]
fn mismatched_controller_inputs_fail() {
    let pair = std::sync::OnceLock::new();
    let original = serde_json::json!({"common_sources_sha256": "aa"});
    compare_controller(&pair, &original);
    compare_controller(&pair, &original);
    compare_controller(&pair, &serde_json::json!({"common_sources_sha256": "ab"}));
}
