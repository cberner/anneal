// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Opt-in captures and selected-unit proofs at a fixed redb revision.

use std::{
    fs,
    path::{Component, Path, PathBuf},
    process::Command,
};

use anneal_testkit::VerifyReceipt;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

use crate::common::{run_request, run_request_with_args, tools};

fn stage_redb() -> (TempDir, Value) {
    let input = PathBuf::from(std::env::var_os("ANNEAL_TEST_REDB").expect("redb checkout"));
    let dir = TempDir::new().unwrap();
    let request: Value =
        serde_json::from_str(include_str!("../fixtures/profile_v2_occupancy/redb.json")).unwrap();

    // Detect local edits before invoking the verifier. Hash each staged
    // file in request order, prefixed by its NUL-terminated relative path
    // and its little-endian 64-bit length.
    let mut digest = Sha256::new();
    for file in request["compilation"]["source_files"].as_array().unwrap() {
        let name = file.as_str().unwrap();
        let path = Path::new(name);
        assert!(
            path.starts_with("src") && path.components().all(|c| matches!(c, Component::Normal(_)))
        );
        let bytes = fs::read(input.join(path)).unwrap();
        digest.update(name.as_bytes());
        digest.update([0]);
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(&bytes);
        let dest = dir.path().join(path);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(dest, bytes).unwrap();
    }
    assert_eq!(
        format!("{:x}", digest.finalize()),
        "6575f3992e712e27abf377b74750d3b620dfb5e64847bdabe85f60b2a7d1aafe",
        "expected unmodified redb sources at c64caaa"
    );
    (dir, request)
}

fn selected_bodies(dir: &TempDir, request: &Value, spec: &str, proof: &str, count: usize) -> Value {
    fs::write(dir.path().join("Spec.lean"), spec).unwrap();
    fs::write(dir.path().join("Proof.lean"), proof).unwrap();
    let ok = run_request(dir.path(), "redb", request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.MirSemantics.UnitTheoremV2");
    assert_eq!(receipt.selected.as_array().unwrap().len(), count);
    receipt.selected.clone()
}

fn verify_unit(dir: &TempDir, request: &Value, spec: &str, proof: &str, count: usize) {
    let results = selected_bodies(dir, request, spec, proof, count);
    let selected = results.as_array().unwrap();
    for root in request["scope"]["roots"].as_array().unwrap() {
        assert!(selected.iter().any(|body| &body["path"] == root), "missing {root}");
    }
    if let Some(instances) = request["scope"]["instantiations"].as_array() {
        for instance in instances {
            let path = instance["path"].as_str().unwrap();
            let args = instance["args"].as_array().unwrap();
            let types: Vec<_> = args.iter().map(|ty| ty.as_str().unwrap()).collect();
            let root = format!("{path}::<{}>", types.join(", "));
            assert!(selected.iter().any(|body| body["path"] == root), "missing {root}");
        }
    }
}

/// Apply the same proof to four selected bodies in the no_std redb library.
/// The other redb functions remain outside this unit's verification claim.
///
/// To reproduce directly with the pinned source in a local clone, run
///
/// ```sh
/// unit=$(mktemp -d)
/// pin=c64caaa41b960e0daa5bb3e06e91f88387c39dda
/// git -C "$ANNEAL_TEST_REDB" archive "$pin" src | tar -x -C "$unit"
/// cd tests/cargo-anneal/tests/fixtures/profile_v2_occupancy
/// cp Spec.lean Proof.lean redb.json "$unit"
/// cargo anneal verify --request "$unit/redb.json"
/// ```
pub(crate) fn verifies_pinned_redb_leaf_occupancy() {
    let (dir, request) = stage_redb();
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_occupancy/Spec.lean"),
        include_str!("../fixtures/profile_v2_occupancy/Proof.lean"),
        4,
    );
}

fn tree_borrows_capture(dir: &TempDir, request: &Value) -> Command {
    let tools = tools();
    let mut cmd = Command::new(tools.capture.as_ref().expect("capture driver"));
    cmd.current_dir(dir.path())
        .args(["capture", "--sysroot"])
        .arg(&tools.sysroot)
        .args(["--crate-name", "redb", "--crate-root", "src/lib.rs", "--edition", "2024"])
        .args(["--target", "x86_64-unknown-linux-gnu", "--panic", "abort", "--overflow-checks"])
        .args(["--experimental-tree-borrows", "--out-dir", "capture"]);
    for source in request["compilation"]["source_files"].as_array().unwrap() {
        cmd.args(["--source-file", source.as_str().unwrap()]);
    }
    cmd
}

/// Check a pinned Tree Borrows unit and a one-bit change to its encoding
/// formula. Rehash the changed specification to require proof rejection
/// after the source-closure check.
fn check_page_encoding(
    name: &str,
    roots: &[&str],
    spec: &str,
    surface: &str,
    proof: &[(&str, &str)],
    mutation: (&str, &str),
) {
    let (dir, mut request) = stage_redb();
    request["compilation"]["experimental_tree_borrows"] = json!(true);
    request["scope"]["roots"] = json!(roots);
    let golden = "spec-surface.golden.json";
    let mut closure: Value = serde_json::from_str(surface).unwrap();
    fs::write(dir.path().join(golden), serde_json::to_vec_pretty(&closure).unwrap()).unwrap();

    let mut sources = Vec::new();
    for (module, content) in std::iter::once(("Spec", spec)).chain(proof.iter().copied()) {
        let path = format!("{module}.lean");
        let role = if module == "Spec" { "specification" } else { "proof" };
        fs::write(dir.path().join(&path), content).unwrap();
        sources.push(json!({"module": module, "path": path, "role": role}));
    }
    request["proof"] = json!({
        "source_root": ".",
        "specification": "Spec.specs",
        "theorem": "Proof.verify",
        "sources": sources,
        "spec_closure": golden,
    });
    let args = &["--child-timeout-secs", "2400", "--lean-memory-mb", "4096"];
    let ok = run_request_with_args(dir.path(), name, &request, args);
    ok.expect_ok("selected_unit_verified");
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.Framework.UnitMirEnvelopeTheorem");
    let selected = receipt.selected.as_array().unwrap();
    assert_eq!(selected.len(), roots.len());
    for &path in roots {
        assert!(selected.iter().any(|entry| entry["path"] == path), "missing {path}");
    }

    let wrong = spec.replace(mutation.0, mutation.1);
    assert_ne!(spec, wrong);
    fs::write(dir.path().join("Spec.lean"), &wrong).unwrap();
    let descriptor = &mut closure["root_spec_module"];
    descriptor["sha256"] = json!(format!("{:x}", Sha256::digest(wrong.as_bytes())));
    descriptor["lines"] = json!(wrong.lines().collect::<Vec<_>>());
    fs::write(dir.path().join(golden), serde_json::to_vec_pretty(&closure).unwrap()).unwrap();
    run_request_with_args(dir.path(), "wrong-shift", &request, args).expect_proof_failed();
}

/// The mutator replaces its root through BtreeHeader::new. Preserve
/// the page, checksum and row count. Also check PageNumber construction
/// and all eight bytes written to a parent page, including masked inputs.
pub(crate) fn verifies_pinned_redb_header() {
    check_page_encoding(
        "tree-header",
        &[
            "tree_store::btree_base::BtreeHeader::new",
            "tree_store::page_store::base::PageNumber::new",
            "tree_store::page_store::base::PageNumber::to_le_bytes",
        ],
        include_str!("header/Spec.lean"),
        include_str!("header/spec-surface.golden.json"),
        &[
            ("RootBits", include_str!("header/RootBits.lean")),
            ("RootCast", include_str!("header/RootCast.lean")),
            ("RootCombine", include_str!("header/RootCombine.lean")),
            ("RootCommon", include_str!("header/RootCommon.lean")),
            ("RootEmit", include_str!("header/RootEmit.lean")),
            ("RootExtract", include_str!("header/RootExtract.lean")),
            ("RootHeader", include_str!("header/RootHeader.lean")),
            ("RootInput", include_str!("header/RootInput.lean")),
            ("RootNumber", include_str!("header/RootNumber.lean")),
            ("RootResult", include_str!("header/RootResult.lean")),
            ("RootWire", include_str!("header/RootWire.lean")),
            ("Proof", include_str!("header/Proof.lean")),
        ],
        ("Nat.mod o 32 * 576460752303423488", "Nat.mod o 32 * 288230376151711744"),
    );
}

const GET_PAGE_SIZE: &str = "tree_store::page_store::page_manager::PageAllocator::get_page_size";

fn check_capture(dir: &TempDir, cmd: Command, roots: usize, bodies: usize) {
    check_capture_with_query(dir, cmd, roots, bodies, None);
}

fn check_capture_with_query(
    dir: &TempDir,
    mut cmd: Command,
    roots: usize,
    bodies: usize,
    query: Option<usize>,
) {
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(result["status"], "captured");
    assert_eq!(result["selected_count"], roots);
    let captured: Value =
        serde_json::from_slice(&fs::read(dir.path().join("capture/capture.json")).unwrap())
            .unwrap();
    let selected = captured["program"]["bodies"].as_array().unwrap();
    assert_eq!(selected.len(), bodies);
    for (i, body) in selected.iter().enumerate() {
        assert_eq!(body["is_external"] == true, query == Some(i), "{body:?}");
    }
    if let Some(i) = query {
        assert_eq!(selected[i]["identity"], format!("rust-path-v1::{GET_PAGE_SIZE}"));
    }
}

/// Capture the real page writers, including both fixed and variable widths.
pub(crate) fn captures_pinned_redb_page_builders() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    let leaf = "tree_store::btree_base::RawLeafBuilder::<'a>";
    let branch = "tree_store::btree_base::RawBranchBuilder::<'b>";
    for builder in [leaf, branch] {
        for method in ["new", "required_bytes", "key_section_start", "key_end"] {
            cmd.arg("--select").arg(format!("{builder}::{method}"));
        }
    }
    for path in [
        format!("{leaf}::value_end"),
        format!("{leaf}::append"),
        format!("{branch}::write_first_page"),
        format!("{branch}::write_nth_key"),
        "tree_store::page_store::base::PageNumber::serialized_size".to_owned(),
        "tree_store::page_store::base::PageNumber::to_le_bytes".to_owned(),
    ] {
        cmd.arg("--select").arg(path);
    }
    check_capture(&dir, cmd, 14, 14);
    check_tb_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary", "Anneal/Redb/EncodedWrites"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbWriters", include_str!("RedbWriters.lean")),
        ],
    );

    // Include the forwarding callers. Each instantiation must keep
    // the same owner projection when it reborrows the builder.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    let owner = "tree_store::btree_base::LeafBuilder::<'a, 'b>";
    for name in ["push", "push_all_except_indexes", "push_all_except"] {
        cmd.arg("--select").arg(format!("{owner}::{name}"));
    }
    for key in ["u64", "&[u8]"] {
        let path =
            "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::push_all_except_deleted";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture(&dir, cmd, 5, 16);
    check_tb_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[("RedbTb", include_str!("RedbTb.lean")), ("RedbPairs", include_str!("RedbPairs.lean"))],
    );
}

/// Check both the comparison predicate and the complete separator.
/// The fixed-width version uses the left key directly.
pub(crate) fn checks_pinned_redb_byte_separator() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.arg("--instantiate").arg(
        json!({"path":"tree_store::btree_base::branch_separator", "args":["&[u8]"]}).to_string(),
    );
    check_capture(&dir, cmd, 1, 5);
    let capture = dir.path().join("capture");
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    assert_eq!(
        manifest["program"]["bodies"][4]["identity"],
        "rust-path-v1::<&[u8] as types::Key>::separator::{closure#0}"
    );
    check_tb_lemmas(
        &capture,
        &["Anneal/MirWp/TbCalls", "Anneal/Redb/PrefixCompare"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbPredicate", include_str!("RedbPredicate.lean")),
            ("RedbSeparator", include_str!("RedbSeparator.lean")),
        ],
    );
}

/// Exercise calls to the raw sizing helpers through the actual buffer
/// owners. The allocator and page tracker are never projected.
pub(crate) fn checks_pinned_redb_builder_sizes() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for name in ["Leaf", "Branch"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::{name}Builder::<'a, 'b>::required_bytes"));
    }
    check_capture(&dir, cmd, 2, 5);
    check_tb_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbBuilders", include_str!("RedbBuilders.lean")),
        ],
    );

    // Allow exactly the page size service for the split decision.
    // Check the exact-fit threshold and minimum number of keys.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.args(["--assume-stub", GET_PAGE_SIZE]);
    for name in ["Leaf", "Branch"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::{name}Builder::<'a, 'b>::should_split"));
    }
    check_capture_with_query(&dir, cmd, 2, 8, Some(2));
    macro_rules! split {
        ($name:literal) => {
            ($name, include_str!(concat!("split/", $name, ".lean")))
        };
    }
    check_tb_lemmas(
        &dir.path().join("capture"),
        &["Anneal/MirWp/TbQueries", "Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            split!("QueryRun"),
            split!("SplitTest"),
            split!("SplitLeafSplit"),
            split!("SplitLeafSingleton"),
            split!("SplitBranchSplit"),
            split!("SplitBranchExact"),
            split!("SplitBranchPair"),
        ],
    );
}

/// Write a page number and its checksum through a borrowed owner.
/// Reallocation is outside the preallocated push contract.
pub(crate) fn checks_pinned_redb_child_updates() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for method in ["replace_child", "push_child", "to_single_child"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::BranchBuilder::<'a, 'b>::{method}"));
    }
    check_capture(&dir, cmd, 3, 3);
    check_tb_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbChildren", include_str!("RedbChildren.lean")),
        ],
    );
}

macro_rules! leaf {
    ($name:literal) => {
        ($name, include_str!(concat!("leaf/", $name, ".lean")))
    };
}

/// The same bodies have different definition and layout indices in
/// the standalone and combined captures. Only the indices vary.
fn retained_modules(ids: [(&'static str, &'static str); 2]) -> Vec<(&'static str, &'static str)> {
    macro_rules! retained {
        ($name:literal) => {
            ($name, include_str!(concat!("retained/", $name, ".lean")))
        };
    }
    vec![
        ids[0],
        ids[1],
        leaf!("ReadBase"),
        leaf!("LeafArray"),
        leaf!("LeafBase"),
        leaf!("ReadWidth"),
        leaf!("ReadTags"),
        leaf!("ReadPayload"),
        leaf!("ReadProject"),
        leaf!("LeafSection"),
        leaf!("LeafGetter"),
        leaf!("LeafStart"),
        leaf!("LeafTags"),
        leaf!("LeafBounds"),
        leaf!("LeafSlice"),
        leaf!("LeafGet"),
        leaf!("LeafReadBytes"),
        leaf!("ReadOffset"),
        leaf!("LeafEnd"),
        leaf!("LeafWidths"),
        leaf!("ReadFrame"),
        leaf!("ReadRoots"),
        leaf!("LeafEntry"),
        leaf!("LeafFrame"),
        ("LeafGrow", include_str!("search/LeafGrow.lean")),
        ("Advance", include_str!("search/Advance.lean")),
        retained!("RetPage"),
        retained!("RetStates"),
        retained!("RetCount"),
        retained!("RetPayload"),
        retained!("RetSlice"),
        retained!("RetLen"),
        retained!("RetGet"),
        retained!("RetFirst"),
        retained!("RetSecond"),
        retained!("RetIter"),
        retained!("RetCapture"),
        retained!("RetMapper"),
        retained!("RetBuild"),
        retained!("RetStart"),
        retained!("RetRange"),
        retained!("RetLength"),
        retained!("RetTotal"),
        retained!("RetReads"),
        retained!("RetAdd"),
        retained!("RetOne"),
        retained!("RetExit"),
        retained!("RetCallbacks"),
        retained!("RetExec"),
        retained!("RetColumn"),
        retained!("RetValues"),
        retained!("RetKeys"),
        retained!("RetSum"),
        retained!("RetMeasures"),
        retained!("RetGetter"),
        retained!("RetEdgeMath"),
        retained!("RetInclusive"),
        retained!("RetEnd"),
        retained!("RetBegin"),
        retained!("RetDifference"),
        retained!("RetDistances"),
        retained!("RetKeyBridge"),
        retained!("RetPrevious"),
        retained!("RetCallCount"),
        retained!("RetSource"),
        retained!("RetIndex"),
        retained!("RetFetch"),
        retained!("RetEnvironment"),
        retained!("RetValidity"),
        retained!("RetLoan"),
        retained!("RetContext"),
        retained!("RetDirect"),
        retained!("RetRestore"),
        retained!("RetInvoke"),
        retained!("RetLoans"),
        retained!("RetFirstValue"),
        retained!("RetValueStart"),
        retained!("RetVerified"),
        retained!("RetValueCount"),
        retained!("RetValueTag"),
        retained!("RetValueWidth"),
        retained!("RetValuePred"),
        retained!("RetValueRead"),
        retained!("RetValueLast"),
        retained!("RetValueKey"),
        retained!("RetValueMath"),
        retained!("RetValueFixed"),
        retained!("RetValueOffset"),
        retained!("RetValueTest"),
        retained!("RetValueLocate"),
        retained!("RetValueLoad"),
        retained!("RetValueRange"),
        retained!("RetValueGet"),
        retained!("RetValueUse"),
        retained!("RetValueArray"),
        retained!("RetValueEnd"),
        retained!("RetStorage"),
        retained!("RetEntry"),
        retained!("RetResult"),
        retained!("RetNested"),
        retained!("RetSample"),
    ]
}

const RETAINED_IMPORTS: &[&str] = &[
    "Anneal/MirSymExec/V2/MemLawsCodec",
    "Anneal/MirSymExec/V2/Program/Arithmetic",
    "Anneal/MirSymExec/V2/Program/Reclaim",
    "Anneal/MirWp/Scalars",
    "Anneal/MirWp/TbCalls",
    "Anneal/MirWp/TbCore",
    "Anneal/MirWp/TbExclusiveCallback",
    "Anneal/MirWp/TbGetter",
    "Anneal/MirWp/TbPromoteFrame",
    "Anneal/MirWp/TbTransient",
    "Anneal/MirWp/V2Memory/Core",
    "Anneal/Redb/KeyOrder",
    "Anneal/Redb/LeafHeader",
    "Anneal/Redb/LeafKeys",
    "Anneal/Redb/RetainedFold",
];

/// The deletion planner and cursor both use the retained byte count.
/// The captured mapper must call the real accessor on each removed index.
pub(crate) fn captures_pinned_redb_retained_bytes() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    let root = "tree_store::btree_base::retained_after_removals";
    cmd.args(["--select", root]);
    check_capture(&dir, cmd, 1, 11);
    let capture = dir.path().join("capture");
    let modules = retained_modules([
        ("LeafIds", include_str!("retained/LeafIds.lean")),
        ("RetIds", include_str!("retained/RetIds.lean")),
    ]);
    check_tb_lemmas(&capture, RETAINED_IMPORTS, &modules);
    let lean = fs::read_to_string(capture.join("Captured.lean")).unwrap();
    for op in ["CoreCallOp.sliceIter", "CoreCallOp.sliceMap", "CallVia.mappedSum"] {
        assert_eq!(lean.matches(op).count(), 1, "{op}");
    }
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies[1]["identity"], format!("rust-path-v1::{root}::{{closure#0}}"));
    assert_eq!(
        bodies[3]["identity"],
        "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::length_of_pairs"
    );
}

/// Check the entire planner for a decoded leaf, including the nested
/// callback. The only service is a read-only page size query.
pub(crate) fn checks_pinned_redb_leaf_planner() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.args([
        "--assume-stub",
        GET_PAGE_SIZE,
        "--select",
        "tree_store::btree_base::is_single_large_value",
    ]);
    for key in ["u64", "&[u8]"] {
        let path = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::plan_leaf_delete";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture_with_query(&dir, cmd, 3, 20, Some(7));
    let capture = dir.path().join("capture");

    macro_rules! planner {
        ($name:literal) => {
            ($name, include_str!(concat!("planner/", $name, ".lean")))
        };
    }
    let mut modules = retained_modules([planner!("LeafIds"), planner!("RetIds")]);
    modules.extend([
        planner!("RetLargeCount"),
        planner!("RetLargePage"),
        planner!("RetLargeTest"),
        planner!("RetLargeTotal"),
        planner!("RetLargeBody"),
        planner!("RetLargeEntry"),
        planner!("RetLargeMeasure"),
        planner!("RetLargeResult"),
        planner!("RetLargeSample"),
        planner!("PlanFrame"),
        planner!("PlanCalls"),
        leaf!("WidthSlot"),
        leaf!("WidthRead"),
        planner!("PlanSlot"),
        planner!("PlanSlotRead"),
        planner!("PlanSlots"),
        planner!("PlanOffsets"),
        planner!("PlanLifetime"),
        planner!("PlanRetire"),
        planner!("PlanBytes"),
        planner!("PlanRequired"),
        planner!("PlanCallBytes"),
        planner!("PlanWidth"),
        planner!("PlanFinish"),
        planner!("PlanClose"),
        planner!("PlanCompare"),
        planner!("PlanRows"),
        planner!("PlanLoans"),
        planner!("PlanValid"),
        planner!("PlanAccess"),
        planner!("PlanImage"),
        planner!("PlanLocation"),
        planner!("PlanTokenTags"),
        planner!("PlanSeed"),
        planner!("PlanParams"),
        planner!("PlanReady"),
        planner!("PlanSite"),
        planner!("PlanWitness"),
        planner!("PlanSamples"),
        planner!("PlanStart"),
        planner!("PlanDispatch"),
        planner!("PlanQuery"),
        planner!("PlanInvoke"),
        planner!("PlanSeeding"),
        planner!("PlanEntry"),
        planner!("PlanPreserve"),
        planner!("PlanPrefix"),
        planner!("PlanThreshold"),
        planner!("PlanSuffix"),
        planner!("PlanRun"),
        planner!("PlanVerified"),
        planner!("PlanEdit"),
        planner!("PlanExamples"),
    ]);
    let mut imports = RETAINED_IMPORTS.to_vec();
    imports.extend([
        "Anneal/Generic/MemFrameExt",
        "Anneal/MirSymExec/V2/Program/Borrow",
        "Anneal/MirWp/TbQueries",
        "Anneal/Redb/Mutation",
        "Anneal/Redb/LeafField",
    ]);
    check_tb_lemmas(&capture, &imports, &modules);
}

fn check_tb_lemmas(capture: &Path, imports: &[&str], modules: &[(&str, &str)]) {
    let lean = &tools().lean;
    let lib = anneal_testkit::captured_lean::workspace_lean_lib(lean, imports);
    let proof = TempDir::new().unwrap();
    fs::copy(capture.join("Captured.lean"), proof.path().join("Captured.lean")).unwrap();
    for (name, source) in modules {
        fs::write(proof.path().join(format!("{name}.lean")), source).unwrap();
    }
    for module in std::iter::once("Captured").chain(modules.iter().map(|m| m.0)) {
        // Reducing the complete append operation in the kernel retains
        // the intermediate page stores until the comparison finishes.
        let limit = if module == "RedbWriters" { "-M5120" } else { "-M2048" };
        let out = Command::new(lean)
            .current_dir(proof.path())
            .env("LEAN_PATH", std::env::join_paths([lib.as_path(), proof.path()]).unwrap())
            .args(["-j1", limit, "-t0", "-DwarningAsError=true", "-DElab.async=false"])
            .args(["-Ddebug.skipKernelTC=false", "-DautoImplicit=false", "-o"])
            .arg(format!("{module}.olean"))
            .arg(format!("{module}.lean"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{module}: {out:?}");
    }
}

pub(crate) fn verifies_pinned_redb_branch_occupancy() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] = json!([
        "tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes",
        "tree_store::page_store::base::PageNumber::serialized_size",
    ]);
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_branch_occupancy/Spec.lean"),
        include_str!("../fixtures/profile_v2_branch_occupancy/Proof.lean"),
        2,
    );
}

pub(crate) fn verifies_pinned_redb_deleted_pairs() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] = json!(["tree_store::btree_mutator::DeletedPairs::len",]);
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_deleted_pairs/Spec.lean"),
        include_str!("../fixtures/profile_v2_deleted_pairs/Proof.lean"),
        1,
    );
}

fn fixture(source: &str, scope: Value) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("lib.rs"), source).unwrap();
    let mut request = crate::common::structs_request(dir.path(), dir.path(), "redb", scope);
    request["compilation"]["edition"] = json!("2024");
    request["compilation"]["panic"] = json!("abort");
    request["compilation"]["overflow_checks"] = json!(true);
    (dir, request)
}

const DELETE_PLAN: &str = include_str!("../fixtures/profile_v2_delete_plan/lib.rs");

/// Check the two instantiations of the extracted plan. This exercises the
/// decision on an already computed summary, including checked arithmetic.
pub(crate) fn verifies_delete_plan_and_rejects_skipping_delete() {
    let path = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::plan_leaf_delete";
    let keys = ["u64", "&[u8]"];
    let instances = keys.map(|k| json!({"path":path, "args":[k,k]}));
    let (dir, request) =
        fixture(DELETE_PLAN, json!({"kind":"selected_unit","roots":[],"instantiations":instances}));
    let results = selected_bodies(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_delete_plan/Spec.lean"),
        include_str!("../fixtures/profile_v2_delete_plan/Proof.lean"),
        2,
    );
    for k in keys {
        let target = path.replace("'a, 'b, K, V", &format!("'_, '_, {k}, {k}"));
        assert!(results.as_array().unwrap().iter().any(|r| r["path"] == target), "{target}");
    }

    let changed = DELETE_PLAN.replace("retained_pairs == 0", "retained_pairs == 1");
    assert_ne!(changed, DELETE_PLAN);
    fs::write(dir.path().join("lib.rs"), changed).unwrap();
    run_request(dir.path(), "wrong-count", &request).expect_proof_failed();
}

/// Catch source drift in the parts of the fixture taken from redb. The
/// receiver, allocator and retained-entry summary are test projections.
/// The source digest in stage_redb fixes the version and the line ranges.
pub(crate) fn matches_pinned_redb_delete_plan_source() {
    let (dir, _) = stage_redb();
    let compact = |text: &str| {
        text.split_whitespace().collect::<String>().replace(",}", "}").replace(",)", ")")
    };
    let fixture = compact(DELETE_PLAN);
    for (source, spans) in [
        ("tree_store/btree_mutator.rs", [(71, 81), (1353, 1374)]),
        ("tree_store/btree_base.rs", [(1112, 1126), (1175, 1194)]),
        ("types.rs", [(518, 520), (949, 951)]),
    ] {
        let file = fs::read_to_string(dir.path().join("src").join(source)).unwrap();
        let lines: Vec<_> = file.lines().collect();
        for (start, end) in spans {
            let original = compact(&lines[start - 1..end].join("\n"));
            assert!(fixture.contains(&original), "{source} lines {start} to {end}");
        }
    }
}
