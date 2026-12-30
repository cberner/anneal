// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Opt-in captures and selected-unit proofs at a fixed redb revision.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
    process::Command,
};

use anneal_testkit::{VerifyReceipt, VerifySuccessReceipt};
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
/// Also check the packing plans against the corresponding builder and
/// controller captures. See PackingCheckSpec.lean for the adapter contracts.
///
/// To reproduce the first receipt with the pinned source in a local clone, run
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
    crate::core_contracts::check_pinned_packing(
        &dir,
        request,
        crate::core_contracts::PackingUnit::Packing,
    );
}

fn tree_borrows_capture(dir: &TempDir, request: &Value) -> Command {
    let mut cmd = page_capture(dir, request);
    cmd.arg("--experimental-tree-borrows");
    cmd
}

fn page_capture(dir: &TempDir, request: &Value) -> Command {
    let tools = tools();
    let mut cmd = Command::new(tools.capture.as_ref().expect("capture driver"));
    cmd.current_dir(dir.path())
        .args(["capture", "--sysroot"])
        .arg(&tools.sysroot)
        .args(["--crate-name", "redb", "--crate-root", "src/lib.rs", "--edition", "2024"])
        .args(["--target", "x86_64-unknown-linux-gnu", "--panic", "abort", "--overflow-checks"])
        .args(["--out-dir", "capture"]);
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

// Capture omits the default false flag. Reject a present non-Boolean
// even on a body outside the selection, including external services.
pub(super) fn external_flag(body: &Value) -> Option<bool> {
    match body.as_object()?.get("is_external") {
        None => Some(false),
        Some(flag) => flag.as_bool(),
    }
}

// These pinned units instantiate each definition at most once. Match
// the complete set by definition, specialization and body, independently
// of rustc's order. A generic definition retains its original census path.
fn matches_selection(manifest: &Value, expected: &BTreeMap<String, String>) -> bool {
    let Some(selected) = manifest["selected"].as_array() else { return false };
    let Some(census) = manifest["census"].as_array() else { return false };
    let Some(bodies) = manifest["program"]["bodies"].as_array() else { return false };
    let mut paths = BTreeSet::new();
    let mut defs = BTreeSet::new();
    let mut indices = BTreeSet::new();
    selected.len() == expected.len()
        && bodies.iter().all(|b| external_flag(b).is_some())
        && selected.iter().all(|item| {
            let Some(path) = item["path"].as_str() else { return false };
            let Some(def) = item["def_id"].as_u64() else { return false };
            let Some(i) = item["body_index"].as_u64().and_then(|i| usize::try_from(i).ok()) else {
                return false;
            };
            let Some(source) = expected.get(path) else { return false };
            let Some(body) = bodies.get(i) else { return false };
            let mut definitions = census.iter().filter(|row| row["def_id"] == def);
            let Some(row) = definitions.next() else { return false };
            paths.insert(path)
                && defs.insert(def)
                && indices.insert(i)
                && row["path"] == source.as_str()
                && row["has_body"] == true
                && definitions.next().is_none()
                && external_flag(body) == Some(false)
                && body["identity"] == format!("rust-path-v1::{path}")
        })
}

#[test]
fn selection_requires_the_requested_instances_and_matching_bodies() {
    let roots = BTreeMap::from([
        ("make::<u64>".to_owned(), "make".to_owned()),
        ("read".to_owned(), "read".to_owned()),
    ]);
    let input = json!({
        "selected": [
            {"path": "read", "body_index": 1, "def_id": 12},
            {"path": "make::<u64>", "body_index": 0, "def_id": 10}
        ],
        "census": [
            {"def_id": 10, "path": "make", "has_body": true},
            {"def_id": 12, "path": "read", "has_body": true}
        ],
        "program": {"bodies": [
            {"identity": "rust-path-v1::make::<u64>", "is_external": false},
            {"identity": "rust-path-v1::read"}
        ]}
    });
    assert!(matches_selection(&input, &roots));
    for (path, value) in [
        ("/selected/0", input["selected"][1].clone()),
        ("/selected/1/path", json!("make::<u32>")),
        ("/selected/0/def_id", json!(10)),
        ("/selected/1/body_index", json!(1)),
        ("/selected/1/body_index", json!(2)),
        ("/census/0/path", json!("read")),
        ("/program/bodies/1/identity", json!("rust-path-v1::other")),
        ("/program/bodies/0/is_external", json!(true)),
        ("/program/bodies/0/is_external", json!("true")),
        ("/program/bodies/0/is_external", json!(null)),
        ("/program/bodies/0/is_external", json!(0)),
    ] {
        let mut changed = input.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(!matches_selection(&changed, &roots), "{path}");
    }
}

pub(crate) fn checked_selection(
    dir: &TempDir,
    name: &str,
    receipt: &VerifySuccessReceipt,
    expected: &[(&str, &str)],
) {
    let capture = dir.path().join(format!("artifacts-{name}/capture/capture.json"));
    let manifest: Value = serde_json::from_slice(&fs::read(capture).unwrap()).unwrap();
    let selected = &receipt.selected;
    assert_eq!(selected, &manifest["selected"]);
    assert_eq!(receipt.census, manifest["census"], "{name} census");
    let roots: BTreeMap<_, _> =
        expected.iter().map(|&(path, src)| (path.to_owned(), src.to_owned())).collect();
    assert_eq!(roots.len(), expected.len());
    assert!(matches_selection(&manifest, &roots), "unexpected {name} roots: {selected}");
}

const GET_PAGE_SIZE: &str = "tree_store::page_store::page_manager::PageAllocator::get_page_size";

fn check_capture(dir: &TempDir, cmd: Command, roots: usize, bodies: usize) {
    check_capture_with_query(dir, cmd, roots, bodies, None);
}

fn check_capture_with_query(
    dir: &TempDir,
    cmd: Command,
    roots: usize,
    bodies: usize,
    query: Option<(usize, &str)>,
) {
    check_capture_with_services(dir, cmd, roots, bodies, query.as_slice(), &[]);
}

fn check_capture_with_services(
    dir: &TempDir,
    mut cmd: Command,
    roots: usize,
    bodies: usize,
    services: &[(usize, &str)],
    types_only: &[&str],
) {
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(result["status"], "captured");
    assert_eq!(result["selected_count"], roots);
    let captured: Value =
        serde_json::from_slice(&fs::read(dir.path().join("capture/capture.json")).unwrap())
            .unwrap();
    let mut declared: Vec<_> =
        services.iter().map(|&(_, path)| path).chain(types_only.iter().copied()).collect();
    declared.sort_unstable();
    if declared.is_empty() {
        assert!(captured["configuration"].get("assumed_stubs").is_none());
    } else {
        assert_eq!(captured["configuration"]["assumed_stubs"], json!(declared));
    }
    let selected = captured["program"]["bodies"].as_array().unwrap();
    assert_eq!(selected.len(), bodies);
    for (i, body) in selected.iter().enumerate() {
        assert_eq!(
            external_flag(body).expect("capture body with Boolean external flag"),
            services.iter().any(|&(id, _)| id == i),
            "{body:?}"
        );
    }
    for &(i, name) in services {
        assert_eq!(selected[i]["identity"], format!("rust-path-v1::{name}"));
    }
}

fn select_page_builders(mut cmd: Command) -> Command {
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
    cmd
}

/// Capture the real page writers, including both fixed and variable widths.
pub(crate) fn captures_pinned_redb_page_builders() {
    let (single, request) = stage_redb();
    let mut cmd = page_capture(&single, &request);
    cmd.args(["--select", "tree_store::btree_base::is_single_large_value"]);
    check_capture(&single, cmd, 1, 6);
    let reader = supplemental_mir(&single.path().join("capture"), "SingleMir");

    let (dir, request) = stage_redb();
    let cmd = select_page_builders(page_capture(&dir, &request));
    check_capture(&dir, cmd, 14, 14);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SingleMir", &reader),
            ("RawViews", include_str!("writer/RawViews.lean")),
        ],
    );

    let (dir, request) = stage_redb();
    let cmd = select_page_builders(tree_borrows_capture(&dir, &request));
    check_capture(&dir, cmd, 14, 14);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &[
            "Trusted/MirSemantics/Boundary",
            "Anneal/Redb/EncodedUpdate",
            "Anneal/MirWp/TbGetter",
            "Anneal/MirWp/TbFraming",
        ],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbWriters", include_str!("RedbWriters.lean")),
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("WriterBridge", include_str!("writer/WriterBridge.lean")),
            ("WriterSlots", include_str!("writer/WriterSlots.lean")),
            ("RawLeafOne", include_str!("writer/RawLeafOne.lean")),
            ("RawLeafInsert", include_str!("writer/RawLeafInsert.lean")),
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
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[("RedbTb", include_str!("RedbTb.lean")), ("RedbPairs", include_str!("RedbPairs.lean"))],
    );
}

// Put a second capture in its own namespace. For Tree Borrows captures
// in a Profile v2 specification, the standalone kernel check compares
// the program and its metadata with the original by definitional equality.
fn supplemental_mir(capture: &Path, module: &str) -> String {
    let input = fs::read_to_string(capture.join("Captured.lean")).unwrap();
    assert_eq!(input.lines().filter(|s| *s == "namespace Captured").count(), 1);
    assert_eq!(input.lines().filter(|s| *s == "end Captured").count(), 1);
    input
        .replace("_root_.List", "List")
        .replace("_root_.Char.ofNat", "Char.ofNat")
        .replace("_root_.String.ofList", "String.ofList")
        .replace("\nnamespace Captured\n", &format!("\nnamespace {module}\n"))
        .replace("\nend Captured\n", &format!("\nend {module}\n"))
}

// Use the same byte capture and proof files for both receipts.
pub(crate) fn separator_inputs(bytes: &str, mut add: impl FnMut(&str, &str, &str)) {
    add("specification", "ByteMir", bytes);
    add("specification", "SeparatorSpec", include_str!("separator/SeparatorSpec.lean"));
    macro_rules! proofs {
        ($dir:literal, $($module:literal),+ $(,)?) => {
            $(add("proof", $module, include_str!(concat!($dir, $module, ".lean")));)+
        };
    }
    proofs!("../fixtures/profile_v2_branch_layout/", "Lex", "Map", "WordOrder");
    // The branch reader already uses the module name WidthRead.
    add("proof", "LeafWidthRead", include_str!("leaf/WidthRead.lean"));
    proofs!("leaf/", "ReadBase", "ReadFrame", "ReadRoots", "ReadWidth", "WidthSlot");
    proofs!("search/", "LeafGrow", "ReadStart", "Advance");
    proofs!("insert/", "InsLength");
    proofs!("", "RedbPredicate");
    proofs!(
        "separator/",
        "SeparatorKeys",
        "SeparatorBase",
        "SeparatorStack",
        "SeparatorItem",
        "SeparatorCodec",
        "SeparatorSave",
        "SeparatorField",
        "SeparatorProject",
        "SeparatorLoans",
        "SeparatorPredicate",
        "SeparatorCallback",
        "SeparatorPrefix",
        "SeparatorIterators",
        "SeparatorStart",
        "SeparatorZip",
        "SeparatorCount",
        "SeparatorCandidate",
        "SeparatorLengths",
        "SeparatorRange",
        "SeparatorSlice",
        "SeparatorCow",
        "SeparatorReturn",
        "SeparatorBorrowed",
        "SeparatorMethod",
        "SeparatorWrapper",
        "SeparatorOption",
        "SeparatorWidth",
        "SeparatorEnter",
        "SeparatorResume",
        "SeparatorForward",
        "SeparatorExit",
    );
}

// Run the branch layout unit on the pinned library. Its u64 separator
// and the byte specialization below come from the same no_std sources.
// The byte method has a conditional contract on ordered input slices.
// It needs no page-store assumptions.
fn verify_separator(dir: &TempDir, request: Value, bytes: &str) {
    verify_layout(
        dir,
        request,
        "Separator",
        ("Separator.specs", "Separator.verify"),
        &[("ByteMir", "ByteMir.program"), ("ByteMir", "ByteMir.tbProgramMeta")],
        |add, _| add_separator(bytes, add),
    );
}

fn add_separator(bytes: &str, add: &mut dyn FnMut(&str, &str, &str)) {
    separator_inputs(bytes, &mut *add);
    add("proof", "SeparatorVerify", include_str!("separator/SeparatorVerify.lean"));
}

// All these receipts retain the eight layout roots and their safety
// obligations. Each adds its own property and pins the supplementary
// captures and contracts in the audited specification closure.
fn verify_layout(
    dir: &TempDir,
    mut request: Value,
    unit: &str,
    (specification, theorem): (&str, &str),
    required: &[(&str, &str)],
    supply: impl FnOnce(&mut dyn FnMut(&str, &str, &str), &mut ordered::Inventory),
) {
    let roots = [
        "tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes",
        CURSOR_BOUNDS[0],
        CURSOR_BOUNDS[1],
        "tree_store::page_store::base::PageNumber::serialized_size",
        "tree_store::page_store::base::PageNumber::to_le_bytes",
        "tree_store::page_store::base::PageNumber::from_le_bytes",
        "<u64 as types::Key>::compare",
    ];
    request["scope"]["roots"] = json!(roots);
    request["scope"]["instantiations"] =
        json!([{"path": "tree_store::btree_base::branch_separator", "args": ["u64"]}]);

    let mut sources = Vec::new();
    let mut expected = BTreeSet::new();
    let spec = format!("{unit}Spec");
    let mut add = |role: &str, module: &str, source: &str| {
        let path = format!("{module}.lean");
        let root;
        let body = if module == spec && unit != "Separator" {
            root = ordered::disclose(module, source, &mut expected);
            root.as_str()
        } else {
            source
        };
        fs::write(dir.path().join(&path), body).unwrap();
        sources.push(json!({"module": module, "role": role, "path": path}));
    };
    add("specification", "Spec", include_str!("../fixtures/profile_v2_branch_layout/Spec.lean"));
    let mut inventory = ordered::Inventory::default();
    supply(&mut add, &mut inventory);
    for &(module, body) in crate::core_contracts::layout_modules!(
        Tree,
        Occupancy,
        Decode,
        PageCodec,
        WordDecode,
        WordCompare,
        Fixed,
        Proof
    ) {
        add("proof", module, body);
    }
    request["proof"] = json!({
        "source_root": ".",
        "specification_module": format!("{unit}Spec"),
        "specification": specification,
        "theorem_module": format!("{unit}Verify"),
        "theorem": theorem,
        "sources": sources,
    });
    let args = ["--child-timeout-secs", "2400", "--lean-memory-mb", "4096"];
    let ok = {
        let _permit = PROOFS.read().unwrap();
        run_request_with_args(dir.path(), unit, &request, &args)
    };
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.MirSemantics.UnitTheoremV2");
    let mut requested = roots.map(|root| (root, root)).to_vec();
    requested.push((
        "tree_store::btree_base::branch_separator::<u64>",
        "tree_store::btree_base::branch_separator",
    ));
    checked_selection(dir, unit, receipt, &requested);
    assert_eq!(receipt.audit["theorem"], theorem);
    assert_eq!(receipt.audit["specification"], specification);
    let notes: Vec<_> = receipt
        .assumptions
        .iter()
        .filter_map(|a| a.strip_prefix("Specification author assumes "))
        .collect();
    assert_eq!(notes.len(), expected.len());
    assert_eq!(notes, expected.iter().map(String::as_str).collect::<Vec<_>>());
    assert_eq!(expected.is_empty(), unit == "Separator");
    let closure = receipt.audit["specificationClosure"].as_array().unwrap();
    for &(module, name) in required {
        assert!(
            closure.iter().any(|d| d["module"] == module && d["name"] == name),
            "missing {module} declaration {name}"
        );
    }
    if matches!(unit, "Point" | "Scan" | "Reloc") {
        ordered::record(&ok, inventory, None);
    }
}

/// Supply complete capture units for the controller theorems.
pub(crate) fn entry_programs(
    inventory: &mut ordered::Inventory,
    add: impl FnMut(&str, &str, String),
) {
    mutator::programs(inventory, add);
}

fn byte_separator() -> String {
    json!({"path":"tree_store::btree_base::branch_separator", "args":["&[u8]"]}).to_string()
}

fn byte_separator_mir() -> (TempDir, Value, String) {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.arg("--instantiate").arg(byte_separator());
    check_capture(&dir, cmd, 1, 5);
    let capture = dir.path().join("capture");
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    assert_eq!(
        manifest["program"]["bodies"][4]["identity"],
        "rust-path-v1::<&[u8] as types::Key>::separator::{closure#0}"
    );
    let roots = BTreeMap::from([(
        "tree_store::btree_base::branch_separator::<&[u8]>".to_owned(),
        "tree_store::btree_base::branch_separator".to_owned(),
    )]);
    assert!(matches_selection(&manifest, &roots));
    let bytes = supplemental_mir(&capture, "ByteMir");
    (dir, request, bytes)
}

/// Check both the comparison predicate and the complete separator.
/// The fixed-width version uses the left key directly.
pub(crate) fn checks_pinned_redb_byte_separator() {
    let selection = byte_separator();
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.arg("--instantiate").arg(&selection);
    check_capture(&dir, cmd, 1, 5);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SeqSeparator", include_str!("separator/SeqSeparator.lean")),
        ],
    );

    let (dir, request, bytes) = byte_separator_mir();
    let capture = dir.path().join("capture");
    check_mir_lemmas(
        &capture,
        &["Anneal/MirWp/TbCalls", "Anneal/Redb/PrefixCompare"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("ByteMir", &bytes),
            ("RedbPredicate", include_str!("RedbPredicate.lean")),
            ("RedbSeparator", include_str!("RedbSeparator.lean")),
        ],
    );
    verify_separator(&dir, request, &bytes);
}

/// Compose both specializations with the controller's recursive
/// insertion and deletion paths in the same pinned source tree.
pub(crate) fn verifies_pinned_redb_mutator() {
    // Retain the manifest that produced ByteMir for the receipt.
    let (dir, request, bytes) = byte_separator_mir();
    crate::core_contracts::check_pinned_packing(
        &dir,
        request,
        crate::core_contracts::PackingUnit::Mutator(&bytes),
    );
}

/// Only the shared page read is external. Both loops, both pushes,
/// the accessor and the child and key decoders stay in the unit.
fn check_branch_copy() {
    const MEMORY: &str = concat!(
        "<tree_store::page_store::base::PageImpl as ",
        "tree_store::page_store::base::Page>::memory"
    );
    let copy = |mut cmd: Command| {
        let root = json!({
            "path": "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_all",
            "args": ["tree_store::page_store::base::PageImpl"]
        });
        cmd.args(["--assume-stub", MEMORY, "--instantiate"]).arg(root.to_string());
        cmd
    };
    let (dir, request) = stage_redb();
    let cmd = copy(page_capture(&dir, &request));
    check_capture_with_query(&dir, cmd, 1, 14, Some((5, MEMORY)));
    let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");

    let (dir, request) = stage_redb();
    let cmd = copy(tree_borrows_capture(&dir, &request));
    check_capture_with_query(&dir, cmd, 1, 14, Some((5, MEMORY)));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/Framework/Instances"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("RedbTb", include_str!("RedbTb.lean")),
            ("SequentialMir", &sequential),
            ("CopyBranch", include_str!("writer/CopyBranch.lean")),
        ],
    );
}

/// Check both allocating builders, including their raw writers, under
/// the same two service signatures in each aliasing profile.
pub(crate) fn checks_pinned_redb_builder_leases() {
    const SERVICES: &[(usize, &str)] = &[
        (3, "tree_store::page_store::page_manager::PageAllocator::allocate"),
        (7, "tree_store::page_store::base::PageMut::<'_>::memory_mut"),
    ];
    let check = |dir: &TempDir, mut cmd: Command| {
        cmd.args(["--shard-min-bodies", "48"]);
        for &(_, path) in SERVICES {
            cmd.args(["--assume-stub", path]);
        }
        for builder in ["LeafBuilder", "BranchBuilder"] {
            cmd.arg("--select").arg(format!("tree_store::btree_base::{builder}::<'a, 'b>::build"));
        }
        check_capture_with_services(dir, cmd, 2, 22, SERVICES, &[]);
    };
    let (dir, request) = stage_redb();
    check(&dir, page_capture(&dir, &request));
    let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");
    let (dir, request) = stage_redb();
    check(&dir, tree_borrows_capture(&dir, &request));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/Framework/Instances"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialMir", &sequential),
            ("BuildServices", include_str!("writer/BuildServices.lean")),
            ("BuildCases", include_str!("writer/BuildCases.lean")),
        ],
    );
}

/// Both split builders transfer two leases, with a Cow between them.
/// The only additional service releases an allocation on an error path.
pub(crate) fn checks_pinned_redb_builder_splits() {
    const SERVICES: &[(usize, &str)] = &[
        (4, "tree_store::page_store::page_manager::PageAllocator::allocate"),
        (9, "tree_store::page_store::base::PageMut::<'_>::memory_mut"),
        (10, "drop-glue::<tree_store::page_store::base::PageMut>"),
    ];
    let check = |dir: &TempDir, mut cmd: Command| {
        cmd.args(["--shard-min-bodies", "48"]);
        for &(_, path) in SERVICES {
            cmd.args(["--assume-stub", path]);
        }
        let leaf = "tree_store::btree_base::LeafBuilder::<'a, 'b>::build_split";
        cmd.arg("--instantiate").arg(json!({"path": leaf, "args": ["u64"]}).to_string());
        cmd.args(["--select", "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split"]);
        check_capture_with_services(dir, cmd, 2, 31, SERVICES, &[]);
    };
    let (dir, request) = stage_redb();
    check(&dir, page_capture(&dir, &request));
    let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");
    let (dir, request) = stage_redb();
    check(&dir, tree_borrows_capture(&dir, &request));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/Framework/Instances"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialMir", &sequential),
            ("BuildServices", include_str!("writer/BuildServices.lean")),
            ("SplitCases", include_str!("writer/SplitCases.lean")),
        ],
    );
}

/// Copy a leaf into a circular entry buffer in both directions.
pub(crate) fn checks_pinned_redb_entry_ring() {
    let check = |dir: &TempDir, mut cmd: Command| {
        cmd.args([
            "--select",
            "tree_store::btree_base::OwnedEntryBuffer::extend_from_leaf",
            "--select",
            "tree_store::btree_base::OwnedEntryBuffer::entries",
        ]);
        // The mapper is captured even when no caller consumes the iterator.
        check_capture(dir, cmd, 2, 18);
        let manifest: Value =
            serde_json::from_slice(&fs::read(dir.path().join("capture/capture.json")).unwrap())
                .unwrap();
        assert_eq!(
            manifest["program"]["bodies"][9]["identity"],
            "rust-path-v1::tree_store::btree_base::OwnedEntryBuffer::entries::{closure#0}"
        );
    };
    let (dir, request) = stage_redb();
    check(&dir, page_capture(&dir, &request));
    let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");
    let (dir, request) = stage_redb();
    check(&dir, tree_borrows_capture(&dir, &request));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/Framework/Instances"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialMir", &sequential),
            ("RingCases", include_str!("writer/RingCases.lean")),
            ("EntrySlices", include_str!("writer/EntrySlices.lean")),
        ],
    );
}

#[path = "ordered.rs"]
pub(crate) mod ordered;

#[path = "mutator.rs"]
mod mutator;
pub(crate) use mutator::SERVICES as MUTATOR_SERVICES;

/// Check all builders and mutators under both memory profiles.
pub(crate) fn captures_pinned_redb_mutator() {
    mutator::check();
}

/// The allocator itself decides whether to push onto the release queue.
/// The only external call is the test-and-free of an uncommitted page.
pub(crate) fn checks_pinned_redb_transaction_loans() {
    const RELEASE: &str =
        concat!("tree_store::page_store::page_manager::PageAllocator::", "free_if_uncommitted");
    for key in ["u64", "&[u8]"] {
        let select = |mut cmd: Command| {
            let path = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>";
            cmd.args(["--assume-stub", RELEASE]);
            for name in ["new", "conditional_free"] {
                let args = json!({"path": format!("{path}::{name}"), "args": [key, key]});
                cmd.arg("--instantiate").arg(args.to_string());
            }
            cmd
        };
        let (dir, request) = stage_redb();
        let cmd = select(page_capture(&dir, &request));
        check_capture_with_query(&dir, cmd, 2, 5, Some((4, RELEASE)));
        let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");
        let (dir, request) = stage_redb();
        let cmd = select(tree_borrows_capture(&dir, &request));
        check_capture_with_query(&dir, cmd, 2, 5, Some((4, RELEASE)));
        check_mir_lemmas(
            &dir.path().join("capture"),
            &["Trusted/Framework/Instances"],
            &[
                ("RedbKernel", include_str!("writer/RedbKernel.lean")),
                ("SequentialMir", &sequential),
                ("ReleaseCases", include_str!("writer/ReleaseCases.lean")),
            ],
        );
    }
}

/// Exercise construction, consumption and sizing of the actual buffer
/// owners. Neither buffer transfer observes either service handle.
pub(crate) fn checks_pinned_redb_builder_sizes() {
    let transfers = |mut cmd: Command| {
        for name in ["Leaf", "Branch"] {
            cmd.arg("--select")
                .arg(format!("tree_store::btree_base::{name}Builder::<'a, 'b>::new"));
        }
        cmd.arg("--select").arg("tree_store::btree_base::BranchBuilder::<'a, 'b>::into_parts");
        cmd
    };
    let (dir, request) = stage_redb();
    check_capture(&dir, transfers(page_capture(&dir, &request)), 3, 3);
    let sequential = supplemental_mir(&dir.path().join("capture"), "SequentialMir");

    let (dir, request) = stage_redb();
    check_capture(&dir, transfers(tree_borrows_capture(&dir, &request)), 3, 3);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("RedbTb", include_str!("RedbTb.lean")),
            ("SequentialMir", &sequential),
            ("BufferCreation", include_str!("writer/BufferCreation.lean")),
        ],
    );

    check_branch_copy();

    let (owners, request) = stage_redb();
    let mut cmd = page_capture(&owners, &request);
    cmd.arg("--select").arg("tree_store::btree_base::LeafBuilder::<'a, 'b>::required_bytes");
    for method in ["replace_child", "push_child", "to_single_child"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::BranchBuilder::<'a, 'b>::{method}"));
    }
    check_capture(&owners, cmd, 4, 5);
    let sizes = supplemental_mir(&owners.path().join("capture"), "SizeMir");

    // Supply a concrete iterator for the anonymous type parameter.
    // This exercises the original greedy loop with increasing lengths.
    let pack = json!({
        "path": "tree_store::btree_base::pack_leaf_ranges",
        "args": ["core::ops::Range<usize>"]
    });
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.arg("--instantiate").arg(pack.to_string());
    check_capture(&dir, cmd, 1, 4);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SizeMir", &sizes),
            ("PackingPlan", include_str!("writer/PackingPlan.lean")),
            ("SeqBuilder", include_str!("writer/SeqBuilder.lean")),
        ],
    );
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.arg("--instantiate").arg(pack.to_string());
    check_capture(&dir, cmd, 1, 4);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("RedbTb", include_str!("RedbTb.lean")),
            ("PackingPlan", include_str!("writer/PackingPlan.lean")),
            ("TbPacking", include_str!("writer/TbPacking.lean")),
        ],
    );

    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for name in ["Leaf", "Branch"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::{name}Builder::<'a, 'b>::required_bytes"));
    }
    check_capture(&dir, cmd, 2, 5);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbBuilders", include_str!("RedbBuilders.lean")),
        ],
    );

    // Both builders and both sequential planners use the same service
    // signature. Preserve the order of the bodies in the proof.
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.args([
        "--shard-min-bodies",
        "48",
        "--assume-stub",
        GET_PAGE_SIZE,
        "--select",
        "tree_store::btree_base::LeafBuilder::<'a, 'b>::push",
        "--select",
        "tree_store::btree_base::LeafBuilder::<'a, 'b>::should_split",
        "--select",
        "tree_store::btree_base::BranchBuilder::<'a, 'b>::should_split",
    ]);
    for key in ["u64", "&[u8]"] {
        let path = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::plan_leaf_delete";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture_with_query(&dir, cmd, 5, 25, Some((5, GET_PAGE_SIZE)));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/Framework/Instances"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("ServiceRun", include_str!("planner/ServiceRun.lean")),
            ("SequentialPairs", include_str!("planner/SequentialPairs.lean")),
            ("SequentialQueries", include_str!("planner/SequentialQueries.lean")),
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
    check_capture_with_query(&dir, cmd, 2, 8, Some((2, GET_PAGE_SIZE)));
    macro_rules! split {
        ($name:literal) => {
            ($name, include_str!(concat!("split/", $name, ".lean")))
        };
    }
    check_mir_lemmas(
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

/// The leaf copier uses Windows::all inside a debug assertion. Check
/// short circuit and cursor reuse in a separate, unconditional caller.
pub(crate) fn checks_window_cursor_after_short_circuit() {
    let dir = TempDir::new().unwrap();
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"#![no_std]
        pub fn selected(xs: &[usize], width: usize) -> bool {
            let mut windows = xs.windows(width);
            if windows.all(|x| x[0] < x[1]) { return true; }
            windows.all(|x| x[0] + 1 == x[1])
        }"#,
    )
    .unwrap();
    let request = json!({"compilation": {"source_files": ["src/lib.rs"]}});
    let mut cmd = page_capture(&dir, &request);
    cmd.args(["--select", "selected"]);
    check_capture(&dir, cmd, 1, 3);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("WindowCheck", include_str!("writer/WindowCheck.lean")),
        ],
    );
}

/// Write keys, page numbers and checksums through a borrowed owner.
/// In Tree Borrows, the child record buffer can grow. Pushing a borrowed
/// `Cow` key still requires a spare slot.
pub(crate) fn checks_pinned_redb_child_updates() {
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.args([
        "--select",
        "tree_store::btree_base::LeafBuilder::<'a, 'b>::push_all_except",
        "--select",
        "tree_store::btree_base::LeafBuilder::<'a, 'b>::push_all_except_indexes",
    ]);
    for key in ["u64", "&[u8]"] {
        let method = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>";
        let path = format!("{method}::push_all_except_deleted");
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture(&dir, cmd, 4, 16);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialCopy", include_str!("writer/SequentialCopy.lean")),
        ],
    );

    // Use the slice-to-Cow instantiation from push_all. Read both
    // variants in the old prefix before appending a borrowed key.
    let key = json!({
        "path": "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_key",
        "args": ["&[u8]"]
    });
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.arg("--select")
        .arg("tree_store::btree_base::BranchBuilder::<'a, 'b>::required_bytes")
        .arg("--instantiate")
        .arg(key.to_string());
    check_capture(&dir, cmd, 2, 4);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialKeys", include_str!("writer/SequentialKeys.lean")),
        ],
    );

    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.arg("--instantiate").arg(key.to_string());
    check_capture(&dir, cmd, 1, 1);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbKeys", include_str!("writer/RedbKeys.lean")),
        ],
    );

    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for method in ["replace_child", "push_child", "to_single_child"] {
        cmd.arg("--select")
            .arg(format!("tree_store::btree_base::BranchBuilder::<'a, 'b>::{method}"));
    }
    check_capture(&dir, cmd, 3, 3);
    check_mir_lemmas(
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
        leaf!("ReadMethods"),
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
    let root = "tree_store::btree_base::retained_after_removals";
    let (dir, request) = stage_redb();
    let mut cmd = page_capture(&dir, &request);
    cmd.args(["--select", root]);
    check_capture(&dir, cmd, 1, 11);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbKernel", include_str!("writer/RedbKernel.lean")),
            ("SequentialRetained", include_str!("retained/SequentialRetained.lean")),
        ],
    );

    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.args(["--select", root]);
    check_capture(&dir, cmd, 1, 11);
    let capture = dir.path().join("capture");
    let modules = retained_modules([
        ("LeafIds", include_str!("retained/LeafIds.lean")),
        ("RetIds", include_str!("retained/RetIds.lean")),
    ]);
    check_mir_lemmas(&capture, RETAINED_IMPORTS, &modules);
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
    check_capture_with_query(&dir, cmd, 3, 20, Some((7, GET_PAGE_SIZE)));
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
        planner!("PlanMap"),
        planner!("PlanExamples"),
    ]);
    let mut imports = RETAINED_IMPORTS.to_vec();
    imports.extend([
        "Anneal/Generic/MemFrameExt",
        "Anneal/MirSymExec/V2/Program/Borrow",
        "Anneal/MirWp/TbQueries",
        "Anneal/Redb/Mutation",
        "Anneal/Redb/LeafUpdate",
        "Anneal/Redb/LeafField",
    ]);
    check_mir_lemmas(&capture, &imports, &modules);
}

/// The 17-body capture shares the retained-index and large-value
/// endpoints, but no allocator service. Execute the concrete
/// PageImpl monomorphization of the in-place insertion guard.
pub(crate) fn checks_pinned_redb_insertion_space() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.args([
        "--select",
        "tree_store::btree_base::is_single_large_value",
        "--select",
        "tree_store::btree_base::retained_after_removals",
    ]);
    let path = "tree_store::btree_base::LeafMutator::<'b>::sufficient_insert_inplace_space";
    let args = ["tree_store::page_store::base::PageImpl"];
    cmd.arg("--instantiate").arg(json!({"path": path, "args": args}).to_string());
    check_capture(&dir, cmd, 3, 17);
    let capture = dir.path().join("capture");

    macro_rules! insert {
        ($name:literal) => {
            ($name, include_str!(concat!("insert/", $name, ".lean")))
        };
    }
    let mut modules = retained_modules([insert!("LeafIds"), insert!("RetIds")]);
    // Keep only the lower-level helpers for offsets, sizes and byte reads.
    modules.retain(|(n, _)| {
        !n.starts_with("Ret")
            || matches!(
                *n,
                "RetIds"
                    | "RetPage"
                    | "RetGet"
                    | "RetGetter"
                    | "RetEdgeMath"
                    | "RetKeyBridge"
                    | "RetPrevious"
                    | "RetCallCount"
                    | "RetFirstValue"
                    | "RetValueStart"
                    | "RetValueCount"
                    | "RetValueTag"
                    | "RetValueWidth"
                    | "RetValuePred"
                    | "RetValueRead"
                    | "RetValueLast"
                    | "RetValueKey"
                    | "RetValueMath"
                    | "RetValueFixed"
                    | "RetValueOffset"
                    | "RetValueTest"
                    | "RetValueLocate"
                    | "RetValueLoad"
                    | "RetValueRange"
                    | "RetValueGet"
                    | "RetValueUse"
                    | "RetValueArray"
                    | "RetValueEnd"
            )
    });
    modules.extend([
        insert!("InsCompare"),
        leaf!("InsFrame"),
        leaf!("InsEnter2"),
        leaf!("InsReady"),
        leaf!("InsNewFrame"),
        leaf!("InsNewSlice"),
        leaf!("InsCount"),
        leaf!("InsNewArray"),
        leaf!("InsData"),
        insert!("MemoryIds"),
        ("BranchBuffer", include_str!("branch/BranchBuffer.lean")),
        ("BranchMemory", include_str!("branch/BranchMemory.lean")),
        insert!("InsSpace"),
        insert!("InsFrameRoot"),
        leaf!("ReadReturn"),
        ("BranchCall", include_str!("branch/BranchCall.lean")),
        insert!("InsMemory"),
        insert!("InsNumber"),
        leaf!("InsCodec"),
        leaf!("InsEncode"),
        leaf!("InsImage"),
        insert!("InsBacking"),
        insert!("InsGrowth"),
        insert!("InsInput"),
        insert!("InsSeed"),
        insert!("InsReturn"),
        insert!("InsTag"),
        insert!("InsEntry"),
        insert!("InsArena"),
        insert!("InsLedger"),
        insert!("InsOpen"),
        insert!("InsInvoke"),
        insert!("InsAsk"),
        leaf!("InsRetag"),
        insert!("InsPop"),
        leaf!("InsAggregate"),
        leaf!("InsNew"),
        insert!("InsInspect"),
        insert!("InsStored"),
        leaf!("WidthSlot"),
        leaf!("WidthRead"),
        insert!("InsColumn"),
        insert!("InsColumnRead"),
        insert!("InsColumnCost"),
        insert!("InsBook"),
        insert!("InsOwner"),
        insert!("InsSpill"),
        insert!("InsCapacity"),
        insert!("InsNumberRead"),
        insert!("InsOrder"),
        insert!("InsDecision"),
        insert!("InsLength"),
        insert!("InsRoom"),
        insert!("InsReadLength"),
        insert!("InsSubtract"),
        insert!("InsPayload"),
        insert!("InsCast"),
        insert!("InsFinalFrame"),
        insert!("InsGuards"),
        insert!("InsLastIndex"),
        insert!("InsBoundary"),
        insert!("InsFacts"),
        insert!("InsAfter"),
        ("RetLargeCount", include_str!("planner/RetLargeCount.lean")),
        ("RetLargeTotal", include_str!("planner/RetLargeTotal.lean")),
        ("RetLargeMeasure", include_str!("planner/RetLargeMeasure.lean")),
        insert!("InsTotal"),
        insert!("InsFree"),
        insert!("InsFinish"),
        insert!("InsScale"),
        insert!("InsWideJoin"),
        insert!("InsWide"),
        insert!("InsFinalCall"),
        insert!("InsExit"),
        insert!("InsRelease"),
        insert!("InsFinal"),
        insert!("InsBill"),
        insert!("InsBefore"),
        insert!("InsGuardsRun"),
        insert!("InsExact"),
        insert!("InsSplit"),
        insert!("InsWitness"),
        insert!("InsExample"),
    ]);
    let mut imports = RETAINED_IMPORTS.to_vec();
    imports.extend([
        "Anneal/MirSymExec/V2/Program/Borrow",
        "Anneal/MirSymExec/V2/Program/Option",
        "Anneal/MirWp/LeBytesBridge",
        "Anneal/Redb/Extents",
    ]);
    check_mir_lemmas(&capture, &imports, &modules);
}

/// These accessors observe one field and leave the service handles
/// untouched. Exercise both outcomes for each key type.
pub(crate) fn checks_pinned_redb_entry_queries() {
    for (path, count, module, source) in [
        ("tree_store::btree::Btree::<K, V>::len", 4, "RedbLength", include_str!("RedbLength.lean")),
        (
            "tree_store::btree_cursor::Cursor::<K, V>::check_not_errored",
            2,
            "RedbStatus",
            include_str!("RedbStatus.lean"),
        ),
    ] {
        let (dir, request) = stage_redb();
        let mut cmd = tree_borrows_capture(&dir, &request);
        for key in ["u64", "&[u8]"] {
            cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
        }
        check_capture(&dir, cmd, 2, count);
        check_mir_lemmas(
            &dir.path().join("capture"),
            &["Trusted/MirSemantics/Boundary"],
            &[("RedbTb", include_str!("RedbTb.lean")), (module, source)],
        );
    }

    // The positioned getters borrow the active leaf and expose the
    // leaf page number or the position. An absent leaf aborts.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for key in ["u64", "&[u8]"] {
        for method in ["page_number", "position"] {
            let path = format!("tree_store::btree_cursor::Cursor::<K, V>::{method}");
            cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
        }
    }
    check_capture(&dir, cmd, 4, 5);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbCursorGetters", include_str!("RedbCursorGetters.lean")),
        ],
    );

    // Each selected method transfers one page into or out of a record.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for method in ["new", "into_parts"] {
        cmd.arg("--select").arg(format!("tree_store::btree_cursor::Branch::{method}"));
    }
    for key in ["u64", "&[u8]"] {
        for method in ["new", "into_raw"] {
            let path = format!("tree_store::btree_iters::EntryGuard::<K, V>::{method}");
            cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
        }
    }
    check_capture(&dir, cmd, 6, 6);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbPageTransfer", include_str!("RedbPageTransfer.lean")),
        ],
    );

    // Move a page into the immutable guard. All other storage
    // variants are excluded from this closed constructor capture.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for key in ["u64", "&[u8]"] {
        let path = "tree_store::btree_base::AccessGuard::<'a, V>::with_page";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key]}).to_string());
    }
    check_capture(&dir, cmd, 2, 2);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("GuardResult", include_str!("GuardResult.lean")),
        ],
    );

    // A borrowed entry can copy its key into a fresh, disjoint buffer.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for key in ["u64", "&[u8]"] {
        let path = "tree_store::btree_iters::EntryGuard::<K, V>::key_data";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture(&dir, cmd, 2, 3);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbKeyData", include_str!("RedbKeyData.lean")),
        ],
    );

    // The range chooses its open end by direction. Compare the same
    // bytes under both key orders and check exclusion at equality.
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    for key in ["u64", "&[u8]"] {
        let path =
            "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::entry_within_open_bound";
        cmd.arg("--instantiate").arg(json!({"path": path, "args": [key, key]}).to_string());
    }
    check_capture(&dir, cmd, 2, 8);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RangeView", include_str!("RangeView.lean")),
            ("RangeFirst", include_str!("RangeFirst.lean")),
            ("RangeWord", include_str!("RangeWord.lean")),
            ("RangeBytes", include_str!("RangeBytes.lean")),
            ("RangeEqual", include_str!("RangeEqual.lean")),
            ("RangeUnbounded", include_str!("RangeUnbounded.lean")),
        ],
    );

    // A reduced caller chooses a borrowed page or transfers an owner.
    let dir = TempDir::new().unwrap();
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("src/lib.rs"), include_str!("fallback.rs")).unwrap();
    let request = json!({"compilation": {"source_files": ["src/lib.rs"]}});
    let mut cmd = tree_borrows_capture(&dir, &request);
    for method in ["choose", "descend", "transfer"] {
        cmd.arg("--select").arg(method);
    }
    check_capture(&dir, cmd, 3, 3);
    check_mir_lemmas(
        &dir.path().join("capture"),
        &["Trusted/MirSemantics/Boundary"],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("PageFallback", include_str!("PageFallback.lean")),
        ],
    );
}

fn select_branch_accessors(cmd: &mut Command) {
    let branch = "tree_store::btree_base::BranchAccessor::<'b, T>";
    let page = "tree_store::page_store::base::PageImpl";
    for method in [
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
    ] {
        cmd.arg("--instantiate")
            .arg(json!({"path": format!("{branch}::{method}"), "args": [page]}).to_string());
    }
    for key in ["u64", "&[u8]"] {
        cmd.arg("--instantiate").arg(
            json!({"path": format!("{branch}::child_for_key"), "args": [page, key]}).to_string(),
        );
    }
}

/// A single captured program contains both search paths and their real Key
/// implementations, both constructors and value_range. Compose these
/// executions over a tree with an admitted caller image for each page.
pub(crate) fn checks_pinned_redb_leaf_search() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    cmd.args(["--shard-min-bodies", "48"]);
    select_branch_accessors(&mut cmd);
    let accessor = "tree_store::btree_base::LeafAccessor::<'a>";
    for key in ["u64", "&[u8]"] {
        for method in ["position", "find_key"] {
            let path = format!("{accessor}::{method}");
            cmd.arg("--instantiate").arg(json!({"path": path, "args": [key]}).to_string());
        }
    }
    for method in ["new", "value_range"] {
        cmd.arg("--instantiate")
            .arg(json!({"path": format!("{accessor}::{method}"), "args": []}).to_string());
    }
    check_capture(&dir, cmd, 18, 31);
    let capture = dir.path().join("capture");
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    let bodies = &manifest["program"]["bodies"];
    let base = "rust-path-v1::tree_store::btree_base";
    let page = "tree_store::page_store::base::PageImpl";
    for (branch, find, position, key) in [(1usize, 12usize, 15usize, "&[u8]"), (2, 13, 16, "u64")] {
        assert_eq!(
            bodies[branch]["identity"],
            format!("{base}::BranchAccessor::<'_, {page}>::child_for_key::<{key}>")
        );
        for (id, method) in [(find, "find_key"), (position, "position")] {
            assert_eq!(
                bodies[id]["identity"],
                format!("{base}::LeafAccessor::<'_>::{method}::<{key}>")
            );
        }
    }
    assert_eq!(bodies[9]["identity"], format!("{base}::BranchAccessor::<'_, {page}>::new"));
    assert_eq!(
        bodies[18]["identity"],
        format!("rust-path-v1::<{page} as tree_store::page_store::base::Page>::memory")
    );
    assert_eq!(bodies[14]["identity"], format!("{base}::LeafAccessor::<'_>::new"));
    assert_eq!(bodies[17]["identity"], format!("{base}::LeafAccessor::<'_>::value_range"));
    macro_rules! retained {
        ($name:literal) => {
            ($name, include_str!(concat!("retained/", $name, ".lean")))
        };
    }
    macro_rules! search {
        ($name:literal) => {
            ($name, include_str!(concat!("search/", $name, ".lean")))
        };
    }
    macro_rules! branch {
        ($name:literal) => {
            ($name, include_str!(concat!("branch/", $name, ".lean")))
        };
    }

    // Both accessors use the same offset sequence after setting up the
    // slice. Check that proof twice with their different local layouts and
    // block indices. Only the adapter import and namespace differ.
    let mut offset = include_str!("leaf/ReadOffset.lean").to_owned();
    for (from, to) in [
        ("public import LeafGet\n", "public import BranchGet\n"),
        ("namespace Search\n", "namespace BranchOffset\nopen Search\n"),
        ("end Search\n", "end BranchOffset\n"),
    ] {
        assert_eq!(offset.matches(from).count(), 1, "{from}");
        offset = offset.replacen(from, to, 1);
    }
    check_mir_lemmas(
        &capture,
        &[
            "Anneal/MirSymExec/V2/MemLawsCodec",
            "Anneal/MirSymExec/V2/Program/Arithmetic",
            "Anneal/MirSymExec/V2/Program/Borrow",
            "Anneal/MirSymExec/V2/Program/Conversion",
            "Anneal/MirSymExec/V2/Program/Reclaim",
            "Anneal/MirWp/Scalars",
            "Anneal/MirWp/TbCalls",
            "Anneal/MirWp/TbCore",
            "Anneal/MirWp/TbGetter",
            "Anneal/MirWp/TbPromoteFrame",
            "Anneal/MirWp/TbTransient",
            "Anneal/MirWp/V2Memory/Core",
            "Anneal/MirWp/V2StepShield",
            "Anneal/NatBitwise",
            "Anneal/Redb/BranchKeys",
            "Anneal/Redb/Decode",
            "Anneal/Redb/KeyOrder",
            "Anneal/Redb/LeafHeader",
            "Anneal/Redb/LeafKeys",
            "Anneal/Redb/LookupPath",
            "Anneal/Redb/RetainedFold",
            "Trusted/MirSemantics/Boundary",
        ],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            search!("LeafIds"),
            leaf!("ReadBase"),
            leaf!("LeafArray"),
            leaf!("LeafReadBytes"),
            search!("CompareIds"),
            search!("ReadCompare"),
            search!("ReadDecode"),
            leaf!("ReadFrame"),
            leaf!("ReadMethods"),
            search!("LeafGrow"),
            search!("Advance"),
            search!("ReadLoan"),
            search!("ReadNumber"),
            search!("ReadResult"),
            search!("ReadExit"),
            leaf!("LeafBase"),
            search!("SearchLoop"),
            search!("SearchCalls"),
            search!("SearchCompare"),
            leaf!("ReadReturn"),
            search!("SearchFetch"),
            leaf!("LeafSlice"),
            search!("SearchSubslice"),
            leaf!("ReadWidth"),
            leaf!("ReadTags"),
            leaf!("ReadPayload"),
            leaf!("ReadProject"),
            leaf!("LeafSection"),
            leaf!("LeafGetter"),
            leaf!("LeafStart"),
            leaf!("LeafTags"),
            leaf!("LeafBounds"),
            leaf!("LeafGet"),
            leaf!("ReadOffset"),
            leaf!("LeafEnd"),
            search!("Whole"),
            leaf!("LeafWidths"),
            leaf!("ReadRoots"),
            leaf!("LeafEntry"),
            search!("SearchResult"),
            leaf!("LeafFrame"),
            search!("NumberResult"),
            search!("ReadStart"),
            ("RetIds", include_str!("search/RangeIds.lean")),
            leaf!("InsFrame"),
            leaf!("InsEnter2"),
            leaf!("InsReady"),
            leaf!("InsNewFrame"),
            leaf!("InsNewSlice"),
            leaf!("InsCount"),
            leaf!("InsNewArray"),
            leaf!("InsData"),
            leaf!("InsRetag"),
            leaf!("InsAggregate"),
            leaf!("InsNew"),
            search!("LeafMakeEntry"),
            search!("ReadAccessor"),
            search!("LeafMakeReturn"),
            retained!("RetPage"),
            retained!("RetGetter"),
            retained!("RetEdgeMath"),
            retained!("RetKeyBridge"),
            retained!("RetPrevious"),
            retained!("RetCallCount"),
            retained!("RetFirstValue"),
            retained!("RetValueStart"),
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
            search!("RangeFrame"),
            search!("RangeOpen"),
            search!("RangeEntry"),
            search!("RangeCall"),
            search!("RangeUnpack"),
            search!("RangeAnswer"),
            search!("RangeResult"),
            search!("RangeRead"),
            search!("LeafMakeExact"),
            search!("LeafPath"),
            branch!("MemoryIds"),
            branch!("BranchBuffer"),
            branch!("BranchMemory"),
            branch!("BranchField"),
            branch!("BranchGetter"),
            branch!("BranchLoad"),
            branch!("BranchCall"),
            branch!("BranchRead"),
            branch!("BranchSize"),
            branch!("BranchWidth"),
            ("PageIds", include_str!("branch/LookupPageIds.lean")),
            branch!("PageBits"),
            branch!("BranchImage"),
            branch!("BranchLoop"),
            branch!("BranchCompare"),
            branch!("BranchReady"),
            branch!("BranchRoots"),
            branch!("BranchInitial"),
            branch!("BranchEntry"),
            branch!("PageArithmetic"),
            branch!("PageConvert"),
            branch!("PageLoad"),
            branch!("PageIndex"),
            branch!("PageSteps"),
            branch!("BranchRequest"),
            branch!("BranchCheck"),
            branch!("BranchIndex"),
            branch!("BranchProbe"),
            branch!("BranchSlice"),
            branch!("BranchPack"),
            branch!("BranchPortion"),
            branch!("BranchSection"),
            branch!("BranchTag"),
            branch!("BranchVariable"),
            branch!("BranchFixed"),
            branch!("BranchGet"),
            ("BranchReadOffset", offset.as_str()),
            branch!("BranchEnd"),
            branch!("BranchOffset"),
            branch!("BranchBounds"),
            branch!("BranchTry"),
            branch!("BranchSeparator"),
            branch!("BranchExtract"),
            branch!("BranchReturn"),
            branch!("BranchChildOffset"),
            branch!("BranchChildRead"),
            branch!("BranchArrayRead"),
            branch!("BranchPage"),
            branch!("BranchChild"),
            branch!("BranchSelect"),
            branch!("BranchSelected"),
            branch!("BranchAnswer"),
            branch!("BranchRoute"),
            branch!("BranchResult"),
            branch!("BranchMake"),
            branch!("BranchMakePage"),
            branch!("BranchMakeSlice"),
            branch!("BranchMakeCount"),
            branch!("BranchMakeStruct"),
            branch!("BranchMakeResult"),
            branch!("BranchMakeOpen"),
            branch!("BranchMakeEntry"),
            branch!("BranchMakeReturn"),
            branch!("BranchExample"),
            branch!("BranchMakeExact"),
            branch!("BranchPath"),
            branch!("BranchRegression"),
            search!("Lookup"),
            search!("LookupRegression"),
        ],
    );
}

/// Tree Borrows admits the references nested in the leaf accessor.
/// Capture the real bodies with their dependencies, without any stubs.
pub(crate) fn captures_pinned_redb_leaf_accessors() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    let leaf = "tree_store::btree_base::LeafAccessor::<'a>";
    for method in [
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
    ] {
        cmd.arg("--select").arg(format!("{leaf}::{method}"));
    }
    for path in CURSOR_BOUNDS {
        cmd.args(["--select", path]);
    }
    for key in ["u64", "&[u8]"] {
        for path in [
            format!("{leaf}::position"),
            format!("{leaf}::find_key"),
            "tree_store::btree_cursor::lower_bound_entry".to_owned(),
            "tree_store::btree_iters::bounds_are_empty".to_owned(),
        ] {
            cmd.arg("--instantiate").arg(json!({"path": path, "args": [key]}).to_string());
        }
    }

    check_capture(&dir, cmd, 28, 32);
}

/// Kernel-check standalone lemmas over the captured MIR.
/// The theorem statements include their own preconditions, so these
/// tests make no unconditional verification claim.
fn check_mir_lemmas(capture: &Path, imports: &[&str], modules: &[(&str, &str)]) {
    let lean = &tools().lean;
    let lib = anneal_testkit::captured_lean::workspace_lean_lib(lean, imports);
    let proof = TempDir::new().unwrap();
    fs::copy(capture.join("Captured.lean"), proof.path().join("Captured.lean")).unwrap();
    for (name, source) in modules {
        fs::write(proof.path().join(format!("{name}.lean")), source).unwrap();
    }
    for module in std::iter::once("Captured").chain(modules.iter().map(|m| m.0)) {
        // Complete appends retain intermediate page stores in the kernel.
        // A mapped sum also retains the nested accessor and callback
        // frames through the comparison at the planner's return.
        let limit = match module {
            "SplitCases" => "-M9216",
            "BuildCases" => "-M6144",
            "RedbWriters" | "RawLeafOne" | "RawViews" | "RingCases" => "-M5120",
            // The late mismatch executes the callback four times and
            // retains the nested caller, loan and return comparisons.
            "RedbSeparator" | "SequentialRetained" | "SequentialQueries" | "SequentialCopy"
            | "CopyBranch" => "-M4096",
            _ => "-M2048",
        };
        compile_mir(proof.path(), &lib, module, limit);
        if module == "RedbKernel" {
            // The kernel must reject a false equality via this tactic.
            let wrong =
                "prelude\nimport RedbKernel\nexample : ∀ x : UInt8, x = 7 := by redb_kernel_refl\n";
            fs::write(proof.path().join("Wrong.lean"), wrong).unwrap();
            let bad = Command::new(lean)
                .current_dir(proof.path())
                .env("LEAN_PATH", std::env::join_paths([lib.as_path(), proof.path()]).unwrap())
                .args([
                    "-j1",
                    limit,
                    "-DElab.async=false",
                    "-Ddebug.skipKernelTC=false",
                    "Wrong.lean",
                ])
                .output()
                .unwrap();
            assert!(!bad.status.success(), "{bad:?}");
            assert!(
                String::from_utf8_lossy(&bad.stdout).contains("(kernel) declaration type mismatch"),
                "{bad:?}"
            );
        }
    }
}

// The separator verification subprocess and standalone checks share
// the memory budget with the kernel comparisons in this test binary.
static PROOFS: std::sync::RwLock<()> = std::sync::RwLock::new(());

const EDIT_RUN_LIMIT: &str = "-M7168";

fn compile_mir(proof: &Path, lib: &Path, module: &str, limit: &str) {
    // A split retains both writer heaps. The public edit examples
    // compare complete executions, including nested frames. Serialize
    // these kernel comparisons against the other pinned checks.
    if module == "SplitCases" || limit == EDIT_RUN_LIMIT {
        let _permit = PROOFS.write().unwrap();
        compile_with_permit(proof, lib, module, limit);
    } else {
        let _permit = PROOFS.read().unwrap();
        compile_with_permit(proof, lib, module, limit);
    }
}

fn compile_with_permit(proof: &Path, lib: &Path, module: &str, limit: &str) {
    let out = Command::new(&tools().lean)
        .current_dir(proof)
        .env("LEAN_PATH", std::env::join_paths([lib, proof]).unwrap())
        .args(["-j1", limit, "-t0", "-DwarningAsError=true", "-DElab.async=false"])
        .args(["-Ddebug.skipKernelTC=false", "-DautoImplicit=false", "-o"])
        .arg(format!("{module}.olean"))
        .arg(format!("{module}.lean"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{module}: {out:?}");
}
const LEAF_COUNT: &str = "tree_store::btree_base::LeafAccessor::<'a>::num_pairs";

fn check_leaf_count(dir: &TempDir, request: &Value) -> String {
    let mut cmd = tree_borrows_capture(dir, request);
    cmd.args(["--select", LEAF_COUNT]);
    check_capture(dir, cmd, 1, 1);
    fs::read_to_string(dir.path().join("capture/Captured.lean")).unwrap()
}

/// The pinned and reduced inputs must produce the same getter. Show
/// that its scalar read requires plain bytes and derive that condition
/// for the correctly stored result of LeafAccessor::new.
pub(crate) fn checks_pinned_redb_leaf_count() {
    let (dir, request) = stage_redb();
    let pinned = check_leaf_count(&dir, &request);
    let reduced = TempDir::new().unwrap();
    fs::create_dir(reduced.path().join("src")).unwrap();
    fs::write(reduced.path().join("src/lib.rs"), include_str!("leaf_count/lib.rs")).unwrap();
    let sources = json!({"compilation": {"source_files": ["src/lib.rs"]}});
    assert_eq!(pinned, check_leaf_count(&reduced, &sources));
    check_mir_lemmas(
        &dir.path().join("capture"),
        &[
            "Anneal/MirWp/TbGetter",
            "Anneal/MirWp/LeBytesBridge",
            "Anneal/MirWp/V2StepShield",
            "Anneal/MirSymExec/V2/MemLawsCodec",
            "Anneal/Redb/LeafCount",
        ],
        &[
            ("Spec", include_str!("leaf_count/Spec.lean")),
            ("Proof", include_str!("leaf_count/Proof.lean")),
        ],
    );
}

/// Check the decoder for all 8-byte inputs, including unused high bits.
pub(crate) fn verifies_pinned_redb_page_number() {
    check_page_encoding(
        "page-number",
        &["tree_store::page_store::base::PageNumber::from_le_bytes"],
        include_str!("page_number/Spec.lean"),
        include_str!("page_number/spec-surface.golden.json"),
        &[
            ("PageArithmetic", include_str!("branch/PageArithmetic.lean")),
            ("PageBits", include_str!("branch/PageBits.lean")),
            ("PageConvert", include_str!("branch/PageConvert.lean")),
            ("PageIds", include_str!("page_number/PageIds.lean")),
            ("PageIndex", include_str!("branch/PageIndex.lean")),
            ("PageInput", include_str!("page_number/PageInput.lean")),
            ("PageLoad", include_str!("branch/PageLoad.lean")),
            ("PageReturn", include_str!("page_number/PageReturn.lean")),
            ("PageSteps", include_str!("branch/PageSteps.lean")),
            ("Proof", include_str!("page_number/Proof.lean")),
        ],
        ("Nat.div n 1048576", "Nat.div n 524288"),
    );
}

/// Both requested key types use the actual PageImpl. The Lean check
/// exercises a concrete memory() call. No lookup theorem is claimed.
pub(crate) fn captures_pinned_redb_branch_accessors() {
    let (dir, request) = stage_redb();
    let mut cmd = tree_borrows_capture(&dir, &request);
    let page = "tree_store::page_store::base::PageImpl";
    select_branch_accessors(&mut cmd);
    check_capture(&dir, cmd, 12, 18);

    let capture = dir.path().join("capture");
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    assert_eq!(
        manifest["program"]["bodies"][12]["identity"],
        format!("rust-path-v1::<{page} as tree_store::page_store::base::Page>::memory")
    );
    check_mir_lemmas(
        &capture,
        &[
            "Trusted/MirSemantics/Boundary",
            "Anneal/NatBitwise",
            "Anneal/MirWp/TbCalls",
            "Anneal/MirSymExec/V2/Program/Conversion",
            "Anneal/Redb/KeyOrder",
            "Anneal/Redb/Decode",
        ],
        &[
            ("RedbTb", include_str!("RedbTb.lean")),
            ("RedbArc", include_str!("RedbArc.lean")),
            ("PageIds", include_str!("branch/PageIds.lean")),
            ("PageBits", include_str!("branch/PageBits.lean")),
            ("PageArithmetic", include_str!("branch/PageArithmetic.lean")),
            ("PageConvert", include_str!("branch/PageConvert.lean")),
            ("PageLoad", include_str!("branch/PageLoad.lean")),
            ("PageIndex", include_str!("branch/PageIndex.lean")),
            ("PageSteps", include_str!("branch/PageSteps.lean")),
        ],
    );

    // Owner cloning would touch the atomic counters.
    let (dir, request) = stage_redb();
    let out = tree_borrows_capture(&dir, &request)
        .args(["--select", &format!("{page}::to_arc")])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let refused: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(refused["status"], "unsupported");
    assert!(
        refused["unsupported"][0]["reason"]
            .as_str()
            .unwrap()
            .contains("Arc<[u8]> requires a shared reference")
    );
    assert!(!dir.path().join("capture/Captured.lean").exists());
}

const CURSOR_BOUNDS: [&str; 2] = [
    "tree_store::btree_cursor::Position::<'a>::from_lower_bound",
    "tree_store::btree_cursor::Position::<'a>::from_upper_bound",
];

pub(crate) fn verifies_pinned_redb_cursor_bounds() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] = json!(CURSOR_BOUNDS);
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_cursor_bounds/Spec.lean"),
        include_str!("../fixtures/profile_v2_cursor_bounds/Proof.lean"),
        CURSOR_BOUNDS.len(),
    );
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

pub(crate) fn verifies_pinned_redb_key() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] =
        json!(["<u64 as types::Value>::from_bytes", "<u64 as types::Key>::compare"]);
    request["scope"]["instantiations"] =
        json!([{"path": "tree_store::btree_base::branch_separator", "args": ["u64"]}]);
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_redb_key/Spec.lean"),
        include_str!("../fixtures/profile_v2_redb_key/Proof.lean"),
        3,
    );
}

pub(crate) fn verifies_pinned_redb_slice() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] = json!(["<&[u8] as types::Value>::from_bytes"]);
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_redb_slice/Spec.lean"),
        include_str!("../fixtures/profile_v2_redb_slice/Proof.lean"),
        1,
    );
}

const LEAF_NEW: &str = "tree_store::btree_base::LeafAccessor::<'a>::new";
const KEY_COMPARE: &str = "<&[u8] as types::Key>::compare";
const NEW_SPEC: &str = include_str!("../fixtures/profile_v2_leaf_new/Spec.lean");
const NEW_PROOF: &str = include_str!("../fixtures/profile_v2_leaf_new/Proof.lean");
const COMPARE_SPEC: &str = include_str!("../fixtures/profile_v2_redb_compare/Spec.lean");
const COMPARE_PROOF: &str = include_str!("../fixtures/profile_v2_redb_compare/Proof.lean");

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

pub(crate) fn verifies_leaf_new_and_rejects_wrong_count() {
    let (dir, request) = fixture(
        include_str!("../fixtures/profile_v2_leaf_new/lib.rs"),
        json!({"kind":"selected_unit","roots":[LEAF_NEW]}),
    );
    verify_unit(&dir, &request, NEW_SPEC, NEW_PROOF, 1);
    // The other two header bytes are not the pair count.
    let changed = NEW_SPEC.replace("p.offsetBytes.toNat + 2", "p.offsetBytes.toNat");
    assert_ne!(changed, NEW_SPEC);
    fs::write(dir.path().join("Spec.lean"), changed).unwrap();
    run_request(dir.path(), "wrong-offset", &request).expect_proof_failed();
}

pub(crate) fn verifies_pinned_redb_leaf_new() {
    let (dir, mut request) = stage_redb();
    request["scope"]["roots"] = json!([LEAF_NEW]);
    verify_unit(&dir, &request, NEW_SPEC, NEW_PROOF, 1);
}

// The one-thread harness allows us to restrict the arguments to byte
// slices without pointer provenance. Its canonical claim is safety. The
// proof derives it from Spec.exactCompare, including the returned order.
fn verify_compare(dir: &TempDir, request: &mut Value) {
    request["compilation"]["concurrent"] = json!(true);
    request["scope"]["roots"] = json!([KEY_COMPARE]);
    fs::write(dir.path().join("Spec.lean"), COMPARE_SPEC).unwrap();
    fs::write(dir.path().join("Proof.lean"), COMPARE_PROOF).unwrap();
    let ok = run_request(dir.path(), "compare", request);
    ok.expect_ok("selected_unit_verified");
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.Concurrency.ConcurrentClientClaim");
    assert_eq!(receipt.selected.as_array().unwrap().len(), 1);
    assert_eq!(receipt.selected[0]["path"], KEY_COMPARE);
    assert_eq!(receipt.correspondence_provenance["applicable"], false);
    assert!(receipt.assumptions.iter().any(|a| {
        a.starts_with("experimental concurrent Profile v2 MIR semantics")
            && a.contains("no aliasing model")
            && a.contains("unbridged")
    }));
}

pub(crate) fn verifies_slice_compare_and_rejects_reversed_order() {
    let (dir, mut request) = fixture(
        include_str!("../fixtures/profile_v2_redb_compare/lib.rs"),
        json!({"kind":"selected_unit","roots":[KEY_COMPARE]}),
    );
    verify_compare(&dir, &mut request);
    let changed = COMPARE_SPEC.replace(".lt => OrderingVal.less", ".lt => OrderingVal.greater");
    assert_ne!(changed, COMPARE_SPEC);
    fs::write(dir.path().join("Spec.lean"), changed).unwrap();
    run_request(dir.path(), "wrong-order", &request).expect_proof_failed();
}

pub(crate) fn verifies_pinned_redb_compare() {
    let (dir, mut request) = stage_redb();
    verify_compare(&dir, &mut request);
}
