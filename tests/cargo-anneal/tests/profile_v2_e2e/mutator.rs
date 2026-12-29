// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pin the full builder and mutator selection, both specializations
//! and every external body. The scan tests the production sources
//! before using any of the proof adapters.

use std::{collections::BTreeMap, fmt::Write as _, fs, path::Path, process::Command};

use serde_json::{Value, json};
use tempfile::TempDir;

use super::{compile_mir, page_capture, stage_redb, tools};

const ROOTS: usize = 67;
const BODIES: usize = 198;

// Only the page service is external. Memory and page identity refer
// to the held lease. Clone and release preserve outstanding snapshots.
// Allocation, exclusive publication, reads and retirement use the
// current transaction. See EntryCheckSpec for the service laws.
pub(crate) const SERVICES: [&str; 19] = [
    "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone",
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number",
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory",
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number",
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory",
    "drop-glue::<tree_store::page_store::base::PageImpl>",
    "drop-glue::<tree_store::page_store::base::PageMut>",
    "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
    "snapshot::<alloc::sync::Arc<[u8]>>::clone",
    "snapshot::<alloc::sync::Arc<[u8]>>::drop",
    "tree_store::page_store::base::PageImpl::to_arc",
    "tree_store::page_store::base::PageMut::<'_>::memory_mut",
    "tree_store::page_store::page_manager::PageAllocator::allocate",
    "tree_store::page_store::page_manager::PageAllocator::free",
    "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted",
    "tree_store::page_store::page_manager::PageAllocator::get_page",
    "tree_store::page_store::page_manager::PageAllocator::get_page_mut",
    "tree_store::page_store::page_manager::PageAllocator::get_page_size",
    "tree_store::page_store::page_manager::PageAllocator::uncommitted",
];

fn each_root(key: &str, mut visit: impl FnMut(&str, &[&str])) {
    let mut select = |prefix: &str, methods: &[&str], args: &[&str]| {
        for method in methods {
            visit(&format!("{prefix}::{method}"), args);
        }
    };
    select(
        "tree_store::btree_base::LeafBuilder::<'a, 'b>",
        &[
            "required_bytes",
            "new",
            "push",
            "push_all_except",
            "push_all_except_indexes",
            "should_split",
            "build",
        ],
        &[],
    );
    select(
        "tree_store::btree_base",
        &[
            "leaf_split_required",
            "leaf_fits_one_page",
            "leaf_below_merge_threshold",
            "is_single_large_value",
            "retained_after_removals",
        ],
        &[],
    );
    select(
        "tree_store::btree_base::RawLeafBuilder::<'a>",
        &["required_bytes", "new", "value_end", "key_section_start", "key_end", "append"],
        &[],
    );
    select(
        "tree_store::btree_base::BranchBuilder::<'a, 'b>",
        &[
            "new",
            "replace_child",
            "push_child",
            "to_single_child",
            "required_bytes",
            "into_parts",
            "build",
            "should_split",
            "build_split",
        ],
        &[],
    );
    select(
        "tree_store::btree_base::RawBranchBuilder::<'b>",
        &[
            "required_bytes",
            "new",
            "write_first_page",
            "key_section_start",
            "key_end",
            "write_nth_key",
        ],
        &[],
    );
    select("tree_store::btree_mutator::DeletedPairs", &["len"], &[]);
    select(
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>",
        &[
            "new",
            "conditional_free",
            "delete",
            "delete_key",
            "finish_deletion",
            "pop_leaf_entry",
            "delete_leaf_entries",
            "replace_leaf_children",
            "build_replacement_leaves",
            "splice_insert_run",
            "rebuild_branch_level",
            "build_branch_nodes",
            "insert",
            "insert_bytes",
            "insert_helper",
            "insert_inplace",
            "insert_inplace_helper",
            "delete_leaf_at_position",
            "delete_leaf_helper",
            "delete_leaf_indexes",
            "plan_leaf_delete",
            "build_leaf_except_indexes",
            "push_all_except_deleted",
            "finalize_branch_builder",
            "delete_branch_helper",
            "replace_branch_child",
            "apply_child_deletion_result",
            "delete_helper",
        ],
        &[key, key],
    );
    select("tree_store::btree_base", &["branch_separator"], &[key]);
    select("tree_store::btree_base::LeafBuilder::<'a, 'b>", &["build_split"], &[key]);
    select("tree_store::btree_base", &["pack_leaf_ranges"], &["core::ops::Range<usize>"]);
    select("tree_store::btree_base::BranchBuilder::<'a, 'b>", &["push_key"], &["&[u8]"]);
    select(
        "tree_store::btree_base::BranchBuilder::<'a, 'b>",
        &["push_all"],
        &["tree_store::page_store::base::PageImpl"],
    );
}

fn selection(dir: &TempDir, request: &Value, key: &str, tb: bool) -> Command {
    let mut cmd = page_capture(dir, request);
    if tb {
        cmd.arg("--experimental-tree-borrows");
    }
    each_root(key, |path, args| {
        if args.is_empty() {
            cmd.arg("--select").arg(path);
        } else {
            cmd.arg("--instantiate").arg(json!({"path": path, "args": args}).to_string());
        }
    });
    cmd
}

fn expected_roots(key: &str) -> BTreeMap<String, String> {
    let mut expected = BTreeMap::new();
    each_root(key, |path, args| {
        let specialized = match args {
            [] => path.to_owned(),
            [k, v] => path.replace("<'a, 'b, K, V>", &format!("<'_, '_, {k}, {v}>")),
            [arg] => {
                let path = path.replace("<'a, 'b>", "<'_, '_>");
                let arg = arg.replace("core::ops::Range", "core::ops::range::Range");
                if path.ends_with("::build_split") {
                    format!("{path}::<'_, {arg}>")
                } else {
                    format!("{path}::<{arg}>")
                }
            }
            _ => panic!("unexpected specialization: {path} {args:?}"),
        };
        assert!(expected.insert(specialized, path.to_owned()).is_none());
    });
    assert_eq!(expected.len(), ROOTS);
    expected
}

fn boundary(cmd: &mut Command, services: &[&str]) {
    for &path in services {
        cmd.args(["--assume-stub", path]);
    }
}

// Keep the original scan visible. It also reaches implementations
// behind the page-store interface. The second run must be clean.
// None is diagnostic only. Even an empty explicit list requires
// success and an empty report.
pub(super) fn scan(mut cmd: Command, services: Option<&[&str]>) -> Value {
    boundary(&mut cmd, services.unwrap_or_default());
    let out = cmd.arg("--report-unsupported").output().unwrap();
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    if services.is_none() && result["status"] == "unsupported" {
        assert_eq!(out.status.code(), Some(1));
        let items = result["report"]["by_item"].as_object().unwrap();
        let mut reasons = BTreeMap::new();
        for sites in items.values() {
            let sites = sites.as_array().unwrap();
            assert!(!sites.is_empty());
            for diagnostic in sites {
                let reason = diagnostic["reason"].as_str().unwrap();
                assert!(!reason.trim().is_empty());
                *reasons.entry(reason).or_insert(0usize) += 1;
            }
        }
        assert_eq!(result["report"]["by_reason"], json!(reasons));
        let count: usize = reasons.values().sum();
        assert!(count > 0);
        eprintln!("Including the page store: {count} sites in {} items", items.len());
        return result;
    }
    assert!(out.status.success(), "{out:?}");
    assert_eq!(result, json!({"status":"reported","report":{"by_item":{},"by_reason":{}}}));
    result
}

fn capture(dir: &TempDir, cmd: Command, key: &str) {
    let manifest = checked_capture(dir, cmd, ROOTS, BODIES, &SERVICES);
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(super::matches_selection(&manifest, &expected_roots(key)), "{key}");

    // AdapterCases addresses these bodies by their captured indices.
    // Check each name before running a probe against its local slots.
    assert_eq!(
        bodies[91]["identity"],
        "rust-path-v1::tree_store::btree_base::OwnedEntryBuffer::entries::{closure#0}"
    );
    let owner =
        format!("rust-path-v1::tree_store::btree_mutator::MutateHelper::<'_, '_, {key}, {key}>");
    for (index, method) in [
        (125, "replace_leaf_children::{closure#2}"),
        (127, "splice_insert_run::{closure#1}"),
        (153, "replace_leaf_children::{closure#1}"),
        (176, "build_replacement_leaves"),
        (196, "replace_leaf_children"),
    ] {
        assert_eq!(bodies[index]["identity"], format!("{owner}::{method}"));
    }

    // Preserve the Drop terminators on both exits of each reversed
    // path iterator. No cleanup walk is synthesized during capture.
    for (i, slot, expected) in
        [(194, 33, [32, 36]), (195, 29, [35, 41]), (196, 219, [147, 153]), (197, 62, [110, 121])]
    {
        let drops: Vec<_> = bodies[i]["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .filter_map(|(block, body)| {
                let term = &body["terminator"];
                (term["kind"] == "drop"
                    && term["place"]["local"] == slot
                    && term["place"]["projection"] == json!([]))
                .then_some(block)
            })
            .collect();
        assert_eq!(drops, expected, "body {i}, local {slot}");
    }
}

pub(super) fn checked_capture(
    dir: &TempDir,
    mut cmd: Command,
    roots: usize,
    total: usize,
    services: &[&str],
) -> Value {
    boundary(&mut cmd, services);
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(result["status"], "captured");
    assert_eq!(result["selected_count"], roots);
    let capture = dir.path().join("capture");
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), total);
    assert_eq!(manifest["configuration"]["assumed_stubs"], json!(services));
    let external: Vec<_> = bodies
        .iter()
        .filter(|b| super::external_flag(b).expect("capture body with Boolean external flag"))
        .map(|b| b["identity"].as_str().unwrap().strip_prefix("rust-path-v1::").unwrap())
        .collect();
    assert_eq!(external, services);
    manifest
}

fn shard_count(capture: &Path, total: usize) -> usize {
    let shards: Value =
        serde_json::from_slice(&fs::read(capture.join("capture_shards.json")).unwrap()).unwrap();
    assert_eq!(shards["total_bodies"], total);
    let count = shards["shards"].as_array().unwrap().len();
    assert!((1..=total).contains(&count));
    count
}

// Each input has its own module names so both can coexist with the
// primary selection. Preserve the shard order and the global ids.
// The pinned kernel test below checks the renamed program against
// the original by definitional equality.
fn supplemental(capture: &Path, name: &str, mut add: impl FnMut(&str, String)) {
    let unit = format!("{name}Program");
    let part = format!("{name}Part");
    let read = |source: &str| {
        fs::read_to_string(capture.join(format!("{source}.lean")))
            .unwrap()
            .replace("Captured.Shard_", &part)
            .replace("namespace Captured", &format!("namespace {unit}"))
            .replace("end Captured", &format!("end {unit}"))
            .replace("_root_.List", "List")
            .replace("_root_.Char.ofNat", "Char.ofNat")
            .replace("_root_.String.ofList", "String.ofList")
    };
    for i in 0..shard_count(capture, BODIES) {
        add(&format!("{part}{i:03}"), read(&format!("Captured/Shard_{i:03}")));
    }
    add(&unit, read("Captured"));
}

const FORMATS: [(&str, &str); 2] = [("u64", "Word"), ("&[u8]", "Byte")];

pub(super) fn programs(
    inventory: &mut super::ordered::Inventory,
    mut add: impl FnMut(&str, &str, String),
) {
    for (key, name) in FORMATS {
        let (dir, request) = stage_redb();
        capture(&dir, selection(&dir, &request, key, false), key);
        inventory.capture(&format!("{name}Program"), &dir.path().join("capture"));
        supplemental(&dir.path().join("capture"), name, |module, text| {
            inventory.source(module, &text);
            add(module, "specification", text)
        });
    }
}

pub(super) const ADMISSION_PRELUDE: &str = include_str!("writer/AdmissionBlocks.lean");

// Checking all iterator uses in one reduction can exhaust the Lean
// kernel's memory on insert_helper and apply_child_deletion_result.
// Keep both the static admission predicate and the memory limit intact.
pub(super) fn admission_case(cases: &mut String, model: &str, i: usize, blocks: usize) {
    let mut extra = String::new();
    if model == "V2" && blocks > 230 {
        writeln!(
            cases,
            "private theorem opq{i} : bodyIteratorsOpaqueV2 Captured.body_{i} = true := by
  apply opaqueBlocks
  · decide +kernel"
        )
        .unwrap();
        for _ in (32..blocks).step_by(32) {
            cases.push_str("  refine batch 32 ?_ ?_\n  · decide +kernel\n");
        }
        cases.push_str("  decide +kernel\n");
        extra = format!("opq{i}, ");
    }
    writeln!(
        cases,
        "theorem ok{i} : MirBodyAdmitted{model} Captured.program Captured.body_{i} = true := by
  simp only [MirBodyAdmitted{model}, BodyStaticAdmitted{model}, StubBodyStaticAdmitted{model},
    programRecTysAndVTablesAdmittedV2, localsOk, {extra}Bool.and_true]
  decide +kernel"
    )
    .unwrap();
}

// The program has one trie check shared by all bodies. Prove it once,
// then check local admission in batches. The concluding kernel check
// compares their concatenation with the driver's actual list, including
// all call ids after shard planning.
pub(super) fn admission(
    capture: &Path,
    model: &str,
    total: usize,
    supplemental_name: Option<&str>,
    examples: &[(&str, &str)],
) {
    let lib = anneal_testkit::captured_lean::workspace_lean_lib(
        &tools().lean,
        &["Trusted/Framework/Instances"],
    );
    let count = shard_count(capture, total);
    for shard in 0..count {
        compile_mir(capture, &lib, &format!("Captured/Shard_{shard:03}"), "-M4096");
    }
    compile_mir(capture, &lib, "Captured", "-M4096");
    let prove = |name: &str, source: &str| {
        fs::write(capture.join(format!("{name}.lean")), source).unwrap();
        compile_mir(capture, &lib, name, "-M4096");
    };
    prove("PlainTypes", include_str!("writer/PlainTypes.lean"));
    let meta = if model == "Tb" { "Captured.tbProgramMeta" } else { "{}" };
    prove(
        "MutatorTypes",
        &format!(
            "prelude
import Init.NotationExtra
import Captured
import PlainTypes
open Trusted.MirAst Trusted.MirSemantics
noncomputable def AdapterRun.progMeta : TbProgramMeta := {meta}
theorem localsOk : programRecTysAdmittedV2 Captured.program = true := by
  apply PlainTypes.admitted rfl
  decide +kernel
"
        ),
    );
    prove("RedbKernel", include_str!("writer/RedbKernel.lean"));
    prove("AdapterRun", include_str!("writer/AdapterRun.lean"));
    for &(module, source) in examples {
        prove(module, source);
    }
    if let Some(name) = supplemental_name {
        supplemental(capture, name, |module, text| prove(module, &text));
        prove(
            "SameProgram",
            &format!(
                "prelude
import Captured
import {name}Program
import RedbKernel
example : {name}Program.program = Captured.program := by redb_kernel_refl
"
            ),
        );
    }
    let manifest: Value =
        serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
    let program = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(program.len(), total);
    let pred = format!("MirBodyAdmitted{model} Captured.program");
    // Prove admission in short groups. A single cons chain for
    // the whole API exceeds Lean's elaborator recursion bound.
    let mut imports = String::from("prelude\nimport RedbKernel\nimport Init.Data.List.Lemmas\n");
    let mut groups = Vec::new();
    let mut proofs = Vec::new();
    for start in (0..total).step_by(20) {
        let module = format!("Admission{start}");
        let mut cases = format!(
            "{ADMISSION_PRELUDE}\nprivate theorem cons {{bs : List Body}} {{b : Body}} (h : {pred} b = true)
    (t : bs.all ({pred}) = true) : (b :: bs).all ({pred}) = true := by
  rw [List.all_cons, h, t, Bool.and_self]
"
        );
        let mut bodies = Vec::new();
        let mut chain = String::new();
        for (i, body) in program.iter().enumerate().skip(start).take(20) {
            bodies.push(format!("Captured.body_{i}"));
            write!(chain, "cons ok{i} (").unwrap();
            admission_case(&mut cases, model, i, body["blocks"].as_array().unwrap().len());
        }
        writeln!(
            cases,
            "def group{start} : List Body := [{}]
theorem part{start} : group{start}.all ({pred}) = true :=
  {chain}rfl{}",
            bodies.join(", "),
            ")".repeat(bodies.len())
        )
        .unwrap();
        prove(&module, &cases);
        groups.push(format!("group{start}"));
        proofs.push(format!("part{start}"));
        writeln!(imports, "import {module}").unwrap();
    }
    prove(
        "Mutator",
        &format!(
            "{imports}open Trusted.MirAst Trusted.MirSemantics
private theorem groups : Captured.program.bodies = {} := by redb_kernel_refl
theorem admitted : Captured.program.bodies.all ({pred}) = true := by
  rw [groups]
  simp only [List.all_append, Bool.and_self, {}]
",
            groups.join(" ++ "),
            proofs.join(", ")
        ),
    );
}

pub(super) fn check() {
    // Run the exact single-root reproducer from #140. Its closure
    // can differ from the union of the 67 selections below.
    {
        let (dir, request) = stage_redb();
        let insert = || {
            let mut cmd = page_capture(&dir, &request);
            let path = "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert_helper";
            cmd.arg("--instantiate").arg(json!({"path": path, "args": ["u64","u64"]}).to_string());
            cmd
        };
        eprintln!("Checking insert_helper::<u64, u64> alone in V2");
        scan(insert(), None);
        scan(insert(), Some(&SERVICES));
    }
    for (key, name) in FORMATS {
        for tb in [false, true] {
            let model = if tb { "Tb" } else { "V2" };
            eprintln!("Checking {key} in {model}");
            let (dir, request) = stage_redb();
            let command = || selection(&dir, &request, key, tb);
            scan(command(), None);
            scan(command(), Some(&SERVICES));
            capture(&dir, command(), key);
            admission(
                &dir.path().join("capture"),
                model,
                BODIES,
                (!tb).then_some(name),
                &[("AdapterCases", include_str!("writer/AdapterCases.lean"))],
            );
        }
    }
}
