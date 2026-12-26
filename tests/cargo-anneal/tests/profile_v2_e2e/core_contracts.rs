// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core` library contracts and sysroot arithmetic Profile v2 regressions.

use std::{fs, path::Path, process::Command};

use anneal_testkit::{VerifyReceipt, no_std_sysroot};
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{run_request, run_request_with_args, structs_request, tools};

const CORE_CONTRACTS_LIB: &str = include_str!("../fixtures/profile_v2_core_contracts/lib.rs");
const CORE_CONTRACTS_SPEC: &str = include_str!("../fixtures/profile_v2_core_contracts/Spec.lean");
const CORE_CONTRACTS_PROOF: &str = include_str!("../fixtures/profile_v2_core_contracts/Proof.lean");
const SYSROOT_ARITH_LIB: &str = include_str!("../fixtures/profile_v2_sysroot_arith/lib.rs");
const SYSROOT_ARITH_SPEC: &str = include_str!("../fixtures/profile_v2_sysroot_arith/Spec.lean");
const SYSROOT_ARITH_PROOF: &str = include_str!("../fixtures/profile_v2_sysroot_arith/Proof.lean");

/// Profile v2 E2E test for Slice 1B `core` contracts (`Range<usize>` subslice,
/// `Option` unwrap/is_some/take/discriminant/downcast, scalar checked,
/// saturating, min, shift, leading_zeros, and `is_multiple_of`,
/// `slice::is_empty`, and `core::mem::replace`).
pub(crate) fn verifies_core_contracts_and_rejects_missing_preconditions() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), CORE_CONTRACTS_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), CORE_CONTRACTS_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), CORE_CONTRACTS_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "profile_v2_core_contracts",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean",
                 "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let ok = run_request(dir.path(), "core-contracts-ok", &request);
    ok.expect_ok("crate_verified");
    let cap_json_path = dir.path().join("artifacts-core-contracts-ok/capture/capture.json");
    let capture_json: Value = serde_json::from_slice(&fs::read(cap_json_path).unwrap()).unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");

    // Positive/negative twins for runtime `corePanicTrap` obligations: in each
    // pair `lib.rs` and `Proof.lean` are identical, Component 7
    // (`BodyVerifiedV2`) is fully discharged with zero metavariables against
    // `safetyPre := (· = okQuery)`, and only `Spec.testQuery` / `expectedOut`
    // changes from an admitted query (`expect_ok`) to a trapping query that
    // fails `rfl` on `BehaviorV2` (`corePanicTrap`).
    const TWIN_PROOF: &str = "\
prelude
import Spec
import Expected
import Anneal.MirWp
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
theorem verify : Expected.claim := by
  have _ : ValidEntryArgsV2 Captured.body_0 Spec.okQuery :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hOk :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.okQuery)
      (out := Spec.okOut)
      (fuel := 30) rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.okQuery := hSafe rfl
      cases hEq
      exact hOk.1
    | succ _ => cases hBody
  · refine ⟨0, Captured.body_0, rfl, rfl, ?_⟩
    exact (spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.testQuery)
      (out := Spec.expectedOut)
      (fuel := 30) rfl).2.1
end Proof
";

    let run_trap_twin = |subdir: &str,
                         crate_name: &str,
                         rust_src: &str,
                         pos_name: &str,
                         pos_spec: &str,
                         neg_name: &str,
                         neg_spec: &str| {
        let sub_dir = dir.path().join(subdir);
        let sub_rust = sub_dir.join("rust");
        let sub_lean = sub_dir.join("lean");
        fs::create_dir_all(&sub_rust).unwrap();
        fs::create_dir_all(&sub_lean).unwrap();
        fs::write(sub_rust.join("lib.rs"), rust_src).unwrap();
        fs::write(sub_lean.join("Proof.lean"), TWIN_PROOF).unwrap();
        let req = json!({
            "schema_version": 1,
            "compilation": {
                "source_root": sub_rust.to_str().unwrap(),
                "crate_root": "lib.rs",
                "crate_name": crate_name,
                "edition": "2024",
                "target": "x86_64-unknown-linux-gnu",
                "cfg": [],
                "source_files": ["lib.rs"]
            },
            "scope": {"kind": "crate"},
            "proof": {
                "source_root": sub_lean.to_str().unwrap(),
                "specification": "Spec.specs",
                "theorem": "Proof.verify",
                "sources": [
                    {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"}
                ]
            }
        });
        fs::write(sub_lean.join("Spec.lean"), pos_spec).unwrap();
        run_request(dir.path(), pos_name, &req).expect_ok("crate_verified");

        fs::write(sub_lean.join("Spec.lean"), neg_spec).unwrap();
        let neg = run_request(dir.path(), neg_name, &req);
        neg.expect_proof_failed();
        let detail = match &neg.receipt {
            VerifyReceipt::Failed(failure) => failure.detail.as_str(),
            VerifyReceipt::Verified(_) => "",
        };
        assert!(
            !detail.contains("command parser error")
                && !detail.contains("don't know how to synthesize")
                && !detail.contains("unassigned")
                && !detail.contains("Spec.okQuery"),
            "{neg_name} failed outside Spec.testQuery evaluation:\n{:?}",
            neg.receipt
        );
        assert!(
            detail.contains("Spec.testQuery")
                && detail.contains("execProgV2")
                && (detail.contains("Application type mismatch")
                    || detail.contains("not definitionally equal")
                    || detail.contains("Tactic `rfl` failed")),
            "{neg_name} did not fail on `rfl` over Spec.testQuery:\n{:?}",
            neg.receipt
        );
    };

    const SUBSLICE_SPEC_TMPL: &str = "\
prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def okQuery : Query :=
  { args :=
      [.slicePtr ⟨some 2, 0, .isize⟩ 2,
       .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩,
       .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩],
    callerMem :=
      ⟨[{ allocId := 2, alignLog2 := 0, mutability := .shared,
          bytes := [AllocByte.init 10 none, AllocByte.init 20 none],
          live := true }]⟩ }
def okOut : TerminalOut :=
  TerminalOut.returned
    ⟨.slicePtr ⟨some 2, 0, .isize⟩ 1, okQuery.callerMem⟩
def testQuery : Query := __TEST_QUERY__
def expectedOut : TerminalOut :=
  TerminalOut.returned
    ⟨.slicePtr ⟨some 2, __OUT_OFF__, .isize⟩ 1, testQuery.callerMem⟩
def safetyPre (_ : String) (q : Query) : Prop := q = okQuery
def property (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = \"rust-path-v1::subslice\" ∧
    BehaviorV2 (entryProgForBody p defId) testQuery expectedOut
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
";
    let subslice_pos =
        SUBSLICE_SPEC_TMPL.replace("__TEST_QUERY__", "okQuery").replace("__OUT_OFF__", "0");
    let subslice_oob = SUBSLICE_SPEC_TMPL
        .replace(
            "__TEST_QUERY__",
            "\n\
             \x20 { args :=\n\
             \x20     [.slicePtr ⟨some 2, 0, .isize⟩ 2,\n\
             \x20      .scalar ⟨.isize, false, BitVec.ofNat 128 3⟩,\n\
             \x20      .scalar ⟨.isize, false, BitVec.ofNat 128 4⟩],\n\
             \x20   callerMem := okQuery.callerMem }",
        )
        .replace("__OUT_OFF__", "3");
    run_trap_twin(
        "subslice_twin",
        "subslice_trap_twin",
        "pub unsafe fn subslice<'a>(s: &'a [u8], a: usize, b: usize) -> &'a [u8] {\n    &s[a..b]\n}\n",
        "core-contracts-inbounds-subslice",
        &subslice_pos,
        "core-contracts-oob-subslice",
        &subslice_oob,
    );

    const SUBSLICE_OPT_SPEC_TMPL: &str = "\
prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def noneOptU64Bytes : List AllocByte :=
  List.replicate 8 (AllocByte.init 0 none) ++
    List.replicate 8 AllocByte.uninit
def some42OptU64Bytes : List AllocByte :=
  (AllocByte.init 1 none :: List.replicate 7 (AllocByte.init 0 none)) ++
    (AllocByte.init 42 none :: List.replicate 7 (AllocByte.init 0 none))
def okQuery : Query :=
  { args :=
      [.slicePtr ⟨some 2, 0, .isize⟩ 2,
       .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩,
       .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩],
    callerMem :=
      ⟨[{ allocId := 2, alignLog2 := 3, mutability := .shared,
          bytes := noneOptU64Bytes ++ some42OptU64Bytes,
          live := true }]⟩ }
def okOut : TerminalOut :=
  TerminalOut.returned
    ⟨.slicePtr ⟨some 2, 0, .isize⟩ 1, okQuery.callerMem⟩
def testQuery : Query := __TEST_QUERY__
def expectedOut : TerminalOut :=
  TerminalOut.returned
    ⟨.slicePtr ⟨some 2, __OUT_OFF__, .isize⟩ 1, testQuery.callerMem⟩
def safetyPre (_ : String) (q : Query) : Prop := q = okQuery
def property (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = \"rust-path-v1::subslice_opt\" ∧
    BehaviorV2 (entryProgForBody p defId) testQuery expectedOut
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
";
    let subslice_opt_pos =
        SUBSLICE_OPT_SPEC_TMPL.replace("__TEST_QUERY__", "okQuery").replace("__OUT_OFF__", "0");
    let subslice_opt_oob = SUBSLICE_OPT_SPEC_TMPL
        .replace(
            "__TEST_QUERY__",
            "\n\
             \x20 { args :=\n\
             \x20     [.slicePtr ⟨some 2, 0, .isize⟩ 2,\n\
             \x20      .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩,\n\
             \x20      .scalar ⟨.isize, false, BitVec.ofNat 128 3⟩],\n\
             \x20   callerMem := okQuery.callerMem }",
        )
        .replace("__OUT_OFF__", "32");
    run_trap_twin(
        "subslice_opt_twin",
        "subslice_opt_trap_twin",
        "pub unsafe fn subslice_opt<'a>(s: &'a [Option<u64>], a: usize, b: usize) -> &'a [Option<u64>] {\n    &s[a..b]\n}\n",
        "core-contracts-inbounds-subslice-opt-none",
        &subslice_opt_pos,
        "core-contracts-oob-subslice-opt-none",
        &subslice_opt_oob,
    );

    const UNWRAP_SPEC_TMPL: &str = "\
prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def okQuery : Query :=
  { args := [.optionVal (some (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩))],
    callerMem := ⟨[]⟩ }
def okOut : TerminalOut :=
  TerminalOut.returned
    ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩, ⟨[]⟩⟩
def testQuery : Query := __TEST_QUERY__
def expectedOut : TerminalOut :=
  TerminalOut.returned
    ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 __OUT_VAL__⟩, ⟨[]⟩⟩
def safetyPre (_ : String) (q : Query) : Prop := q = okQuery
def property (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = \"rust-path-v1::opt_unwrap\" ∧
    BehaviorV2 (entryProgForBody p defId) testQuery expectedOut
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
";
    let unwrap_pos =
        UNWRAP_SPEC_TMPL.replace("__TEST_QUERY__", "okQuery").replace("__OUT_VAL__", "7");
    let unwrap_none = UNWRAP_SPEC_TMPL
        .replace("__TEST_QUERY__", "{ args := [.optionVal none], callerMem := ⟨[]⟩ }")
        .replace("__OUT_VAL__", "0");
    run_trap_twin(
        "unwrap_twin",
        "unwrap_trap_twin",
        "pub unsafe fn opt_unwrap(x: Option<u64>) -> u64 {\n    x.unwrap()\n}\n",
        "core-contracts-some-unwrap",
        &unwrap_pos,
        "core-contracts-none-unwrap",
        &unwrap_none,
    );

    // Negative 3: mutate `subslicePost` length (`b - a` -> `b - a + 1`) against
    // unmodified `Proof.lean`, failing purely on the unprovable postcondition.
    let bad_post = CORE_CONTRACTS_SPEC.replace(
        "UInt64.ofNat (bSv.bits.toNat - aSv.bits.toNat)",
        "UInt64.ofNat (bSv.bits.toNat - aSv.bits.toNat + 1)",
    );
    assert_ne!(bad_post, CORE_CONTRACTS_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_post).unwrap();
    let neg3_name = "core-contracts-wrong-postcondition";
    run_request(dir.path(), neg3_name, &request).expect_proof_failed();
}

// Keep these files in the test binary for the archived test suite.
// ci/check_fixtures_lean.py treats *Proof.lean as a standalone fixture.
// Use *Proofs.lean for groups of helpers that need a specific capture.
macro_rules! layout_modules {
    ($($module:ident),+ $(,)?) => {
        &[$((
            stringify!($module),
            include_str!(concat!(
                "../fixtures/profile_v2_branch_layout/", stringify!($module), ".lean"
            )),
        )),+]
    };
}

struct LayoutCapture<'a> {
    module: &'a str,
    roots: &'a [&'a str],
    type_argument: Option<&'a str>,
}

const LEAF_READERS: LayoutCapture<'static> = LayoutCapture {
    module: "ReadMir",
    type_argument: None,
    roots: &[
        "tree_store::btree_base::LeafAccessor::<'a>::new",
        "tree_store::btree_base::LeafAccessor::<'a>::num_pairs",
        "tree_store::btree_base::LeafAccessor::<'a>::key_end",
        "tree_store::btree_base::LeafAccessor::<'a>::value_end",
        "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges",
        "tree_store::btree_base::LeafAccessor::<'a>::entry",
        "tree_store::btree_base::LeafAccessor::<'a>::value_range",
    ],
};

/// Additional Tree Borrows programs are inputs to conditional execution
/// theorems in the specification. Give each a distinct namespace and
/// use the spelling of the identity string constructors that the
/// specification parser admits. The reproduction checks equality with
/// the original capture in Lean.
fn tree_borrows_input(rust: &Path, name: &str, capture: &LayoutCapture<'_>) -> String {
    let module = capture.module;
    let tools = tools();
    let target = "x86_64-unknown-linux-gnu";
    let sysroot = no_std_sysroot(&tools.sysroot, target);
    let dir = TempDir::new().unwrap();
    let mut cmd = Command::new(tools.capture.as_ref().expect("resolve anneal-rustc-capture"));
    cmd.current_dir(rust)
        .args(["capture", "--sysroot"])
        .arg(sysroot)
        .args(["--crate-root", "lib.rs", "--source-file", "lib.rs"])
        .args(["--crate-name", name, "--edition", "2024", "--panic", "abort"])
        .args(["--overflow-checks", "--target", target, "--experimental-tree-borrows"])
        .arg("--out-dir")
        .arg(dir.path().join("artifacts"));
    for root in capture.roots {
        if let Some(arg) = capture.type_argument {
            cmd.arg("--instantiate").arg(json!({"path": root, "args": [arg]}).to_string());
        } else {
            cmd.args(["--select", root]);
        }
    }
    let output = cmd.output().expect("capture Tree Borrows input");
    assert!(output.status.success(), "{output:?}");
    let input = fs::read_to_string(dir.path().join("artifacts/Captured.lean")).unwrap();
    assert_eq!(input.lines().filter(|s| *s == "namespace Captured").count(), 1);
    assert_eq!(input.lines().filter(|s| *s == "end Captured").count(), 1);
    input
        .replace("_root_.List", "List")
        .replace("_root_.Char.ofNat", "Char.ofNat")
        .replace("_root_.String.ofList", "String.ofList")
        .replace("\nnamespace Captured\n", &format!("\nnamespace {module}\n"))
        .replace("\nend Captured\n", &format!("\nend {module}\n"))
}

struct LayoutProof<'a> {
    namespace: Option<&'a str>,
    specs: &'a [(&'a str, &'a str)],
    proofs: &'a [(&'a str, &'a str)],
    extra: &'a [LayoutCapture<'a>],
}

fn check_layout(
    name: &str,
    source: &str,
    inputs: LayoutProof<'_>,
    scope: Value,
    mutation: Option<(&str, &str)>,
) {
    let dir = TempDir::new().unwrap();
    let rust = dir.path().join("rust");
    let lean = dir.path().join("lean");
    fs::create_dir(&rust).unwrap();
    fs::create_dir(&lean).unwrap();
    let source = match mutation {
        None => source.to_owned(),
        Some((original, changed)) => {
            assert_eq!(source.matches(original).count(), 1);
            source.replace(original, changed)
        }
    };
    fs::write(rust.join("lib.rs"), source).unwrap();

    let expected = match scope["kind"].as_str() {
        Some("crate") => "crate_verified",
        Some("selected_unit") => "selected_unit_verified",
        _ => panic!("unknown layout fixture scope"),
    };
    let mut request = structs_request(&rust, &lean, name, scope);
    request["compilation"]["edition"] = json!("2024");
    request["compilation"]["panic"] = json!("abort");
    request["compilation"]["overflow_checks"] = json!(true);
    let proof = &mut request["proof"];
    if let Some(ns) = inputs.namespace {
        proof["specification_module"] = json!(format!("{ns}Spec"));
        proof["specification"] = json!(format!("{ns}.specs"));
        proof["theorem_module"] = json!(format!("{ns}Verify"));
        proof["theorem"] = json!(format!("{ns}.verify"));
    }
    let modules = proof["sources"].as_array_mut().unwrap();
    modules.clear();
    for capture in inputs.extra {
        let module = capture.module;
        let text = tree_borrows_input(&rust, name, capture);
        let path = format!("{module}.lean");
        fs::write(lean.join(&path), text).unwrap();
        modules.push(json!({"module": module, "path": path, "role": "specification"}));
    }
    for (role, files) in [("specification", inputs.specs), ("proof", inputs.proofs)] {
        for &(module, text) in files {
            let path = format!("{module}.lean");
            fs::write(lean.join(&path), text).unwrap();
            modules.push(json!({"module": module, "path": path, "role": role}));
        }
    }

    // Kernel replay of the combined v2 and v3 proofs exceeds 2 GiB.
    // Match the pinned reproduction. Exporting checks the kernel during
    // elaboration too, avoiding a second build on proof rejection.
    let args: &[&str] = if inputs.extra.is_empty() {
        &[]
    } else {
        &["--lean-memory-mb", "4096", "--export-lean-lib"]
    };
    let result = run_request_with_args(dir.path(), name, &request, args);
    if mutation.is_some() {
        result.expect_proof_failed();
    } else {
        result.expect_ok(expected);
        result.expect_profile_v2_assumptions();
    }
}

/// Check the fixture with the contract used for pinned redb.
/// Keep the shared byte predicates in the reviewed specification closure.
pub(crate) fn check_page_readers(mutation: Option<(&str, &str)>) {
    let scope = json!({
        "kind": "selected_unit",
        "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
    });
    check_layout(
        "page_readers",
        include_str!("../fixtures/profile_v2_branch_layout/pages.rs"),
        LayoutProof {
            namespace: Some("Header"),
            extra: &[
                LEAF_READERS,
                LayoutCapture {
                    module: "BranchMir",
                    type_argument: Some("BorrowedPage"),
                    roots: &[
                        "tree_store::btree_base::BranchAccessor::<'b, T>::new",
                        "tree_store::btree_base::BranchAccessor::<'b, T>::count_children",
                        "tree_store::btree_base::BranchAccessor::<'b, T>::key",
                        "tree_store::btree_base::BranchAccessor::<'b, T>::child_page",
                        "tree_store::btree_base::BranchAccessor::<'b, T>::child_checksum",
                        "tree_store::btree_base::BranchAccessor::<'b, T>::num_keys",
                    ],
                },
            ],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                CountSpec,
                ReaderSpec,
                BranchInputSpec,
                BranchReaderSpec,
                LeafHeaderSpec,
                HeaderSpec
            ),
            proofs: layout_modules!(
                Tree,
                Decode,
                FieldBounds,
                PageInputProofs,
                HeaderSlice,
                HeaderRun,
                TbTrace,
                TbSteps,
                SharedTree,
                SharedHeap,
                SharedNodes,
                SharedSegment,
                SharedRange,
                SharedBorrow,
                SharedRelease,
                SharedRules,
                CountRoots,
                SharedRoots,
                CountLoad,
                CountSteps,
                SharedTypes,
                ReadTypes,
                CountRun,
                CountReceiver,
                WidthRead,
                SharedUse,
                SharedFrame,
                SharedOption,
                SharedArith,
                ReadRecord,
                KeySection,
                SharedCall,
                SharedReturn,
                SharedFinish,
                SharedMethod,
                SharedSeed,
                SharedEntry,
                SharedSubslice,
                SharedGet,
                SharedTry,
                SharedArray,
                SharedWord,
                WidthEffects,
                SharedData,
                ReaderCall,
                ReaderBounds,
                ReaderWidth,
                KeyCheck,
                ValueCheck,
                ReaderSlices,
                KeyFixed,
                ValueFixed,
                KeyTable,
                ValueTable,
                ReaderArray,
                OffsetRead,
                KeyStart,
                ValueStart,
                ReaderRanges,
                SharedPair,
                EntryReturn,
                EntrySlices,
                EntryCall,
                ReaderProofs,
                BranchRecord,
                BranchContext,
                BranchReceiver,
                BranchBorrow,
                BranchCount,
                BranchMemory,
                BranchPlain,
                BranchNumber,
                BranchWidth,
                BranchCall,
                BranchOffset,
                BranchStart,
                BranchChecksum,
                BranchKey,
                BranchConstruct,
                BranchChild,
                BranchEnd,
                BranchReadProofs,
                HeaderLaws,
                HeaderVerify
            ),
        },
        scope,
        mutation,
    );
}

// Place the mutator impls in the same module as their private reader
// methods. Keep the test a single source file, as required by check_layout.
fn leaf_source(operations: &str) -> String {
    const START: &str = "pub mod btree_base {";
    let pages = include_str!("../fixtures/profile_v2_branch_layout/pages.rs");
    let (before, rest) = pages.split_once(START).unwrap();
    format!("{before}{START}\n{operations}\n{rest}")
}

const LEAF_EDITS: LayoutCapture<'static> = LayoutCapture {
    module: "EditMir",
    type_argument: None,
    roots: &[
        "tree_store::btree_base::LeafMutator::<'b>::insert",
        "tree_store::btree_base::LeafMutator::<'b>::replace",
    ],
};

pub(crate) fn check_leaf_edits(mutation: Option<(&str, &str)>) {
    let source = leaf_source(include_str!("../fixtures/profile_v2_branch_layout/edits.rs"));
    check_layout(
        "leaf_edits",
        &source,
        LayoutProof {
            namespace: Some("Edits"),
            extra: &[
                LEAF_READERS,
                LEAF_EDITS,
                LayoutCapture {
                    module: "PatchMir",
                    type_argument: None,
                    roots: &["tree_store::btree_base::LeafPageMut::<'a>::replace_value"],
                },
                LayoutCapture {
                    module: "SpaceMir",
                    type_argument: Some("SpacePage"),
                    roots: &[
                        "tree_store::btree_base::LeafMutator::<'b>::sufficient_insert_inplace_space",
                        "tree_store::btree_base::LeafMutator::<'b>::sufficient_replace_inplace_space",
                    ],
                },
            ],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                CountSpec,
                ReaderSpec,
                LeafHeaderSpec,
                LeafBuildSpec,
                LeafInputSpec,
                EditInputSpec,
                LeafEditSpec,
                EditExecSpec,
                EditTailSpec,
                InsertTailSpec,
                EditTraceSpec,
                SpaceSpec,
                DispatchDataSpec,
                DispatchBlockSpec,
                DispatchSpec,
                EditRouteSpec,
                InsertRouteSpec,
                SpaceRouteSpec,
                EditViewsSpec,
                EditsSpec
            ),
            proofs: layout_modules!(
                HeaderSlice,
                HeaderRun,
                PageInputProofs,
                Tree,
                Decode,
                FieldBounds,
                SharedTypes,
                ReadTypes,
                SharedTree,
                SharedHeap,
                SharedRange,
                SharedNodes,
                SharedBorrow,
                SharedSegment,
                SharedRelease,
                SharedRules,
                CountRoots,
                SharedRoots,
                CountLoad,
                CountSteps,
                TbTrace,
                CountRun,
                CountReceiver,
                WidthRead,
                TbSteps,
                SharedArith,
                SharedOption,
                SharedUse,
                SharedFrame,
                ReadRecord,
                SharedCall,
                SharedReturn,
                SharedMethod,
                SharedFinish,
                SharedSeed,
                SharedEntry,
                SharedSubslice,
                SharedGet,
                KeySection,
                ReaderCall,
                ReaderBounds,
                WidthEffects,
                ReaderWidth,
                KeyCheck,
                SharedData,
                SharedTry,
                SharedWord,
                ReaderSlices,
                KeyTable,
                ValueCheck,
                ValueTable,
                SharedArray,
                ReaderArray,
                OffsetRead,
                KeyFixed,
                ValueFixed,
                KeyStart,
                ValueStart,
                ReaderRanges,
                EntryReturn,
                SharedPair,
                EntrySlices,
                EntryCall,
                ReaderProofs,
                HeaderLaws,
                WriterFields,
                EditShape,
                WriterTree,
                WriterHeap,
                WriterNodes,
                WriterEvents,
                WriterSegment,
                WriterBorrow,
                WriterRules,
                WriterSteps,
                EditContext,
                WriterFrame,
                WriterRoots,
                WriterEntry,
                EditState,
                WriterBytes,
                WriterIndex,
                WriterCopy,
                EditWrite,
                WriterRetire,
                WriterSpill,
                WriterSpillValues,
                EditTemp,
                WriterReference,
                WriterLive,
                WriterSlice,
                EditSlice,
                EditSigned,
                WriterArray,
                EditCell,
                EditLoad,
                EditReturn,
                EditWidth,
                EditFlow,
                EditModify,
                EditRecord,
                EditTypes,
                WriterSupported,
                EditStart,
                EditInvoke,
                EditHold,
                EditCount,
                LeafEditProofs,
                EditUpdate,
                WriterWithin,
                EditBlit,
                GuardConvert,
                WriterSource,
                TailBorrow,
                TailProofs,
                WriterSlots,
                InsertFrame,
                WriterOverflow,
                InsertEncode,
                InsertLayout,
                InsertMoveValue,
                InsertOpenValue,
                InsertKeepValue,
                InsertCopyValue,
                InsertAdvanceValueTable,
                InsertHeld,
                InsertOffsets,
                InsertKeepKey,
                InsertCopyKey,
                InsertAddressValueTable,
                InsertAdvanceKeyTable,
                InsertAddressKeyTable,
                WriterSwitch,
                InsertSkipValueTable,
                InsertPlaceValueTable,
                InsertFillValueTable,
                InsertSkipKeyTable,
                InsertPlaceKeyTable,
                WriterClear,
                InsertFreeKeyTable,
                InsertCleanup,
                InsertReturn,
                InsertCursors,
                EditTrace,
                GuardSigned,
                GuardWide,
                SpaceReplace,
                SpaceProofs,
                EditReplace,
                EditPatch,
                InsertRouteProofs,
                SpaceRouteInsert,
                EditViewsProofs,
                EditsVerify
            ),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
        mutation,
    );
}

pub(crate) fn check_leaf_removals(mutation: Option<(&str, &str)>) {
    let source = leaf_source(concat!(
        include_str!("../fixtures/profile_v2_branch_layout/edits.rs"),
        "\n",
        include_str!("../fixtures/profile_v2_branch_layout/removals.rs")
    ));
    check_layout(
        "leaf_removals",
        &source,
        LayoutProof {
            namespace: Some("Removals"),
            extra: &[
                LEAF_READERS,
                LEAF_EDITS,
                LayoutCapture {
                    module: "EraseMir",
                    type_argument: None,
                    roots: &[
                        "tree_store::btree_base::LeafMutator::<'b>::remove",
                        "tree_store::btree_base::LeafMutator::<'b>::remove_indices",
                    ],
                },
            ],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                CountSpec,
                ReaderSpec,
                LeafHeaderSpec,
                LeafBuildSpec,
                LeafInputSpec,
                EditInputSpec,
                LeafEditSpec,
                EditExecSpec,
                EditTailSpec,
                LeafEraseSpec,
                RemoveTailSpec,
                BulkTailSpec,
                EraseCalcSpec,
                BulkInputSpec,
                CompactSpec,
                EraseTraceSpec,
                DispatchDataSpec,
                DispatchBlockSpec,
                DispatchSpec,
                EraseRouteSpec,
                BulkRouteSpec,
                BulkMovesSpec,
                BulkScanSpec,
                RemovalsSpec,
                InsertTailSpec
            ),
            proofs: layout_modules!(
                HeaderSlice,
                HeaderRun,
                PageInputProofs,
                Tree,
                Decode,
                FieldBounds,
                SharedTypes,
                ReadTypes,
                SharedTree,
                SharedHeap,
                SharedRange,
                SharedNodes,
                SharedBorrow,
                SharedSegment,
                SharedRelease,
                SharedRules,
                CountRoots,
                SharedRoots,
                CountLoad,
                CountSteps,
                TbTrace,
                CountRun,
                CountReceiver,
                WidthRead,
                TbSteps,
                SharedArith,
                SharedOption,
                SharedUse,
                SharedFrame,
                ReadRecord,
                SharedCall,
                SharedReturn,
                SharedMethod,
                SharedFinish,
                SharedSeed,
                SharedEntry,
                SharedSubslice,
                SharedGet,
                KeySection,
                ReaderCall,
                ReaderBounds,
                WidthEffects,
                ReaderWidth,
                KeyCheck,
                SharedData,
                SharedTry,
                SharedWord,
                ReaderSlices,
                KeyTable,
                ValueCheck,
                ValueTable,
                SharedArray,
                ReaderArray,
                OffsetRead,
                KeyFixed,
                ValueFixed,
                KeyStart,
                ValueStart,
                ReaderRanges,
                EntryReturn,
                SharedPair,
                EntrySlices,
                EntryCall,
                ReaderProofs,
                HeaderLaws,
                WriterFields,
                EditShape,
                WriterTree,
                WriterHeap,
                WriterNodes,
                WriterEvents,
                WriterSegment,
                WriterBorrow,
                WriterRules,
                WriterSteps,
                EditContext,
                WriterFrame,
                WriterRoots,
                WriterEntry,
                EditState,
                WriterBytes,
                WriterIndex,
                WriterCopy,
                EditWrite,
                WriterWithin,
                EditBlit,
                WriterReference,
                WriterLive,
                WriterSlice,
                EditSlice,
                WriterSupported,
                WriterSource,
                WriterSlots,
                RemoveFrame,
                WriterOverflow,
                WriterSpill,
                WriterSpillValues,
                WriterArray,
                EditSigned,
                RemoveEncode,
                WriterRetire,
                EditTemp,
                RemoveLayout,
                RemoveMoveKeyTable,
                RemoveKeySlots,
                RemoveMoveValueTable,
                RemoveFirst,
                RemoveValueSlots,
                RemoveMoveKeys,
                RemoveSecond,
                RemoveMoveValues,
                RemoveThird,
                WriterSwitch,
                EditReturn,
                CompactState,
                CompactStart,
                EditRecord,
                EditTypes,
                EditStart,
                RemoveEntry,
                LeafEraseProofs,
                RemoveProofs,
                BulkHold,
                CursorCheck,
                BulkProofs,
                EraseCalcStep,
                GuardConvert,
                GuardSigned,
                EraseBudget,
                BulkArgs,
                EditCell,
                EditLoad,
                EditWidth,
                EditFlow,
                EditModify,
                EditInvoke,
                EditHold,
                EditCount,
                LeafEditProofs,
                EditUpdate,
                CompactSlots,
                CompactPut,
                CompactProofs,
                EraseTraceProofs,
                EraseReads,
                EraseSingle,
                BulkBounds,
                BulkKeys,
                BulkScan,
                EraseCalls,
                RemovalsVerify
            ),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
        mutation,
    );
}

pub(crate) fn check_raw_leaf_builder(mutation: Option<(&str, &str)>) {
    check_layout(
        "raw_leaf_builder",
        include_str!("../fixtures/profile_v2_branch_layout/leaf_builder.rs"),
        LayoutProof {
            namespace: Some("LeafNew"),
            extra: &[LayoutCapture {
                module: "LeafMir",
                type_argument: None,
                roots: &[
                    "tree_store::btree_base::RawLeafBuilder::<'a>::new",
                    "tree_store::btree_base::RawLeafBuilder::<'a>::append",
                    "<tree_store::btree_base::RawLeafBuilder<'_> as core::ops::drop::Drop>::drop",
                ],
            }],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                WriteSpec,
                LeafBuildSpec,
                LeafInputSpec,
                LeafExecSpec,
                LeafNewSpec
            ),
            proofs: layout_modules!(
                Tree,
                Decode,
                FieldBounds,
                PageInputProofs,
                WriteMemory,
                WriteCount,
                WriteTag,
                WriteCopy,
                WriteRun,
                WriteInput,
                LeafBuildProofs,
                LeafNewRun,
                TbTrace,
                TbSteps,
                SharedArith,
                SharedTree,
                SharedHeap,
                SharedUse,
                WriterFields,
                LeafRecord,
                SharedTypes,
                LeafTypes,
                SharedFrame,
                SharedCall,
                SharedReturn,
                SharedRange,
                SharedNodes,
                SharedBorrow,
                SharedSegment,
                SharedRelease,
                SharedRules,
                SharedMethod,
                CountRoots,
                SharedRoots,
                SharedFinish,
                SharedSeed,
                WriterTree,
                WriterHeap,
                WriterNodes,
                WriterEvents,
                WriterSegment,
                WriterBorrow,
                WriterRules,
                WriterFrame,
                WriterRoots,
                WriterEntry,
                WriterSupported,
                LeafTypesEntry,
                WriterSteps,
                LeafContext,
                LeafCall,
                LeafState,
                LeafEnds,
                LeafStart,
                LeafSlots,
                WriterReference,
                LeafSlice,
                WriterBytes,
                WriterIndex,
                LeafLoan,
                WriterCopy,
                LeafWrite,
                LeafWidth,
                WriterSource,
                LeafArgument,
                LeafPlan,
                LeafLocals,
                SharedOption,
                SharedSubslice,
                SharedArray,
                WriterSlice,
                WriterSliceOffset,
                WriterRetire,
                WriterSpill,
                WriterSpillValues,
                WriterSpillLeaf,
                LeafTemp,
                LeafOffset,
                WriterLive,
                LeafReturn,
                LeafScalar,
                WriterOverflow,
                LeafIncrement,
                WriterArray,
                LeafEncode,
                LeafArray,
                WriterCompare,
                LeafCheckWidths,
                LeafSection,
                LeafBudget,
                LeafKeyEnd,
                LeafValueEnd,
                LeafPositions,
                LeafMarkSlot,
                LeafPayload,
                LeafAppend,
                LeafPanicking,
                LeafDrop,
                LeafExecProofs,
                LeafNewVerify
            ),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::RawLeafBuilder::<'a>::new"],
        }),
        mutation,
    );
}

pub(crate) fn check_raw_branch_builder(mutation: Option<(&str, &str)>) {
    check_layout(
        "raw_branch_builder",
        include_str!("../fixtures/profile_v2_branch_layout/branch_builder.rs"),
        LayoutProof {
            namespace: Some("BranchNew"),
            extra: &[LayoutCapture {
                module: "RawMir",
                type_argument: None,
                roots: &[
                    "tree_store::btree_base::RawBranchBuilder::<'b>::new",
                    "tree_store::btree_base::RawBranchBuilder::<'b>::write_first_page",
                    "tree_store::btree_base::RawBranchBuilder::<'b>::write_nth_key",
                    "tree_store::btree_base::BranchMutator::<'b>::write_child_page",
                    "<tree_store::btree_base::RawBranchBuilder<'_> as core::ops::drop::Drop>::drop",
                ],
            }],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                WriteSpec,
                BranchBuildSpec,
                LeafBuildSpec,
                LeafInputSpec,
                RawInputSpec,
                RawExecSpec,
                BranchNewSpec
            ),
            proofs: layout_modules!(
                Tree,
                Decode,
                FieldBounds,
                PageInputProofs,
                WriteMemory,
                WriteCount,
                WriteTag,
                WriteCopy,
                WriteRun,
                WriteInput,
                BranchBuildProofs,
                BranchNewRun,
                CountRoots,
                TbTrace,
                TbSteps,
                SharedArith,
                SharedTree,
                SharedHeap,
                SharedUse,
                WriterFields,
                RawShape,
                WriterTree,
                SharedRange,
                SharedRelease,
                SharedNodes,
                SharedBorrow,
                SharedSegment,
                SharedRules,
                WriterHeap,
                WriterNodes,
                WriterEvents,
                WriterSegment,
                WriterBorrow,
                WriterRules,
                SharedFrame,
                WriterSteps,
                SharedCall,
                SharedReturn,
                SharedMethod,
                RawContext,
                SharedRoots,
                SharedFinish,
                SharedSeed,
                WriterFrame,
                WriterRoots,
                WriterEntry,
                RawState,
                WriterBytes,
                WriterIndex,
                RawLoan,
                WriterCopy,
                RawWrite,
                WriterRetire,
                RawDispose,
                WriterSpill,
                WriterSpillValues,
                RawTemp,
                RawPlace,
                WriterReference,
                RawSlice,
                RawPure,
                WriterLive,
                SharedOption,
                SharedSubslice,
                SharedArray,
                WriterArray,
                RawCast,
                RawEncode,
                RawMaterial,
                SharedTypes,
                WriterSupported,
                RawTypesEntry,
                RawStart,
                RawReturn,
                WriterCompare,
                RawScalar,
                RawRecord,
                RawBegin,
                RawIndex,
                RawCall,
                RawWidth,
                RawSection,
                RawPayloadKey,
                RawPayload,
                RawOffset,
                WriterSlice,
                RawKeyEnd,
                RawPrior,
                RawIncrement,
                RawAssert,
                RawAddress,
                RawStep,
                RawChildProofs,
                BranchNewVerify
            ),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::RawBranchBuilder::<'b>::new"],
        }),
        mutation,
    );
}

/// Verify all four leaf occupancy functions over every valid input. The
/// strict merge threshold matters when the used size is exactly one third.
pub(crate) fn verifies_leaf_occupancy() {
    let boundary = ("used < capacity / 3", "used <= capacity / 3");
    for mutation in [None, Some(boundary)] {
        check_layout(
            "occupancy",
            include_str!("../fixtures/profile_v2_occupancy/lib.rs"),
            LayoutProof {
                namespace: None,
                extra: &[],
                specs: &[("Spec", include_str!("../fixtures/profile_v2_occupancy/Spec.lean"))],
                proofs: &[("Proof", include_str!("../fixtures/profile_v2_occupancy/Proof.lean"))],
            },
            json!({"kind": "crate"}),
            mutation,
        );
    }
}

/// Keep each complete verification in a separate test so the positive
/// case and each independent mutation have their own time budget.
pub(crate) fn check_branch_layout(mutation: Option<(&str, &str)>) {
    // Include the u64 instantiation and every other entry in the
    // fixture. The proof binds all eleven bodies to their identities.
    let scope = json!({
        "kind": "selected_unit",
        "roots": [
            "tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes",
            "tree_store::btree_cursor::Position::<'a>::from_lower_bound",
            "tree_store::btree_cursor::Position::<'a>::from_upper_bound",
            "tree_store::page_store::base::PageNumber::serialized_size",
            "tree_store::page_store::base::PageNumber::to_le_bytes",
            "tree_store::page_store::base::PageNumber::from_le_bytes",
            "<u64 as types::Key>::compare",
        ],
        "instantiations": [
            {"path": "tree_store::btree_base::branch_separator", "args": ["u64"]}
        ]
    });
    check_layout(
        "branch_layout",
        include_str!("../fixtures/profile_v2_branch_layout/lib.rs"),
        LayoutProof {
            namespace: None,
            extra: &[],
            specs: layout_modules!(Spec),
            proofs: layout_modules!(
                Tree,
                Occupancy,
                Decode,
                PageCodec,
                Lex,
                Map,
                WordOrder,
                WordDecode,
                WordCompare,
                Fixed,
                Proof,
            ),
        },
        scope,
        mutation,
    );
}

/// Exercise a borrow, a local call and an overflowing assertion on actual
/// captured code. Replacing checked addition by wrapping must fail.
pub(crate) fn verifies_symbolic_calls() {
    let wrapping = ("a + b", "a.wrapping_add(b)");
    for mutation in [None, Some(wrapping)] {
        check_layout(
            "symexec",
            include_str!("../fixtures/profile_v2_symbolic_calls/lib.rs"),
            LayoutProof {
                namespace: None,
                extra: &[],
                specs: &[("Spec", include_str!("../fixtures/profile_v2_symbolic_calls/Spec.lean"))],
                proofs: &[(
                    "Proof",
                    include_str!("../fixtures/profile_v2_symbolic_calls/Proof.lean"),
                )],
            },
            json!({"kind": "crate"}),
            mutation,
        );
    }
}

/// Verifies Profile v2 `TerminatorKind.sysrootCall` for
/// `wrapping_{add,sub,mul}` and `unchecked_add` over borrowed `&u64`
/// arguments under `CrateTheoremV2` (`["propext"]`, zero taint), and confirms
/// that weakening `ref_unchecked_add`'s no-overflow precondition fails closed.
pub(crate) fn verifies_profile_v2_sysroot_arith() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), SYSROOT_ARITH_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), SYSROOT_ARITH_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), SYSROOT_ARITH_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "sysroot_arith_demo",
            "panic": "abort",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let ok = run_request(dir.path(), "sysroot-arith-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-sysroot-arith-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-sysroot-arith-ok/capture/Captured.lean"))
            .unwrap();
    for needle in [
        "Trusted.MirAst.TerminatorKind.sysrootCall",
        "Trusted.MirAst.SysrootNumKind.wrappingAdd",
        "Trusted.MirAst.SysrootNumKind.wrappingSub",
        "Trusted.MirAst.SysrootNumKind.wrappingMul",
        "Trusted.MirAst.SysrootNumKind.uncheckedAdd",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: weaken `uncheckedAddSafety` to omit `< 2 ^ 64` and confirm
    // fail-closed proof rejection.
    let bad_spec = SYSROOT_ARITH_SPEC.replace("sv1.bits.toNat + sv2.bits.toNat < 2 ^ 64", "True");
    assert_ne!(bad_spec, SYSROOT_ARITH_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "sysroot-arith-missing-bound", &request).expect_proof_failed();
}
