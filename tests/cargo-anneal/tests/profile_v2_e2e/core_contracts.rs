// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core` library contracts and sysroot arithmetic Profile v2 regressions.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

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

pub(crate) use layout_modules;

// The combined theorem reuses the same reader and writer proofs as
// the individual contracts. Keep each shared module in just one list.
type LayoutFile = (&'static str, &'static str);
const PAGE_PROOFS: &[LayoutFile] = layout_modules!(
    PageInputProofs,
    Tree,
    Decode,
    FieldBounds,
    SharedTypes,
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
    TbTrace,
    TbSteps,
    SharedArith,
    SharedOption,
    SharedUse,
    SharedFrame,
    SharedCall,
    SharedReturn,
    SharedMethod,
    SharedFinish,
    SharedSeed,
    SharedSubslice,
    SharedArray
);

const WRITE_PROOFS: &[LayoutFile] = layout_modules!(
    WriterFields,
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
    WriterSteps,
    WriterReference,
    WriterBytes,
    WriterIndex,
    WriterCopy,
    WriterSlice,
    WriterRetire,
    WriterSpill,
    WriterSpillValues,
    WriterLive,
    WriterArray
);

const LEAF_READ_PROOFS: &[LayoutFile] = layout_modules!(
    HeaderSlice,
    HeaderRun,
    ReadTypes,
    CountLoad,
    CountSteps,
    CountRun,
    CountReceiver,
    WidthRead,
    ReadRecord,
    SharedEntry,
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
    HeaderLaws
);

const UPDATE_PROOFS: &[LayoutFile] = layout_modules!(
    EditShape,
    EditContext,
    EditState,
    EditWrite,
    EditTemp,
    EditSlice,
    EditSigned,
    EditCell,
    EditLoad,
    EditReturn,
    EditWidth,
    EditFlow,
    EditModify,
    EditRecord,
    EditTypes,
    EditStart,
    EditInvoke,
    EditHold,
    EditCount,
    EditUpdate,
    WriterWithin,
    EditBlit,
    GuardConvert,
    WriterSlots,
    WriterSwitch,
    GuardSigned
);

const BRANCH_READ_PROOFS: &[LayoutFile] = layout_modules!(
    BranchRecord,
    BranchContext,
    BranchCall,
    BranchReceiver,
    BranchStart,
    BranchBorrow,
    BranchMemory,
    BranchConstruct,
    BranchCount,
    BranchOffset,
    BranchKey,
    BranchPlain,
    BranchWidth,
    BranchEnd,
    BranchNumber,
    BranchChild,
    BranchChecksum,
    BranchReadProofs
);

const CONSTRUCTOR_PROOFS: &[LayoutFile] =
    layout_modules!(WriteMemory, WriteCount, WriteTag, WriteCopy, WriteRun, WriteInput);

const BRANCH_BUILD_PROOFS: &[LayoutFile] = layout_modules!(
    RawShape,
    RawContext,
    RawState,
    RawLoan,
    RawWrite,
    RawDispose,
    RawTemp,
    RawPlace,
    RawSlice,
    RawPure,
    RawCast,
    RawEncode,
    RawMaterial,
    RawTypesEntry,
    RawStart,
    RawReturn,
    RawScalar,
    RawRecord,
    BranchBuildProofs,
    RawBegin,
    RawIndex,
    RawCall,
    RawWidth,
    RawSection,
    RawPayloadKey,
    RawPayload,
    RawOffset,
    RawKeyEnd,
    RawPrior,
    RawIncrement,
    RawAssert,
    RawAddress,
    RawStep,
    RawChildProofs
);

const PLANNING_PROOFS: &[LayoutFile] =
    layout_modules!(BuilderLimit, NarrowLimits, SpliceLeaves, SpliceBranches, PageBase);

struct LayoutCapture<'a> {
    // By default capture the main program, including any test mutation.
    source: Option<&'a str>,
    module: &'a str,
    roots: &'a [&'a str],
    type_arguments: &'a [&'a str],
}

const BRANCH_READERS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "BranchMir",
    type_arguments: &["BorrowedPage"],
    roots: &[
        "tree_store::btree_base::BranchAccessor::<'b, T>::new",
        "tree_store::btree_base::BranchAccessor::<'b, T>::count_children",
        "tree_store::btree_base::BranchAccessor::<'b, T>::key",
        "tree_store::btree_base::BranchAccessor::<'b, T>::child_page",
        "tree_store::btree_base::BranchAccessor::<'b, T>::child_checksum",
        "tree_store::btree_base::BranchAccessor::<'b, T>::num_keys",
    ],
};

const LEAF_EDITS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "EditMir",
    type_arguments: &[],
    roots: &[
        "tree_store::btree_base::LeafMutator::<'b>::insert",
        "tree_store::btree_base::LeafMutator::<'b>::replace",
    ],
};

const LEAF_PATCH: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "PatchMir",
    type_arguments: &[],
    roots: &["tree_store::btree_base::LeafPageMut::<'a>::replace_value"],
};

const LEAF_SPACE: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "SpaceMir",
    type_arguments: &["SpacePage"],
    roots: &[
        "tree_store::btree_base::LeafMutator::<'b>::sufficient_insert_inplace_space",
        "tree_store::btree_base::LeafMutator::<'b>::sufficient_replace_inplace_space",
    ],
};

const LEAF_REMOVALS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "EraseMir",
    type_arguments: &[],
    roots: &[
        "tree_store::btree_base::LeafMutator::<'b>::remove",
        "tree_store::btree_base::LeafMutator::<'b>::remove_indices",
    ],
};

const LEAF_BUILDER: &str = include_str!("../fixtures/profile_v2_branch_layout/leaf_builder.rs");
const BRANCH_BUILDER: &str = include_str!("../fixtures/profile_v2_branch_layout/branch_builder.rs");
const LEAF_WRITERS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "LeafMir",
    type_arguments: &[],
    roots: &[
        "tree_store::btree_base::RawLeafBuilder::<'a>::new",
        "tree_store::btree_base::RawLeafBuilder::<'a>::append",
        "<tree_store::btree_base::RawLeafBuilder<'_> as core::ops::drop::Drop>::drop",
    ],
};

const BRANCH_WRITERS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "RawMir",
    type_arguments: &[],
    roots: &[
        "tree_store::btree_base::RawBranchBuilder::<'b>::new",
        "tree_store::btree_base::RawBranchBuilder::<'b>::write_first_page",
        "tree_store::btree_base::RawBranchBuilder::<'b>::write_nth_key",
        "tree_store::btree_base::BranchMutator::<'b>::write_child_page",
        "<tree_store::btree_base::RawBranchBuilder<'_> as core::ops::drop::Drop>::drop",
    ],
};

const LEAF_READERS: LayoutCapture<'static> = LayoutCapture {
    source: None,
    module: "ReadMir",
    type_arguments: &[],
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

// A receipt covers a primary selection and separately captured auxiliary
// programs. The fixed clauses describe their interpretation. Enumerate
// all external operations from those same captures in the staged input.
fn disclosed_spec(
    source: &str,
    external: &BTreeSet<String>,
    expected: &mut BTreeSet<String>,
) -> String {
    let (head, rest) = source.split_once("\nprelude\n").unwrap();
    for line in head.lines().filter_map(|x| x.strip_prefix("-- anneal-assumes ")) {
        assert!(expected.insert(line.to_owned()));
    }
    assert_eq!(expected.len(), 64);
    for required in [
        "a successful, isolated, 64-bit mutator value projection.",
        "guard release publishes the one delayed erase when due.",
        "the returned insert guard is released without mutation.",
        "leaf and branch copies get the exact original extent.",
        "tree height below 2^64 on a successful deletion hit.",
        "a flush saves the original path, leaf and retained rows.",
        "the gap uses the earlier leaf at a leaf boundary.",
        "a nonempty run ordered with its neighbors across leaves.",
        "flushes test whether the new bound is at most the old one.",
        "a flush supplies the exact run length and legal entry sizes.",
        "cache writes and retirements follow Flush on release.",
        "recursive MIR returns and edits refine Pushed and Pulled.",
        "exclusive drop at the original, unobserved address.",
        "no aliases to the dropped value survive.",
        "publication changes only the target's bytes and liveness.",
        "clones and to_arc retain one owner of the original image.",
        "each drop releases one owner with valid counts and no panic.",
    ] {
        assert!(expected.contains(required), "{required}");
    }
    let mut text = head.to_owned();
    for note in external {
        assert!(note.bytes().all(|c| c.is_ascii_graphic() || c == b' '));
        assert!(expected.insert(note.clone()));
        text.push_str("-- anneal-assumes ");
        text.push_str(note);
        text.push('\n');
    }
    format!("{text}\nprelude\n{rest}")
}

/// Additional Tree Borrows programs are inputs to conditional execution
/// theorems in the specification. Give each a distinct namespace and
/// use the spelling of the identity string constructors that the
/// specification parser admits. The reproduction checks equality with
/// the original capture in Lean.
fn tree_borrows_input(
    rust: &Path,
    name: &str,
    capture: &LayoutCapture<'_>,
    inventory: Option<(&mut crate::redb::ordered::Inventory, &mut BTreeSet<String>)>,
) -> String {
    let module = capture.module;
    let tools = tools();
    let target = "x86_64-unknown-linux-gnu";
    let sysroot = no_std_sysroot(&tools.sysroot, target);
    let dir = TempDir::new().unwrap();
    let mut cmd = Command::new(tools.capture.as_ref().expect("resolve anneal-rustc-capture"));
    let input = if let Some(source) = capture.source {
        fs::write(dir.path().join("lib.rs"), source).unwrap();
        dir.path()
    } else {
        rust
    };
    cmd.current_dir(input)
        .args(["capture", "--sysroot"])
        .arg(sysroot)
        .args(["--crate-root", "lib.rs", "--source-file", "lib.rs"])
        .args(["--crate-name", name, "--edition", "2024", "--panic", "abort"])
        .args(["--overflow-checks", "--target", target, "--experimental-tree-borrows"])
        .args(["--shard-min-bodies", "240"])
        .arg("--out-dir")
        .arg(dir.path().join("artifacts"));
    if matches!(module, "FlowMir" | "FillMir") {
        // The controller declares its page-store and builder interfaces
        // with explicit assume_stub attributes.
        cmd.arg("--allow-unstable-feature=register_tool");
    }
    for root in capture.roots {
        if capture.type_arguments.is_empty() {
            cmd.args(["--select", root]);
        } else {
            let instance = json!({"path": root, "args": capture.type_arguments});
            cmd.arg("--instantiate").arg(instance.to_string());
        }
    }
    let output = cmd.output().expect("capture Tree Borrows input");
    assert!(output.status.success(), "{output:?}");
    if let Some((inventory, notes)) = inventory {
        inventory.capture(module, &dir.path().join("artifacts"));
        let manifest: Value =
            serde_json::from_slice(&fs::read(dir.path().join("artifacts/capture.json")).unwrap())
                .unwrap();
        for body in manifest["program"]["bodies"].as_array().unwrap() {
            if crate::redb::external_flag(body).expect("capture body with Boolean external flag") {
                let path =
                    body["identity"].as_str().unwrap().strip_prefix("rust-path-v1::").unwrap();
                notes.insert(format!("the {module} adapter contract for {path}"));
            }
        }
    }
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
    specs: &'a [LayoutFile],
    proofs: &'a [LayoutFile],
    extra: &'a [LayoutCapture<'a>],
}

// The fixture has a flat module namespace and one import per line after
// prelude. Stop at the end of the header so example imports in the
// reproduction instructions cannot supply coverage. Lean checks the
// imports, including generated captures and libraries, in each request.
fn layout_closure<'a>(
    roots: &[&'a str],
    source: impl Fn(&str) -> Option<&'a str>,
) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut pending = roots.to_vec();
    while let Some(name) = pending.pop() {
        let Some(text) = source(name) else { continue };
        if seen.insert(name) {
            let mut header = text.lines().filter_map(|line| {
                let line = line.split("--").next().unwrap().trim();
                (!line.is_empty()).then_some(line)
            });
            assert_eq!(header.next(), Some("prelude"), "unexpected header in {name}");
            pending.extend(header.map_while(|line| line.strip_prefix("import ").map(str::trim)));
        }
    }
    seen
}

#[test]
fn every_branch_layout_module_is_compiled() {
    // The eight layout tests, the pinned packing and mutator requests,
    // and the native inputs shared by the range and relocation proofs.
    let roots = [
        "Proof",
        "HeaderVerify",
        "LeafNewVerify",
        "BranchNewVerify",
        "EditsVerify",
        "RemovalsVerify",
        "AssemblyVerify",
        "RouteVerify",
        "PackingCheckVerify",
        "EntryCheckVerify",
        "NativeBlockSpec",
    ];
    let mut files = BTreeMap::new();
    for file in fs::read_dir("tests/fixtures/profile_v2_branch_layout").unwrap() {
        let file = file.unwrap();
        let path = file.path();
        assert!(file.file_type().unwrap().is_file(), "unexpected {path:?}");
        if path.extension().is_some_and(|ext| ext == "lean") {
            let module = path.file_stem().unwrap().to_str().unwrap().to_owned();
            files.insert(module, fs::read_to_string(path).unwrap());
        }
    }
    let source = |name: &str| files.get(name).map(String::as_str);
    let mut seen = layout_closure(&roots, source);
    for root in roots {
        assert!(seen.contains(root), "missing layout test root {root}");
    }
    // The second packing root has no Expected.claim. Check its staged
    // inputs against the import graph on disk, including the root itself.
    let links = layout_closure(&["MutationLinks"], source);
    assert!(links.contains("MutationLinks"), "missing MutationLinks");
    let staged = mutation_link_inputs();
    for module in &links {
        assert!(staged.contains_key(module), "missing MutationLinks input {module}");
    }
    seen.extend(links);

    let mut missing: BTreeSet<_> =
        files.keys().map(String::as_str).filter(|name| !seen.contains(name)).collect();
    const EXCEPTIONS: &[(&str, &str)] = &[];
    for &(module, reason) in EXCEPTIONS {
        assert!(!reason.trim().is_empty() && missing.remove(module), "invalid exception: {module}");
    }
    assert!(missing.is_empty(), "uncompiled branch layout modules: {missing:?}");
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
    // Test either the primary source or a distinct supplementary source.
    // Apply the change to every capture of the affected source.
    let mut changed = false;
    let mut edit = |text: &str| {
        if let Some((from, to)) = mutation.filter(|&(from, _)| text.contains(from)) {
            assert_eq!(text.matches(from).count(), 1);
            changed = true;
            text.replace(from, to)
        } else {
            text.to_owned()
        }
    };
    fs::write(rust.join("lib.rs"), edit(source)).unwrap();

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
        let source = capture.source.map(&mut edit);
        let capture = LayoutCapture { source: source.as_deref(), ..*capture };
        let text = tree_borrows_input(&rust, name, &capture, None);
        let path = format!("{module}.lean");
        fs::write(lean.join(&path), text).unwrap();
        modules.push(json!({"module": module, "path": path, "role": "specification"}));
    }
    assert_eq!(changed, mutation.is_some(), "missing mutation site");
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
            extra: &[LEAF_READERS, BRANCH_READERS],
            specs: layout_modules!(
                Spec,
                FieldsSpec,
                PageInputSpec,
                CountSpec,
                ReaderSpec,
                LeafHeaderSpec,
                BranchInputSpec,
                BranchReaderSpec,
                HeaderSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                LEAF_READ_PROOFS,
                BRANCH_READ_PROOFS,
                layout_modules!(HeaderVerify),
            ]
            .concat(),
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

pub(crate) fn check_leaf_edits(mutation: Option<(&str, &str)>) {
    with_leaf_edits(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_leaf_edits(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    let source = leaf_source(include_str!("../fixtures/profile_v2_branch_layout/edits.rs"));
    check(
        "leaf_edits",
        &source,
        LayoutProof {
            namespace: Some("Edits"),
            extra: &[LEAF_READERS, LEAF_EDITS, LEAF_PATCH, LEAF_SPACE],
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
                DispatchDataSpec,
                DispatchBlockSpec,
                DispatchSpec,
                EditRouteSpec,
                SpaceSpec,
                SpaceRouteSpec,
                InsertRouteSpec,
                EditViewsSpec,
                EditsSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                WRITE_PROOFS,
                LEAF_READ_PROOFS,
                UPDATE_PROOFS,
                layout_modules!(
                    LeafEditProofs,
                    WriterSource,
                    TailBorrow,
                    TailProofs,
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
                    GuardWide,
                    SpaceReplace,
                    SpaceProofs,
                    SpaceRouteInsert,
                    EditReplace,
                    EditPatch,
                    InsertRouteProofs,
                    EditViewsProofs,
                    EditsVerify
                ),
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
    );
}

fn removal_source() -> String {
    leaf_source(concat!(
        include_str!("../fixtures/profile_v2_branch_layout/edits.rs"),
        "\n",
        include_str!("../fixtures/profile_v2_branch_layout/removals.rs")
    ))
}

pub(crate) fn check_leaf_removals(mutation: Option<(&str, &str)>) {
    with_leaf_removals(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_leaf_removals(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    let source = removal_source();
    check(
        "leaf_removals",
        &source,
        LayoutProof {
            namespace: Some("Removals"),
            extra: &[LEAF_READERS, LEAF_EDITS, LEAF_REMOVALS],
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
                BulkScanSpec,
                BulkMovesSpec,
                RemovalsSpec,
                InsertTailSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                WRITE_PROOFS,
                LEAF_READ_PROOFS,
                UPDATE_PROOFS,
                layout_modules!(
                    WriterSource,
                    RemoveFrame,
                    WriterOverflow,
                    RemoveEncode,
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
                    CompactState,
                    CompactStart,
                    RemoveEntry,
                    LeafEraseProofs,
                    RemoveProofs,
                    BulkHold,
                    CursorCheck,
                    BulkProofs,
                    EraseCalcStep,
                    EraseBudget,
                    BulkArgs,
                    LeafEditProofs,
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
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
    );
}

pub(crate) fn check_raw_leaf_builder(mutation: Option<(&str, &str)>) {
    with_raw_leaf_builder(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_raw_leaf_builder(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    check(
        "raw_leaf_builder",
        LEAF_BUILDER,
        LayoutProof {
            namespace: Some("LeafNew"),
            extra: &[LEAF_WRITERS],
            specs: layout_modules!(
                Spec,
                PageInputSpec,
                WriteSpec,
                LeafBuildSpec,
                FieldsSpec,
                LeafInputSpec,
                LeafExecSpec,
                LeafNewSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                WRITE_PROOFS,
                CONSTRUCTOR_PROOFS,
                layout_modules!(
                    LeafNewRun,
                    LeafRecord,
                    LeafTypes,
                    LeafTypesEntry,
                    LeafContext,
                    LeafCall,
                    LeafState,
                    LeafEnds,
                    LeafStart,
                    LeafSlots,
                    LeafSlice,
                    LeafLoan,
                    LeafWrite,
                    WriterSource,
                    LeafWidth,
                    LeafArgument,
                    LeafBuildProofs,
                    LeafPlan,
                    LeafLocals,
                    WriterSliceOffset,
                    WriterSpillLeaf,
                    LeafTemp,
                    LeafOffset,
                    LeafReturn,
                    LeafScalar,
                    WriterOverflow,
                    LeafIncrement,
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
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::RawLeafBuilder::<'a>::new"],
        }),
    );
}

pub(crate) fn check_raw_branch_builder(mutation: Option<(&str, &str)>) {
    with_raw_branch_builder(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_raw_branch_builder(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    check(
        "raw_branch_builder",
        BRANCH_BUILDER,
        LayoutProof {
            namespace: Some("BranchNew"),
            extra: &[BRANCH_WRITERS],
            specs: layout_modules!(
                Spec,
                PageInputSpec,
                WriteSpec,
                FieldsSpec,
                LeafBuildSpec,
                LeafInputSpec,
                RawInputSpec,
                BranchBuildSpec,
                RawExecSpec,
                BranchNewSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                WRITE_PROOFS,
                CONSTRUCTOR_PROOFS,
                BRANCH_BUILD_PROOFS,
                layout_modules!(BranchNewRun, WriterCompare, BranchNewVerify),
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::RawBranchBuilder::<'b>::new"],
        }),
    );
}

// Use the same raw writer sources in the caller and callee captures.
// Keep the separate reader and mutation fixtures free of builder state.
fn builder_source() -> String {
    let leaf = LEAF_BUILDER
        .split_once("    pub mod btree_base {\n")
        .unwrap()
        .1
        .rsplit_once("    }\n}")
        .unwrap()
        .0;
    let branch = BRANCH_BUILDER
        .split_once("    pub mod btree_base {\n")
        .unwrap()
        .1
        .split_once("        pub struct BranchMutator")
        .unwrap()
        .0;
    let page = BRANCH_BUILDER
        .split_once("        pub mod base {\n")
        .unwrap()
        .1
        .rsplit_once("        }\n    }\n}")
        .unwrap()
        .0;
    include_str!("../fixtures/profile_v2_branch_layout/builders.rs")
        .replace("// RawLeaf\n", leaf)
        .replace("// RawBranch\n", branch)
        .replace("// PageNumber\n", page)
}

pub(crate) fn check_page_sequence(mutation: Option<(&str, &str)>) {
    with_page_sequence(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_page_sequence(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    let builders = builder_source();
    check(
        "page_sequence",
        &removal_source(),
        LayoutProof {
            namespace: Some("Assembly"),
            extra: &[
                LEAF_READERS,
                LEAF_EDITS,
                LEAF_REMOVALS,
                LayoutCapture { source: Some(LEAF_BUILDER), ..LEAF_WRITERS },
                LayoutCapture { source: Some(BRANCH_BUILDER), ..BRANCH_WRITERS },
                BRANCH_READERS,
                LayoutCapture {
                    source: Some(&builders),
                    module: "BuildMir",
                    type_arguments: &[],
                    roots: &[
                        "tree_store::btree_base::LeafBuilder::<'a, 'b>::build",
                        "tree_store::btree_base::BranchBuilder::<'a, 'b>::build",
                        "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split",
                    ],
                },
                LayoutCapture {
                    source: Some(&builders),
                    module: "GateMir",
                    type_arguments: &[],
                    roots: &[
                        "tree_store::btree_base::LeafBuilder::<'a, 'b>::should_split",
                        "tree_store::btree_base::BranchBuilder::<'a, 'b>::should_split",
                        "tree_store::btree_base::BranchBuilder::<'a, 'b>::to_single_child",
                        "tree_store::btree_base::BranchBuilder::<'a, 'b>::required_bytes",
                    ],
                },
                LayoutCapture {
                    source: Some(&builders),
                    module: "SplitMir",
                    type_arguments: &["u64"],
                    roots: &["tree_store::btree_base::LeafBuilder::<'a, 'b>::build_split"],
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
                BranchBuildSpec,
                BuilderBudgetSpec,
                BuilderLimitSpec,
                LeafInputSpec,
                EditInputSpec,
                LeafEditSpec,
                EditExecSpec,
                EditTailSpec,
                InsertTailSpec,
                EditTraceSpec,
                LeafEraseSpec,
                RemoveTailSpec,
                BulkTailSpec,
                EraseCalcSpec,
                BulkInputSpec,
                CompactSpec,
                EraseTraceSpec,
                LeafExecSpec,
                RawInputSpec,
                RawExecSpec,
                BranchInputSpec,
                BranchReaderSpec,
                JournalSpec,
                NarrowPlanSpec,
                SpliceSpec,
                BuilderPlanSpec,
                PageCallsSpec,
                DispositionSpec,
                RootPlanSpec,
                DispatchCodeSpec,
                DispatchDataSpec,
                DispatchBlockSpec,
                DispatchSpec,
                DispatchLeafSpec,
                DispatchBranchSpec,
                DispatchPortSpec,
                CallerSpec,
                LeafDivisionSpec,
                BuilderGateSpec,
                AssemblySpec
            ),
            proofs: &[
                PAGE_PROOFS,
                WRITE_PROOFS,
                LEAF_READ_PROOFS,
                BRANCH_READ_PROOFS,
                BRANCH_BUILD_PROOFS,
                PLANNING_PROOFS,
                layout_modules!(
                    BuilderSplit,
                    BuilderPlanProofs,
                    LeafEditProofs,
                    LeafBuildProofs,
                    WriterCompare,
                    LeafEraseProofs,
                    PageMutate,
                    PageSequence,
                    DispositionProofs,
                    RootPlanProofs,
                    DispatchLeaf,
                    DispatchChildren,
                    DispatchBranch,
                    DispatchRight,
                    DispatchSplit,
                    DispatchRequest,
                    DispatchCode,
                    CallerProofs,
                    LeafDivisionRedo,
                    LeafDivisionProofs,
                    BuilderGateBranch,
                    AssemblyVerify
                ),
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
    );
}

// Reuse the accessor and byte budget definitions. The planner needs
// no cache, branch state or write access to the input slices.
fn plan_source() -> String {
    const ACCESSOR: &str = "        pub struct LeafAccessor";
    const BUDGET: &str = "        impl<'a> RawLeafBuilder<'a> {";
    let source = include_str!("../fixtures/profile_v2_branch_layout/pages.rs");
    let start = source.find(ACCESSOR).unwrap();
    let end = source.find("            pub fn value_range(").unwrap();
    let access = &source[start..end];
    let builders = include_str!("../fixtures/profile_v2_branch_layout/builders.rs");
    let budget = &builders[builders.find(BUDGET).unwrap()
        ..builders.find("        impl<'b> RawBranchBuilder<'b> {").unwrap()];
    include_str!("../fixtures/profile_v2_branch_layout/plans.rs")
        .replace("        // LeafAccessor\n", &format!("{access}        }}\n"))
        .replace("        // LeafBudget\n", budget)
}

pub(crate) fn check_mutation_routes(mutation: Option<(&str, &str)>) {
    with_mutation_routes(|name, source, proof, scope| {
        check_layout(name, source, proof, scope, mutation);
    });
}

fn with_mutation_routes(check: impl FnOnce(&str, &str, LayoutProof<'_>, Value)) {
    let routes = include_str!("../fixtures/profile_v2_branch_layout/routes.rs");
    let plans = plan_source();
    check(
        "mutation_routes",
        &removal_source(),
        LayoutProof {
            namespace: Some("Route"),
            extra: &[
                LEAF_READERS,
                LEAF_EDITS,
                LEAF_REMOVALS,
                LayoutCapture { source: Some(LEAF_BUILDER), ..LEAF_WRITERS },
                LayoutCapture { source: Some(BRANCH_BUILDER), ..BRANCH_WRITERS },
                BRANCH_READERS,
                LayoutCapture {
                    source: Some(&plans),
                    module: "PlanMir",
                    type_arguments: &["u64", "u32"],
                    roots: &[
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::plan_leaf_delete",
                    ],
                },
                LayoutCapture {
                    source: Some(routes),
                    module: "FillMir",
                    type_arguments: &[],
                    roots: &[
                        "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::new",
                        "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push",
                        "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push_all_except",
                        "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push_all_except_indexes",
                        "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::new",
                        "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::replace_child",
                        "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::push_child",
                        "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::push_all",
                    ],
                },
                LayoutCapture {
                    source: Some(routes),
                    module: "FlowMir",
                    type_arguments: &["u64", "u32"],
                    roots: &[
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_leaf_indexes",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_leaf_helper",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::apply_child_deletion_result",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::finish_deletion",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert_inplace_helper",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert_bytes",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::pop_leaf_entry",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_leaf_entries",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_key",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert_inplace",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::replace_leaf_children",
                        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::splice_insert_run",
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
                FlowSitesSpec,
                RouteCodeSpec,
                DispatchDataSpec,
                DispatchBlockSpec,
                DispatchSpec,
                LeafBuildSpec,
                BranchBuildSpec,
                BuilderBudgetSpec,
                LeafInputSpec,
                EditInputSpec,
                LeafEditSpec,
                EditExecSpec,
                EditTailSpec,
                InsertTailSpec,
                EditTraceSpec,
                LeafEraseSpec,
                RemoveTailSpec,
                BulkTailSpec,
                EraseCalcSpec,
                BulkInputSpec,
                CompactSpec,
                EraseTraceSpec,
                LeafExecSpec,
                RawInputSpec,
                RawExecSpec,
                BranchInputSpec,
                BranchReaderSpec,
                JournalSpec,
                PageCallsSpec,
                DispositionSpec,
                PlanQuerySpec,
                TreeFlowSpec,
                TreeEffectSpec,
                FlowBranchSpec,
                RedirectSpec,
                BuilderLimitSpec,
                FlowVectorSpec,
                CutFlowSpec,
                SingleFlowSpec,
                NarrowPlanSpec,
                CutEffectSpec,
                RootWriteSpec,
                InPlaceSpec,
                GrowSpec,
                LeafActionSpec,
                BatchSpec,
                SpliceSpec,
                BuilderPlanSpec,
                BatchWriteSpec,
                BatchInsertSpec,
                LiftBuildSpec,
                RepairSpec,
                NeighborSpec,
                JoinedSpec,
                RepairDropSpec,
                InnerSpec,
                NearLawSpec,
                SearchPathSpec,
                CursorSpec,
                GreedySpec,
                TailSpec,
                LeafOutputSpec,
                LevelSpec,
                LevelBuildSpec,
                LevelLiveSpec,
                RepackSpec,
                SpliceRiseSpec,
                SpliceRunSpec,
                WindowBuildSpec,
                WindowRangeSpec,
                WindowContractSpec,
                CascadeStepSpec,
                CascadeSpec,
                RemovePathParentSpec,
                RemovePathPlanSpec,
                RemovePathRootSpec,
                RemovePathSpec,
                PruneStartSpec,
                PruneSpec,
                FillInputSpec,
                ProposalSpec,
                RouteSpec
            ),
            proofs: &[
                PAGE_PROOFS,
                LEAF_READ_PROOFS,
                PLANNING_PROOFS,
                layout_modules!(
                    RouteCodeProofs,
                    LeafEraseProofs,
                    LeafEditProofs,
                    FillInput,
                    TreeEffect,
                    ProposalProofs,
                    PlanDecide,
                    CutBulk,
                    SingleLookup,
                    CutEffect,
                    FlowFields,
                    FlowSequence,
                    RedirectEqual,
                    RedirectEffect,
                    InPlacePath,
                    FlowIndex,
                    RootWrites,
                    GrowWrite,
                    LeafSafety,
                    LeafMiss,
                    BatchFit,
                    BatchDouble,
                    BatchSingle,
                    BatchInsert,
                    LiftFinish,
                    LiftFit,
                    Neighbors,
                    JoinedFit,
                    NeighborWalk,
                    InnerMerge,
                    NearMerge,
                    SearchCall,
                    SearchDriver,
                    CursorLoop,
                    CursorDriver,
                    GreedyFill,
                    GreedyPlan,
                    TailSum,
                    LeafMore,
                    TailLayout,
                    LeafReplacement,
                    LevelChoose,
                    LevelFeed,
                    LevelLive,
                    SpliceLog,
                    SpliceCommit,
                    RepackOld,
                    RepackAdjust,
                    RepackLaw,
                    SpliceWalk,
                    SpliceUp,
                    SplicePacked,
                    SpliceAlive,
                    SpliceProofs,
                    WindowRebuild,
                    WindowRange,
                    WindowProofs,
                    CascadeHeld,
                    CascadeEdit,
                    CascadeProofs,
                    RemovePathJoin,
                    RemovePathAction,
                    RemovePathRoot,
                    RemovePathProofs,
                    PruneAvoid,
                    PruneProofs,
                    RoutePaths,
                    RouteVerify
                ),
            ]
            .concat(),
        },
        json!({
            "kind": "selected_unit",
            "roots": ["tree_store::btree_base::LeafAccessor::<'a>::new"],
        }),
    );
}

// The branch adapter rebuilds the last two ranges by value. Exercise
// both versions at the u16 key limit and check the tested statements
// against each source, including the different singleton repairs.
fn check_branch_repair(source: &str, adapter: &str) {
    use std::ops::Range;

    // The contract of the adapter's earlier service.
    fn earlier(mut plan: Vec<Range<usize>>) -> Vec<Range<usize>> {
        plan.truncate(plan.len() - 2);
        plan
    }
    fn statements(text: &str) -> String {
        text.lines()
            .filter(|line| !line.trim_start().starts_with("//"))
            .flat_map(str::split_whitespace)
            .collect()
    }
    macro_rules! repair {
        ($text:expr, $plan:ident, $($code:tt)*) => {{
            let method = $text.split_once("fn build_branch_nodes(").unwrap().1;
            let tail = method.split_once("plan.push(start..children.len());").unwrap().1;
            let body = tail.split_once("let mut nodes = Vec::with_capacity(plan.len());").unwrap().0;
            assert_eq!(statements(body), statements(stringify!($($code)*)));
            |mut $plan: Vec<Range<usize>>| {
                $($code)*
                $plan
            }
        }};
    }
    let pinned = repair!(
        source,
        plan,
        if plan.last().unwrap().len() == 1 && plan.len() >= 2 {
            let last = plan.pop().unwrap();
            let previous = plan.last_mut().unwrap();
            if previous.len() > usize::from(u16::MAX) {
                previous.end -= 1;
                let tail = previous.end..last.end;
                plan.push(tail);
            } else {
                previous.end = last.end;
            }
        }
    );
    let adapted = repair!(
        adapter,
        plan,
        if plan[plan.len() - 1].len() == 1 && plan.len() >= 2 {
            let last = plan[plan.len() - 1].clone();
            let previous = plan[plan.len() - 2].clone();
            plan = earlier(plan);
            if previous.len() > usize::from(u16::MAX) {
                let middle = previous.end - 1;
                plan.push(previous.start..middle);
                plan.push(middle..last.end);
            } else {
                plan.push(previous.start..last.end);
            }
        }
    );
    for (input, want) in [
        (vec![0..3, 3..5], vec![0..3, 3..5]),
        (vec![0..3, 3..65_538, 65_538..65_539], vec![0..3, 3..65_539]),
        (vec![0..3, 3..65_539, 65_539..65_540], vec![0..3, 3..65_538, 65_538..65_540]),
    ] {
        assert_eq!(pinned(input.clone()), want);
        assert_eq!(adapted(input), want);
    }
}

// Check shared split and merge decisions directly against the pinned
// sources. The surrounding code still needs the adapters described in
// AssemblySpec and RouteSpec. Ignore indentation and full-line comments.
fn check_packing_source(dir: &Path) {
    fn check(source: &str, adapter: &str, method: &str, first: &str, last: &str) {
        let block = |text: &str| {
            assert_eq!(text.matches(method).count(), 1, "{method}");
            let body = text.split_once(method).unwrap().1;
            let body = body
                .lines()
                .map(str::trim_start)
                .filter(|line| !line.starts_with("//"))
                .collect::<Vec<_>>()
                .join("\n");
            let rest = body.split_once(first).unwrap().1;
            rest.split_once(last).unwrap().0.to_owned()
        };
        assert_eq!(block(source), block(adapter), "{method}");
    }
    let base = fs::read_to_string(dir.join("src/tree_store/btree_base.rs")).unwrap();
    let mutator = fs::read_to_string(dir.join("src/tree_store/btree_mutator.rs")).unwrap();
    let routes = include_str!("../fixtures/profile_v2_branch_layout/routes.rs");
    let builders = include_str!("../fixtures/profile_v2_branch_layout/builders.rs");
    check_branch_repair(&mutator, routes);
    check(
        &base,
        builders,
        "fn build_split<'txn, K: Key>",
        "first_split_key_bytes += key.len();",
        "break;",
    );
    check(
        &base,
        routes,
        "fn pack_leaf_ranges(",
        "if leaf_split_required(",
        "if start < end {\nplan.push(start..end);\n}\nplan",
    );
    check(
        &mutator,
        routes,
        "fn build_branch_nodes(",
        "let mut start = 0;",
        "plan.push(start..children.len());",
    );
    check(
        &mutator,
        routes,
        "fn finalize_branch_builder(",
        "let result = if let Some((only_child, checksum))",
        "Ok(result)",
    );
    check(
        &mutator,
        &plan_source(),
        "fn plan_leaf_delete(",
        "let disposition = if retained_pairs == 0",
        "LeafDeleteDisposition::Rebuild",
    );
}

// Share both M1 capture selections and all common inputs. Require
// byte-for-byte agreement on every module present in both units.
#[derive(Clone, Copy)]
pub(crate) enum PackingUnit<'a> {
    Packing,
    Mutator(&'a str),
    Update(&'a str),
}

// Each receipt gets its own top-level statement. The fast namespace
// test and the pinned request must omit the same superseded modules.
fn packing_inputs(files: &[LayoutFile]) -> impl Iterator<Item = LayoutFile> + '_ {
    files.iter().copied().filter(|(name, _)| {
        !matches!(
            *name,
            "AssemblyVerify"
                | "RouteVerify"
                | "AssemblySpec"
                | "CallerProofs"
                | "CallerSpec"
                | "RootPlanProofs"
                | "RootPlanSpec"
                | "ProposalProofs"
        )
    })
}

pub(crate) fn packing_input_specs() -> Vec<LayoutFile> {
    let mut specs = Vec::new();
    with_page_sequence(|_, _, assembly, _| specs.extend(packing_inputs(assembly.specs)));
    with_mutation_routes(|_, _, routes, _| specs.extend(packing_inputs(routes.specs)));
    specs
}

// MutationLinks joins the raw writers, edits and removals to the
// controllers. Reuse the source and role of each imported module. The
// individual verification roots depend on different Expected.claims
// and must stay in their own requests.
fn mutation_link_inputs() -> BTreeMap<&'static str, (&'static str, &'static str)> {
    let mut files = BTreeMap::new();
    let mut collect = |inputs: LayoutProof<'_>| {
        for (role, modules) in [("specification", inputs.specs), ("proof", inputs.proofs)] {
            for &(name, body) in modules {
                if let Some(old) = files.insert(name, (role, body)) {
                    assert_eq!(old, (role, body), "inconsistent {name}");
                }
            }
        }
    };
    with_raw_leaf_builder(|_, _, inputs, _| collect(inputs));
    with_raw_branch_builder(|_, _, inputs, _| collect(inputs));
    with_leaf_removals(|_, _, inputs, _| collect(inputs));
    with_page_sequence(|_, _, inputs, _| collect(inputs));
    with_mutation_routes(|_, _, inputs, _| collect(inputs));
    with_leaf_edits(|_, _, inputs, _| collect(inputs));
    for &(name, body) in layout_modules!(
        AssemblyLink,
        RouteLink,
        SplitCall,
        SplitTail,
        SplitPaths,
        CastStart,
        BranchCastAbort,
        BranchCastStep,
        BranchCastSeries,
        BranchCast,
        CastBranch,
        LeafCastPlan,
        LeafCastAbort,
        LeafCastStep,
        LeafCastSeries,
        CastLeaf,
        MutationLinks
    ) {
        assert!(files.insert(name, ("proof", body)).is_none());
    }
    let linked = layout_closure(&["MutationLinks"], |name| files.get(name).map(|&(_, text)| text));
    files.retain(|name, _| linked.contains(name));
    files
}

struct PackingRequest {
    request: Value,
    inventory: crate::redb::ordered::Inventory,
    common: BTreeSet<String>,
    expected: BTreeSet<String>,
}

// The examples and the receipt must stage exactly the same programs.
pub(crate) fn ordered_request(dir: &TempDir, request: Value, bytes: &str) -> Value {
    packing_request(dir, request, PackingUnit::Update(bytes)).request
}

fn packing_request(dir: &TempDir, mut request: Value, unit: PackingUnit<'_>) -> PackingRequest {
    let (spec, proof, namespace, bytes) = match unit {
        PackingUnit::Packing => ("PackingCheckSpec", "PackingCheckVerify", "PackingCheck", None),
        PackingUnit::Mutator(b) => ("EntrySuccessSpec", "EntryCheckVerify", "Direct", Some(b)),
        PackingUnit::Update(b) => ("OrderedSpec", "OrderedVerify", "Ordered", Some(b)),
    };
    let spec_name = format!("{namespace}.specs");
    let theorem = format!("{namespace}.verify");
    let mut inventory = crate::redb::ordered::Inventory::default();
    let mut common = std::collections::BTreeSet::new();
    let mut expected = BTreeSet::new();
    check_packing_source(dir.path());
    with_page_sequence(|_, pages, assembly, scope| {
        with_mutation_routes(|_, source, routes, other| {
            assert_eq!(pages, source);
            assert_eq!(scope, other);
            request["scope"] = scope;
            let input = TempDir::new().unwrap();
            fs::write(input.path().join("lib.rs"), source).unwrap();
            let mut files = BTreeMap::new();
            let mut insert = |module: &str, role: &str, text: String| {
                let prev = files.insert(module.to_owned(), (role.to_owned(), text));
                if let Some(old) = prev {
                    assert_eq!(old, files[module], "inconsistent {module}");
                }
            };
            // Both controller exports must describe the very same
            // program. Include shared proofs as well as specification
            // modules in their receipt comparison.
            let mut add = |module: &str, role: &str, text: String| {
                common.insert(module.to_owned());
                insert(module, role, text);
            };
            let mut external = BTreeSet::new();
            for unit in [assembly, routes] {
                for capture in unit.extra {
                    let text = tree_borrows_input(
                        input.path(),
                        "redb_packing",
                        capture,
                        bytes.map(|_| (&mut inventory, &mut external)),
                    );
                    add(capture.module, "specification", text);
                }
                for (role, modules) in [("specification", unit.specs), ("proof", unit.proofs)] {
                    for (name, body) in packing_inputs(modules) {
                        add(name, role, body.to_owned());
                    }
                }
            }
            for &(name, body) in
                layout_modules!(FillBoundsSpec, FillBuilderSpec, FillRepairSpec, PackingCheckSpec)
            {
                add(name, "specification", body.to_owned());
            }
            for &(name, body) in layout_modules!(
                Occupancy,
                CutBounds,
                GreedyBounds,
                LeafBounds,
                BranchBounds,
                FillLeaves,
                FillBranches,
                FillRepair,
                FillWindow,
                FillCases,
                PackingCheckVerify
            ) {
                add(name, "proof", body.to_owned());
            }
            if matches!(unit, PackingUnit::Packing) {
                // Both captures use the same combined source as EditMir.
                for capture in [LEAF_PATCH, LEAF_SPACE] {
                    let body = tree_borrows_input(input.path(), "redb_packing", &capture, None);
                    add(capture.module, "specification", body);
                }
                for (name, (role, body)) in mutation_link_inputs() {
                    add(name, role, body.to_owned());
                }
            }
            if let Some(bytes) = bytes {
                crate::redb::separator_inputs(bytes, |role, module, text| {
                    add(module, role, text.to_owned());
                });
                inventory.capture("ByteMir", &dir.path().join("capture"));
                crate::redb::entry_programs(&mut inventory, &mut add);
                for &(name, body) in layout_modules!(
                    TreeEditSpec,
                    InsertTreeSpec,
                    DeleteTreeSpec,
                    SpliceTreeSpec,
                    TreeCheckSpec,
                    EntryCodeSpec,
                    EntryNamesSpec,
                    EntryMir,
                    EntryStepSpec,
                    EntryTraceSpec,
                    EntryPathSpec,
                    EntryGateSpec,
                    EntryResumeSpec,
                    EntryPlanSpec,
                    EntryHitSpec,
                    EntryRootSpec,
                    EntryRepairSpec,
                    EntryPruneSpec,
                    EntrySweepSpec,
                    EntrySendSpec,
                    EntryInnerSpec,
                    EntryNearSpec,
                    EntryRiseSpec,
                    EntrySpliceSpec,
                    EntryAtSpec,
                    EntryFastSpec,
                    EntryCopySpec,
                    EntryEdgeSpec,
                    EntryFeedSpec,
                    EntryBatchSpec,
                    EntryWrittenSpec,
                    EntryAscendSpec,
                    EntryCheckSpec,
                    EntryResponseSpec,
                    EntryReadsSpec,
                    EntryCutsSpec,
                    EntryReleaseSpec,
                    EntryVisibilitySpec,
                    EntryPrimitiveSpec,
                    EntryPrimitiveBuildSpec,
                    EntryPrimitiveInsertSpec,
                    EntryPrimitiveRepairSpec,
                    EntryPrimitiveDeleteSpec,
                    EntryPrimitiveRunSpec,
                    EntryReplaySpec,
                    EntryDrivenSpec,
                    EntrySuccessSpec
                ) {
                    if name == "EntryMir" {
                        inventory.source(name, body);
                    }
                    if name == "EntrySuccessSpec" {
                        // Put the auxiliary service inventory under the same
                        // digest as the root specification. Keep it separate
                        // from stubs of the primary selected unit.
                        assert!(external.iter().any(|x| x.starts_with("the FlowMir adapter ")));
                        for path in crate::redb::MUTATOR_SERVICES {
                            assert!(external.insert(format!("the page-store contract for {path}")));
                        }
                        let source = disclosed_spec(body, &external, &mut expected);
                        add(name, "specification", source);
                    } else {
                        add(name, "specification", body.to_owned());
                    }
                }
                for &(name, body) in layout_modules!(
                    TreeImage,
                    TreeReach,
                    TreeUnique,
                    TreeCount,
                    TreeForest,
                    TreeBoundary,
                    TreeSplice,
                    TreeSlot,
                    TreeLeaves,
                    InsertLeaves,
                    InsertSlots,
                    InsertRejoin,
                    InsertPath,
                    InsertRoot,
                    DeleteResult,
                    DeleteSlot,
                    DeleteLocal,
                    TreeInterval,
                    DeleteNeighbor,
                    DeleteArrays,
                    DeleteJoin,
                    DeleteInner,
                    DeleteLeaves,
                    TreeDelay,
                    DeletePath,
                    DeleteRoot,
                    TreeExample,
                    TreeEdits,
                    TreeReplace,
                    TreeGuard,
                    SpliceForest,
                    SpliceWrites,
                    SpliceSpine,
                    SpliceGroups,
                    SpliceSaved,
                    SpliceArrays,
                    SpliceWindow,
                    SplicePartition,
                    SpliceAscend,
                    SpliceStored,
                    SpliceGrowth,
                    SpliceRaised,
                    SpliceSparse,
                    SpliceRedirect,
                    TreeCheckVerify,
                    EntryUnique,
                    EntryInsert,
                    EntryDelete,
                    EntryStore,
                    EntryPath,
                    EntryGate,
                    EntryPlan,
                    EntryGuards,
                    EntryHit,
                    EntryRoot,
                    EntryRootLoops,
                    EntryPublish,
                    EntryFinalize,
                    EntryRedirect,
                    EntryPrune,
                    EntrySweepStart,
                    EntrySweepCopy,
                    EntrySweepEnd,
                    EntrySweep,
                    EntrySend,
                    EntryOpen,
                    EntrySingle,
                    EntrySequence,
                    EntryGroup,
                    EntryNearStart,
                    EntryCombine,
                    EntrySpare,
                    EntryAscend,
                    EntryRise,
                    EntrySplice,
                    EntrySpliceEnd,
                    EntryAt,
                    EntryFast,
                    EntryCopy,
                    EntryEdge,
                    EntrySingleton,
                    EntryFeed,
                    EntryBatch,
                    EntryDispose,
                    EntryDual,
                    EntryEdits,
                    EntryWritten,
                    EntryCommit,
                    EntryInstances,
                    EntryRoundTrip,
                    EntryResponse,
                    EntryReads,
                    EntryCuts,
                    EntryRelease,
                    EntryVisibility,
                    EntryPrimitive,
                    EntryPrimitiveBuild,
                    EntryPrimitiveInsert,
                    EntryPrimitiveRepair,
                    EntryPrimitiveDelete,
                    EntryPrimitiveRun,
                    EntryObserved,
                    EntryReplay,
                    EntryReplayWrite,
                    EntryDriven,
                    EntrySuccess,
                    EntryCheckVerify
                ) {
                    add(name, "proof", body.to_owned());
                }
                if matches!(unit, PackingUnit::Update(_)) {
                    let mut extend = |name: &str, role: &str, body: String| {
                        let body = if name == spec {
                            crate::redb::ordered::disclose(name, &body, &mut expected)
                        } else {
                            body
                        };
                        insert(name, role, body);
                    };
                    crate::redb::ordered::update_inputs(dir, &mut inventory, &mut extend);
                }
            }
            if matches!(unit, PackingUnit::Update(_)) {
                let specs = files.values().filter_map(|(role, source)| {
                    (role == "specification").then_some(source.as_str())
                });
                crate::redb::ordered::check_update_names(specs);
            }
            let sources: Vec<_> = files
                .into_iter()
                .map(|(module, (role, body))| {
                    let path = format!("{module}.lean");
                    fs::write(dir.path().join(&path), body).unwrap();
                    json!({"module": module, "role": role, "path": path})
                })
                .collect();
            request["proof"] = json!({
                "source_root": ".",
                "specification_module": spec,
                "specification": spec_name,
                "theorem_module": proof,
                "theorem": theorem,
                "sources": sources,
            });
        });
    });
    PackingRequest { request, inventory, common, expected }
}

pub(crate) fn check_pinned_packing(dir: &TempDir, request: Value, unit: PackingUnit<'_>) {
    let PackingRequest { request, inventory, common, expected } =
        packing_request(dir, request, unit);
    let theorem = request["proof"]["theorem"].as_str().unwrap();
    let spec_name = request["proof"]["specification"].as_str().unwrap();
    // Ordered.verify includes the controller and every supplementary
    // operation. Its inspector needs more than 128 MiB. With the public
    // multimap laws, the audit can exceed 4800 MB and the checked export
    // exceeds 440 MiB. Reserve extra space only for this fixture.
    let ordered = matches!(unit, PackingUnit::Update(_));
    let memory = if ordered { "5400" } else { "4800" };
    let mut args =
        vec!["--child-timeout-secs", "3600", "--lean-memory-mb", memory, "--export-lean-lib"];
    if ordered {
        args.extend([
            "--max-inspector-output-bytes",
            "268435456",
            "--max-proof-export-bytes",
            "503316480",
        ]);
    }
    eprintln!(
        "Verifying {theorem} with {} modules",
        request["proof"]["sources"].as_array().unwrap().len()
    );
    let ok = run_request_with_args(dir.path(), "packing", &request, &args);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.MirSemantics.UnitTheoremV2");
    assert_eq!(receipt.audit["theorem"], theorem);
    assert_eq!(receipt.audit["specification"], spec_name);
    let root = "tree_store::btree_base::LeafAccessor::<'a>::new";
    crate::redb::checked_selection(dir, "packing", receipt, &[(root, root)]);
    let closure = receipt.audit["specificationClosure"].as_array().unwrap();
    if !matches!(unit, PackingUnit::Packing) {
        let notes: Vec<_> = receipt
            .assumptions
            .iter()
            .filter_map(|a| a.strip_prefix("Specification author assumes "))
            .collect();
        assert_eq!(notes.len(), expected.len());
        assert_eq!(
            notes.iter().copied().collect::<BTreeSet<_>>(),
            expected.iter().map(String::as_str).collect::<BTreeSet<_>>()
        );
        eprintln!("Mutator specification {}", receipt.specification_manifest_sha256);
        for note in notes {
            eprintln!("Specification author assumes {note}");
        }
    }
    for name in ["GateMir", "SplitMir", "BuildMir", "PlanMir", "FlowMir", "FillMir"] {
        assert!(closure.iter().any(|d| d["module"] == name), "missing {name}");
    }
    if matches!(unit, PackingUnit::Packing) {
        // Anneal compiles and audits every authored proof input, including
        // this second root alongside the unchanged packing claim.
        assert!(dir.path().join("artifacts-packing/lean-lib/MutationLinks.olean").is_file());
    }
    if matches!(unit, PackingUnit::Update(_)) {
        crate::redb::ordered::edits::check(dir.path(), &request);
    }
    if !matches!(unit, PackingUnit::Packing) {
        crate::redb::ordered::record(&ok, inventory, Some(&common));
    }
    if matches!(unit, PackingUnit::Update(_)) {
        crate::redb::ordered::inputs::export(dir.path(), &request, &receipt.audit);
    }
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
