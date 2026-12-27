// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reproduce the transaction proof on unmodified redb by Christopher Berner
//! and the redb contributors.
//! <https://github.com/cberner/redb/tree/9203dbccaaf0021baab2898820f32888c4120197>
//! Use Anneal's pinned Lean, nightly-2026-05-31 with rustc-dev and the
//! matching cargo-anneal and anneal-rustc-capture on PATH. From Anneal,
//! set REDB_ROOT to that checkout and run the following in Bash.
//! The crate is built for x86_64-unknown-linux-gnu, edition 2024,
//! with no Cargo features (no_std), panic=abort and overflow checks.
//!
//! ```text
//! set -eu
//! out=$(mktemp -d)
//! sysroot=$(rustc --print sysroot)
//! export LD_LIBRARY_PATH="$sysroot/lib:${LD_LIBRARY_PATH:-}"
//! export LIBRARY_PATH="$sysroot/lib:${LIBRARY_PATH:-}"
//! cargo --config ci/test-profile.toml run --locked --offline \
//!   -p anneal-rustc-capture-tests --example redb_transactions -- \
//!   "$REDB_ROOT" "$out/unit" "$sysroot"
//! ci/anneal-lean-run --memory-max-mb 7000 --timeout 5400 -- \
//!   cargo anneal verify \
//!   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//!   --lean "$(command -v lean)" --lean-memory-mb 5000 \
//!   --child-timeout-secs 1800 --request "$out/unit/request.json" \
//!   --artifacts "$out/art" --receipt-out "$out/receipt.json"
//! cargo anneal inspect "$out/receipt.json" --verify-artifacts "$out/art" \
//!   --require-exact-artifacts --allow-anneal-unstable=capture_alpha \
//!   --allow-anneal-unstable=mir_ast --allow-anneal-unstable=mir_semantics
//! ```
//!
//! Proof.verify proves Spec.specs for a selected unit of three transaction
//! ID operations. The receipt binds all the Lean inputs, including the
//! controller projections. Their correspondence to rustc requires rerunning
//! this generator at the pin. The generator is outside trusted capture and
//! neither extends native admission nor substitutes stubs for refused calls.
//!
//! Slots.lean executes a projection of native MIR for the header selectors.
//! Native capture refuses shared handles. Controller.lean follows the value
//! origins, branches, calls and drops of projected MIR on the paths named
//! in the specification. Assume Rust safety, faithful services, valid
//! discriminants and frames outside the specified effects. Projecting a
//! method checks these paths under contract. It cannot certify the safety
//! of the method or exhaust arbitrary Rust executions.
//!
//! Readers.lean tracks registrations in one local ExclusiveWriter database.
//! Rust lifetimes protect borrowed views. TableHandles.lean includes untyped
//! tables and multimap owners. Untyped opens can consume another read
//! handle, including on lookup failure. ReadClient.lean uses the typed
//! map interface and checks that each yielded key and value can outlive
//! the transaction, table and iterator independently.
//!
//! Writers.lean separates the open or staged table from the directory.
//! StageCode.lean and FlushCode.lean follow close, reopen and finalization.
//! WriterClient.lean uses the M3 update relation for a fixed table. An
//! abandoned writer guard can leave the slot busy even after rollback.
//! Cancellation.lean follows the same I/O latch through Drop and abort,
//! checking which paths return pages and which leave repair required.
//! Persistent savepoint changes prevent a durability downgrade. A
//! refused setter does not consume the writer.
//!
//! Outcome.lean combines the durability setter, dispatch, memory protocol,
//! outer result and invalidation latch. Publication.lean interprets the
//! header stores under lock. The failure cases use representative paths
//! to the local error exits. Loop bodies and their exhaustion edges are
//! checked separately. Quick repair forces the first flush on the paths
//! reaching the second header write. Assume successful iterator and
//! service calls follow their specified control flow without panicking.
//! Errors from the durable-id lookup or registration after a barrier
//! are conservative service cases. The local lock implementations here
//! need never produce them. Storage errors can make the disk outcome
//! uncertain. The model excludes recovery, reopening, deferred database
//! close and cross-process access.
//!
//! Pages.lean and Ownership.lean track the global set of live extents
//! and the current writer's private subset. Reuse the M1 permission and
//! disjointness predicates via routing(). Assume faithful finite sets,
//! coherent cache reads of live pages, whole-extent storage operations,
//! and page numbers normalized by the decoder. Each allocation must come
//! from free space. Reclaiming old pages and irrevocably claiming private
//! system metadata require separate evidence from the free-page protocol.
//! The filter may have arbitrary collisions. A buffer can outlive a page.
//!
//! Gates.lean follows the ownership branches. Path.lean and Moves.lean
//! derive the permissions used by the M1/M3 edits. Directory.lean covers
//! callbacks that can move the reserved path. Subtrees.lean checks target
//! selection inside multimap relocation. Packing.lean follows allocation,
//! copies, rewrites and conditional retirement in multimap promotion and
//! compaction. PackSites.lean checks nested checksums, ordinary builders,
//! subtree collapse and deferred release on drop. These laws assume that
//! consumed actions follow the checked call protocol. Iterator,
//! builder, guard and callback contracts supply the stated arguments,
//! frames and exclusive borrowing until release. M3 supplies legal trees,
//! traversal, sizes, update bytes and a link relation covering all edges
//! the directory and typed tables can follow. Assertions and storage
//! failures confer no successful continuation past the failed check.
//!
//! Horizons.lean, Pins.lean and Reclaim.lean model the reader, savepoint
//! and durable-ancestor pins, both freed tables, and the pending queues.
//! Follow the checked calls under lock, assuming ordered key iteration,
//! correct serialization, unique normalized page identities and faithful
//! allocation and retirement indexes. Assume checked arithmetic throughout
//! (including counts, pagination and savepoint IDs). Retirement.lean gives
//! the journal update, restore and purge laws. M3 supplies release lists
//! and page lineage within each tree. Different versions may share pages.
//!
//! Handoff.lean splits stored records from the immediate system drain,
//! including allocator snapshot retries. DeferredQueue.lean follows both
//! filters for unpersisted pages. Only successful registration allows the
//! deferred writer to drain the resulting vector. Its work flag is the
//! disjunction of the actual data and system storage replies.
//!
//! Buddy.lean proves the interval and freshness laws for free, split,
//! coalesce and reissue. Assume faithful free bitmap operations and region
//! layout, growth into unused space, and shrinkage confined to free space.
//! Work.lean combines the allocator with the writer ledger, including
//! reset, rollback and adoption of volatile epilogue pages only after
//! rollback is impossible. AllocatorView.lean relates returned extents to
//! the bitmap after splits, coalescing or region withdrawal. The empty
//! abstract filter can represent a drained allocator with stale hits,
//! including between two publications in one commit. ReclaimClient.lean
//! checks concrete cutoffs, duplicate guards, savepoint drops, allocator
//! views and reuse at a different page order.

#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;

mod methods;
mod projection;

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use serde_json::json;
use sha2::{Digest, Sha256};

const TARGET: &str = "x86_64-unknown-linux-gnu";
const SOURCES: &str = "cb9e073c6752210070f8efa984bc4fe77b101227f90c535981e755e14a6e130b";
const LEAN: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/redb_transactions");
const MODULES: &[(&str, &str)] = &[
    ("Controller", "specification"),
    ("ReadMir", "specification"),
    ("StartMir", "specification"),
    ("FinishMir", "specification"),
    ("StageMir", "specification"),
    ("CommitMir", "specification"),
    ("PublishMir", "specification"),
    ("AllocationMir", "specification"),
    ("OwnershipMir", "specification"),
    ("EditMir", "specification"),
    ("PathMir", "specification"),
    ("MoveMir", "specification"),
    ("PackMir", "specification"),
    ("Routing", "specification"),
    ("HorizonMir", "specification"),
    ("TableMir", "specification"),
    ("UnpersistedMir", "specification"),
    ("SaveMir", "specification"),
    ("BuddyMir", "specification"),
    ("SlotMir", "specification"),
    ("Slots", "specification"),
    ("ReadCode", "specification"),
    ("HandleCode", "specification"),
    ("TableHandles", "specification"),
    ("Readers", "specification"),
    ("Protocol", "specification"),
    ("Publication", "specification"),
    ("WriterCode", "specification"),
    ("FinishCode", "specification"),
    ("CommitCode", "specification"),
    ("StageCode", "specification"),
    ("FlushCode", "specification"),
    ("ReturnCode", "specification"),
    ("PostCode", "specification"),
    ("Writers", "specification"),
    ("Cancellation", "specification"),
    ("Outcome", "specification"),
    ("AllocationCode", "specification"),
    ("OwnershipCode", "specification"),
    ("Pages", "specification"),
    ("Ownership", "specification"),
    ("Gates", "specification"),
    ("EditCode", "specification"),
    ("PathCode", "specification"),
    ("MoveCode", "specification"),
    ("Subtrees", "specification"),
    ("Moves", "specification"),
    ("Path", "specification"),
    ("PackCode", "specification"),
    ("PackSites", "specification"),
    ("Packing", "specification"),
    ("Directory", "specification"),
    ("HorizonCode", "specification"),
    ("TableCode", "specification"),
    ("QueueCode", "specification"),
    ("RepairCode", "specification"),
    ("TrackingCode", "specification"),
    ("SaveCode", "specification"),
    ("RestoreCode", "specification"),
    ("BuddyCode", "specification"),
    ("Horizons", "specification"),
    ("Buddy", "specification"),
    ("Reclaim", "specification"),
    ("Retirement", "specification"),
    ("Handoff", "specification"),
    ("DeferredQueue", "specification"),
    ("Work", "specification"),
    ("AllocatorView", "specification"),
    ("Pins", "specification"),
    ("Spec", "specification"),
    ("Ids", "proof"),
    ("SlotProof", "proof"),
    ("ReadProof", "proof"),
    ("HandleProof", "proof"),
    ("ReaderProof", "proof"),
    ("ReadClient", "proof"),
    ("PublicationProof", "proof"),
    ("WriterCodeProof", "proof"),
    ("FinishProof", "proof"),
    ("CommitProof", "proof"),
    ("StageCodeProof", "proof"),
    ("FlushCodeProof", "proof"),
    ("ReturnProof", "proof"),
    ("PostProof", "proof"),
    ("WriterProof", "proof"),
    ("WriterClient", "proof"),
    ("CancellationProof", "proof"),
    ("OutcomeProof", "proof"),
    ("AllocationProof", "proof"),
    ("OwnershipProof", "proof"),
    ("PagesProof", "proof"),
    ("CowProof", "proof"),
    ("PageClient", "proof"),
    ("GatesProof", "proof"),
    ("EditCodeProof", "proof"),
    ("PathCodeProof", "proof"),
    ("MoveCodeProof", "proof"),
    ("SubtreesProof", "proof"),
    ("MovesProof", "proof"),
    ("PathProof", "proof"),
    ("PackCodeProof", "proof"),
    ("PackSitesProof", "proof"),
    ("PackingProof", "proof"),
    ("DirectoryProof", "proof"),
    ("CowClient", "proof"),
    ("HorizonCodeProof", "proof"),
    ("TableCodeProof", "proof"),
    ("QueueCodeProof", "proof"),
    ("RepairCodeProof", "proof"),
    ("TrackingCodeProof", "proof"),
    ("SaveCodeProof", "proof"),
    ("RestoreCodeProof", "proof"),
    ("BuddyCodeProof", "proof"),
    ("HorizonProof", "proof"),
    ("BuddyProof", "proof"),
    ("ReclaimProof", "proof"),
    ("RetirementProof", "proof"),
    ("HandoffProof", "proof"),
    ("DeferredQueueProof", "proof"),
    ("WorkProof", "proof"),
    ("AllocatorViewProof", "proof"),
    ("PinProof", "proof"),
    ("ReclaimClient", "proof"),
    ("Proof", "proof"),
];

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn collect(root: &Path, dir: &Path, files: &mut BTreeMap<String, Vec<u8>>) -> Result<()> {
    for entry in fs::read_dir(root.join(dir))? {
        let entry = entry?;
        let file = dir.join(entry.file_name());
        let ty = entry.file_type()?;
        if ty.is_dir() {
            collect(root, &file, files)?;
        } else if !ty.is_file() {
            return Err(format!("expected a regular file: {}", file.display()).into());
        } else if file.extension().is_some_and(|x| x == "rs") {
            files.insert(file.to_str().ok_or("non-UTF8 path")?.into(), fs::read(entry.path())?);
        }
    }
    Ok(())
}

// Hash the same sorted relative paths and bytes used by both captures.
fn sources(redb: &Path, unit: &Path) -> Result<Vec<String>> {
    let mut files = BTreeMap::new();
    collect(redb, Path::new("src"), &mut files)?;
    let mut digest = Sha256::new();
    for (path, bytes) in &files {
        digest.update(path.as_bytes());
        digest.update([0]);
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }
    if format!("{:x}", digest.finalize()) != SOURCES {
        return Err("redb src differs from the pinned revision".into());
    }
    fs::create_dir(unit)?;
    for (name, bytes) in &files {
        let path = unit.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, bytes)?;
    }
    Ok(files.into_keys().collect())
}

type Methods = &'static [(&'static str, &'static str)];

const CONTROLLERS: &[(&str, Methods)] = &[
    ("ReadMir", methods::READERS),
    ("BuddyMir", methods::BUDDY_PATHS),
    ("SaveMir", methods::SAVE_PATHS),
    ("UnpersistedMir", methods::UNPERSISTED_PATHS),
    ("TableMir", methods::TABLE_PATHS),
    ("HorizonMir", methods::HORIZON_PATHS),
    ("MoveMir", methods::MOVE_PATHS),
    ("PackMir", methods::PACK_PATHS),
    ("PathMir", methods::PATH_PATHS),
    ("EditMir", methods::EDIT_PATHS),
    ("OwnershipMir", methods::OWNERSHIP_PATHS),
    ("AllocationMir", methods::ALLOCATION_PATHS),
    ("PublishMir", methods::PUBLISH_PATHS),
    ("StageMir", methods::STAGE_PATHS),
    ("CommitMir", methods::COMMIT_PATHS),
    ("FinishMir", methods::FINISH_PATHS),
    ("StartMir", methods::START_PATHS),
];

#[derive(Default)]
struct Capture {
    modules: BTreeMap<&'static str, String>,
}

impl Callbacks for Capture {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        anneal_rustc_capture::family::configure_session(config, &BTreeMap::new()).unwrap();
    }

    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        assert!(tcx.dcx().has_errors().is_none());
        let mut ids = BTreeMap::new();
        for &id in tcx.mir_keys(()) {
            if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
                ids.entry(tcx.def_path_str(id.to_def_id())).or_insert_with(Vec::new).push(id);
            }
        }
        for &(module, names) in CONTROLLERS {
            let mut text =
                format!("prelude\nimport Controller\n\nnamespace {module}\nopen Flow\n\n");
            for &(label, path) in names {
                let [id] = ids[path].as_slice() else { panic!("ambiguous {path}") };
                let body = tcx.mir_drops_elaborated_and_const_checked(*id).borrow();
                text.push_str(&projection::emit(tcx, &body, label, path));
                let arg = match label {
                    "setMode" => Some(2),
                    "equalMode" | "equalPost" => Some(1),
                    _ => None,
                };
                if let Some(i) = arg {
                    let local = rustc_middle::mir::Local::from_usize(i);
                    text.push_str(&projection::tags(tcx, body.local_decls[local].ty, label));
                }
                // Check each promoted operand of the two mode comparisons.
                // Its path alone would omit the enum variant being compared.
                if matches!(label, "helper" | "durableCommit") {
                    let values = tcx.promoted_mir(id.to_def_id());
                    let [value] = values.raw.as_slice() else {
                        panic!("expected one promoted comparison operand in {path}");
                    };
                    text.push_str(&projection::emit(
                        tcx,
                        value,
                        &format!("{label}Mode"),
                        &format!("{path}::promoted[0]"),
                    ));
                }
            }
            text.push_str(&format!("end {module}\n"));
            assert!(self.modules.insert(module, text).is_none());
        }
        assert!(tcx.dcx().has_errors().is_none());
        Compilation::Stop
    }
}

fn generate(unit: &Path, sysroot: &Path) -> Result<Capture> {
    assert_eq!(
        rustc_interface::util::rustc_version_str(),
        Some("1.98.0-nightly (f8a08b688 2026-05-30)")
    );
    let root = unit.join("src/lib.rs");
    let args = [
        "redb_transactions",
        root.to_str().ok_or("non-UTF8 crate root")?,
        "--crate-name=redb",
        "--crate-type=lib",
        "--edition=2024",
        "--target",
        TARGET,
        "--emit=metadata",
        "-Copt-level=0",
        "-Cpanic=abort",
        "-Cdebug-assertions=no",
        "-Coverflow-checks=yes",
        "-Zmir-preserve-ub",
        "-Zmir-opt-level=0",
        "-Zallow-features=",
        "-Zthreads=1",
        "--sysroot",
        sysroot.to_str().ok_or("non-UTF8 sysroot")?,
    ];
    let mut capture = Capture::default();
    rustc_driver::run_compiler(&args.map(String::from), &mut capture);
    assert!(!capture.modules.is_empty());
    Ok(capture)
}

// Check the two native slot selectors on their actual layouts, separately
// from the total function proofs for the scalar transaction ID operations.
// Use the same inputs and compiler flags. Only rename the Lean namespace
// and remove absolute name qualifiers in generated strings.
fn selectors(unit: &Path, sysroot: &Path, files: &[String]) -> Result<String> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path().join("selectors");
    let mut cmd = Command::new("anneal-rustc-capture");
    cmd.arg("capture")
        .arg("--sysroot")
        .arg(sysroot)
        .arg("--out-dir")
        .arg(&dir)
        .arg("--crate-root")
        .arg(unit.join("src/lib.rs"))
        .args([
            "--crate-name",
            "redb",
            "--target",
            TARGET,
            "--edition",
            "2024",
            "--panic",
            "abort",
            "--overflow-checks",
            "--select",
            "tree_store::page_store::page_manager::InMemoryState::latest_slot",
            "--select",
            "tree_store::page_store::header::DatabaseHeader::published_slot",
        ]);
    for file in files {
        cmd.arg("--source-file").arg(unit.join(file));
    }
    if !cmd.status()?.success() {
        return Err("slot selector capture failed".into());
    }
    Ok(fs::read_to_string(dir.join("Captured.lean"))?
        .replace("namespace Captured\n", "namespace SlotMir\n")
        .replace("end Captured\n", "end SlotMir\n")
        .replace("_root_.Char.ofNat", "Char.ofNat")
        .replace("_root_.String.ofList", "String.ofList"))
}

// Reuse the M1 routing interface verbatim, without its generated MIR or
// proofs. Its module named Spec would collide with this claim. Keep the
// input declarations in their own namespace and fail on a missing bound.
fn routing() -> Result<String> {
    fn part<'a>(src: &'a str, first: &str, until: &str) -> Result<&'a str> {
        let start = src.find(first).ok_or_else(|| format!("M1 lacks {first}"))?;
        let (body, _) = src[start..]
            .split_once(until)
            .ok_or_else(|| format!("M1 lacks {until} after {first}"))?;
        Ok(body)
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../cargo-anneal/tests/fixtures/profile_v2_branch_layout");
    let spec = fs::read_to_string(dir.join("Spec.lean"))?;
    let journal = fs::read_to_string(dir.join("JournalSpec.lean"))?;
    let edits = fs::read_to_string(dir.join("LeafEditSpec.lean"))?;
    let grow = fs::read_to_string(dir.join("GrowSpec.lean"))?;
    let action = fs::read_to_string(dir.join("LeafActionSpec.lean"))?;
    Ok([
        "prelude\nimport Trusted.MirAst\n\nnamespace M1\n\n",
        part(&spec, "abbrev Bytes :=", "abbrev Store :=")?,
        part(&spec, "def offsetBytes ", "def fitsColumn ")?,
        part(&spec, "def keyStart ", "noncomputable def payload ")?,
        part(&spec, "def readNat :", "def readNumber ")?,
        part(&spec, "inductive Node where", "noncomputable def readLeaf ")?,
        part(&journal, "abbrev Directory :=", "def put ")?,
        part(&journal, "def Disjoint ", "def extent ")?,
        "namespace LeafEdit\n\n",
        part(&edits, "def extra ", "def insertSpace ")?,
        part(&edits, "def count ", "def write ")?,
        "end LeafEdit\n\n",
        part(&grow, "structure Source where", "def Source.call ")?,
        part(&action, "structure Slot where", "def first (x : Slot)")?,
        part(&action, "def Permission ", "def space (x : Slot)")?,
        "end Slot\nend M1\n",
    ]
    .concat())
}

fn main() -> Result<()> {
    let args = env::args_os().skip(1).map(PathBuf::from).collect::<Vec<_>>();
    let [redb, unit, sysroot] = args.as_slice() else {
        return Err("expected a redb checkout, new directory and sysroot".into());
    };
    let files = sources(redb, unit)?;
    let mut capture = generate(unit, sysroot)?;
    capture.modules.insert("SlotMir", selectors(unit, sysroot, &files)?);
    capture.modules.insert("Routing", routing()?);
    let mut inputs = Vec::new();
    for &(module, role) in MODULES {
        let path = format!("{module}.lean");
        if let Some(text) = capture.modules.remove(module) {
            fs::write(unit.join(&path), text)?;
        } else {
            fs::copy(Path::new(LEAN).join(&path), unit.join(&path))?;
        }
        inputs.push(json!({"module": module, "path": path, "role": role}));
    }
    assert!(capture.modules.is_empty());
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".", "crate_root": "src/lib.rs", "crate_name": "redb",
            "edition": "2024", "target": TARGET, "panic": "abort",
            "overflow_checks": true, "cfg": [], "source_files": files
        },
        "scope": {
            "kind": "selected_unit",
            "roots": [
                "transaction_tracker::TransactionId::new",
                "transaction_tracker::TransactionId::next",
                "transaction_tracker::TransactionId::raw_id"
            ]
        },
        "proof": {
            "source_root": ".", "specification": "Spec.specs", "theorem": "Proof.verify",
            "sources": inputs
        }
    });
    fs::write(unit.join("request.json"), serde_json::to_vec_pretty(&request)?)?;
    Ok(())
}
