// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Run the public examples inline after a local verification. In Fork CI
//! the examples start in parallel with verification. Each runner records
//! the exact Lean imports it used. CI requires all example jobs to match
//! the library exported by the successful verification.

use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
    process::Command,
    time::Instant,
};

use cargo_anneal::{OLEAN_PARTS, ParallelDagPlan, run_parallel_dag};
use serde_json::Value;
use sha2::{Digest, Sha256};

use super::super::{
    EDIT_RUN_LIMIT, PROOFS, byte_separator_mir, check_capture, compile_with_permit, page_capture,
    stage_redb, tools,
};

pub(crate) fn check(dir: &Path, request: &Value) {
    let lib = dir.join("artifacts-packing/lean-lib");
    assert!(lib.join("OrderedVerify.olean").is_file());
    if let Some(path) = super::ci_reports() {
        assert_eq!(env::var("ANNEAL_CI_SHARD").unwrap(), "ordered");
        assert!(env::var_os("ANNEAL_TEST_REDB_RECEIPTS").is_some());
        let inputs = library(dir, request, &dir.join("artifacts-packing/capture"));
        super::report(&path, "library", &digest(&inputs, &lib));
    } else {
        replay(&lib, examples(), 1);
    }
}

struct Module {
    name: String,
    source: String,
    mode: Mode,
}

enum Mode {
    Example(&'static str),
    Spec,
    Other,
}

impl Module {
    fn path(&self, extension: &str) -> String {
        format!("{}.{extension}", self.name.replace('.', "/"))
    }

    // Scheduling hints only. Lean resolves and checks all imports in a
    // fresh directory. These sources use one import per line.
    fn imports(&self) -> impl Iterator<Item = &str> {
        self.source.lines().filter_map(|line| {
            let line = line.trim();
            let item = line.strip_prefix("public ").unwrap_or(line).strip_prefix("import ")?;
            item.strip_prefix("all ").unwrap_or(item).split_whitespace().next()
        })
    }

    fn compile(&self, dir: &Path, lib: &Path) {
        if let Mode::Example(limit) = self.mode {
            compile_with_permit(dir, lib, &self.name, limit);
            return;
        }
        let mut cmd = Command::new(&tools().lean);
        cmd.current_dir(dir).env("LEAN_PATH", dir).args([
            "-j1",
            "-M4800",
            "-t0",
            "-DElab.async=false",
            "-Ddebug.skipKernelTC=false",
        ]);
        if matches!(self.mode, Mode::Spec) {
            cmd.args(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]);
        }
        let output = cmd.arg("-o").arg(self.path("olean")).arg(self.path("lean")).output().unwrap();
        assert!(output.status.success(), "{}: {output:?}", self.name);
    }
}

// The verified request names every authored module. Add its primary
// capture and the repository imports used by these files.
fn library(dir: &Path, request: &Value, capture: &Path) -> Vec<Module> {
    let mut modules = vec![Module {
        name: "Captured".into(),
        source: fs::read_to_string(capture.join("Captured.lean")).unwrap(),
        mode: Mode::Other,
    }];
    for file in request["proof"]["sources"].as_array().unwrap() {
        let name = file["module"].as_str().unwrap();
        assert_eq!(file["path"], format!("{name}.lean"));
        modules.push(Module {
            name: name.to_owned(),
            source: fs::read_to_string(dir.join(format!("{name}.lean"))).unwrap(),
            mode: match file["role"].as_str().unwrap() {
                "specification" => Mode::Spec,
                "proof" => Mode::Other,
                role => panic!("unexpected role {role}"),
            },
        });
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut seen = BTreeSet::new();
    let mut index = 0;
    while index < modules.len() {
        let mut imports = Vec::new();
        for name in modules[index].imports() {
            let folder = match name.split('.').next().unwrap() {
                "Trusted" => "trusted/lean",
                "Anneal" => "theory",
                _ => continue,
            };
            if seen.insert(name.to_owned()) {
                let path = format!("{}.lean", name.replace('.', "/"));
                imports.push(Module {
                    name: name.to_owned(),
                    source: fs::read_to_string(root.join(folder).join(path)).unwrap(),
                    mode: Mode::Other,
                });
            }
        }
        modules.extend(imports);
        index += 1;
    }
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    assert!(modules.windows(2).all(|w| w[0].name != w[1].name));
    modules
}

// Bind both sources and the files available for import. Module-mode
// imports have additional server and private parts. The examples run
// with only these files on their library path.
fn digest(inputs: &[Module], lib: &Path) -> String {
    let mut hash = Sha256::new();
    for module in inputs {
        hash.update(module.name.as_bytes());
        hash.update([0, u8::from(matches!(module.mode, Mode::Spec))]);
        hash.update(Sha256::digest(module.source.as_bytes()));
        for part in OLEAN_PARTS {
            let path = lib.join(module.path(part));
            if part == "olean" || path.try_exists().unwrap() {
                hash.update([1]);
                hash.update(Sha256::digest(fs::read(&path).unwrap()));
            } else {
                hash.update([0]);
            }
        }
    }
    format!("{:x}", hash.finalize())
}

pub(super) fn limit(kind: &str, module: &str) -> &'static str {
    match module {
        _ if kind == "checkpoint" => EDIT_RUN_LIMIT,
        "HitCheck" | "TraceHit" | "HitDropCheck" | "FirstInsertCheck" | "SliceInsertCheck"
        | "ReplaceEntry" | "ReplaceEnd" | "ReplaceCut" | "ReplaceSuffix" | "LastCheck"
        | "HitClock" | "HitSlot" | "HitMeasure" | "LastClock" | "LastSlot" | "LastMeasure" => {
            EDIT_RUN_LIMIT
        }
        _ => "-M4096",
    }
}

pub(super) fn stage(dir: &Path, lib: &Path, name: &str, source: &str) {
    // The library precedes the fixture directory on LEAN_PATH.
    assert!(
        !lib.join(format!("{name}.olean")).try_exists().unwrap(),
        "exported module shadows public edit fixture: {name}"
    );
    fs::write(dir.join(format!("{name}.lean")), source).unwrap();
}

fn examples() -> Vec<Module> {
    let mut examples = Vec::new();
    super::public_edit_sources(|kind, module, source| {
        let limit = limit(kind, module);
        examples.push(Module {
            name: module.into(),
            source: source.into(),
            mode: Mode::Example(limit),
        });
    });
    examples
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shard {
    Edits,
    Rebalance,
    Tagged,
}

// Assign the ends of the long reduction chains to different runners.
// Include their prerequisites even when another shard needs those too.
// Walk the fixture list in reverse import order so a new standalone
// example goes to Edits by default.
fn select(mut examples: Vec<Module>, shard: Shard) -> Vec<Module> {
    let mut imported = BTreeSet::new();
    let mut needs = BTreeSet::new();
    for m in examples.iter().rev() {
        let owner = match m.name.as_str() {
            "EditRoundTrip" | "SplitPosts" | "MergePosts" | "EditRefusals" | "PhysicalCases"
            | "FinishLeaf" | "FinishBranch" => Shard::Rebalance,
            "TaggedInsert" | "TaggedControl" | "ReadTaggedEnd" => Shard::Tagged,
            _ => Shard::Edits,
        };
        if (owner == shard && !imported.contains(m.name.as_str())) || needs.contains(&m.name) {
            needs.insert(m.name.clone());
            needs.extend(m.imports().map(str::to_owned));
        }
        imported.extend(m.imports());
    }
    examples.retain(|m| needs.contains(&m.name));
    examples
}

fn check_shard(shard: Shard) {
    let reports = super::ci_reports().expect("missing CI report directory");
    let (dir, request, bytes) = byte_separator_mir();
    let request = crate::core_contracts::ordered_request(&dir, request, &bytes);
    let (primary, input) = stage_redb();
    let mut cmd = page_capture(&primary, &input);
    let roots = request["scope"]["roots"].as_array().unwrap();
    assert_eq!(roots.len(), 1);
    cmd.args(["--select", roots[0].as_str().unwrap()]);
    check_capture(&primary, cmd, 1, 1);
    let inputs = library(dir.path(), &request, &primary.path().join("capture"));
    let build = tempfile::tempdir().unwrap();
    let lib = tempfile::tempdir().unwrap();
    for m in &inputs {
        let path = build.path().join(m.path("lean"));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, &m.source).unwrap();
    }
    run(&inputs, build.path(), build.path(), 4);
    for m in &inputs {
        for part in OLEAN_PARTS {
            let path = m.path(part);
            let compiled = build.path().join(&path);
            if compiled.try_exists().unwrap() {
                let dest = lib.path().join(path);
                fs::create_dir_all(dest.parent().unwrap()).unwrap();
                fs::rename(compiled, dest).unwrap();
            }
        }
    }
    // Two 7 GiB kernel comparisons fit on a 16 GiB runner.
    replay(lib.path(), select(examples(), shard), 2);
    super::report(&reports, "library", &digest(&inputs, lib.path()));
}

#[test]
#[ignore = "run together with Ordered.verify and compare edit reports"]
fn replay_edits() {
    check_shard(Shard::Edits);
}

#[test]
#[ignore = "run together with Ordered.verify and compare edit reports"]
fn replay_rebalance() {
    check_shard(Shard::Rebalance);
}

#[test]
#[ignore = "run together with Ordered.verify and compare edit reports"]
fn replay_tagged_edits() {
    check_shard(Shard::Tagged);
}

fn plan(modules: &[Module]) -> ParallelDagPlan {
    let mut indices = BTreeMap::new();
    let mut users = vec![Vec::new(); modules.len()];
    for (i, m) in modules.iter().enumerate() {
        assert!(indices.insert(m.name.as_str(), i).is_none(), "duplicate {}", m.name);
    }
    for (i, m) in modules.iter().enumerate() {
        for dep in m.imports() {
            if let Some(&j) = indices.get(dep) {
                users[j].push(i);
            }
        }
    }
    // Start long chains of closed reductions and large imports early.
    let costs: Vec<_> = modules
        .iter()
        .map(|m| match m.mode {
            Mode::Example(EDIT_RUN_LIMIT) => 40,
            Mode::Example(_) => 1,
            _ => m.source.len() as u64,
        })
        .collect();
    ParallelDagPlan::from_indexed_edges(vec![true; modules.len()], users, "edits", "import cycle")
        .unwrap()
        .with_costs(&costs)
}

fn replay(lib: &Path, modules: Vec<Module>, workers: usize) {
    let dir = tempfile::tempdir().unwrap();
    for m in &modules {
        stage(dir.path(), lib, &m.name, &m.source);
    }
    run(&modules, dir.path(), lib, workers);
}

fn run(modules: &[Module], dir: &Path, lib: &Path, workers: usize) {
    let _permit = PROOFS.write().unwrap();
    let mut done = 0;
    run_parallel_dag(
        &plan(modules),
        workers,
        "edits",
        "public edit compilation failed",
        &mut done,
        |_, _| Ok(()),
        |i, ()| {
            let start = Instant::now();
            modules[i].compile(dir, lib);
            Ok(start.elapsed())
        },
        |n, i, elapsed| {
            *n += 1;
            if elapsed.as_secs() >= 5 || *n % 50 == 0 || *n == modules.len() {
                eprintln!("[{n}/{}] {} checked in {elapsed:.1?}", modules.len(), modules[i].name);
            }
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(done, modules.len());
}

#[test]
fn every_edit_is_scheduled_once_after_its_imports() {
    let modules = examples();
    assert_eq!(modules.len(), 248);
    let mut checked = std::collections::BTreeSet::new();
    run_parallel_dag(
        &plan(&modules),
        2,
        "edits",
        "test schedule",
        &mut checked,
        |done, i| {
            for dep in modules[i].source.lines().filter_map(|l| l.strip_prefix("import ")) {
                if modules.iter().any(|m| m.name == dep) {
                    assert!(done.contains(dep), "{} before {dep}", modules[i].name);
                }
            }
            Ok(())
        },
        |_, ()| Ok(()),
        |done, i, ()| {
            assert!(done.insert(modules[i].name.as_str()));
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(checked.len(), modules.len());
    for last in ["EditRoundTrip", "CheckedChanges", "TaggedInsert", "ReadTaggedEnd", "LastTable"] {
        assert!(checked.contains(last));
    }
}

#[test]
fn shards_cover_all_examples_with_their_prerequisites() {
    let all: BTreeSet<_> = examples().into_iter().map(|m| m.name).collect();
    let mut covered = BTreeSet::new();
    for shard in [Shard::Edits, Shard::Rebalance, Shard::Tagged] {
        let group = select(examples(), shard);
        let names: BTreeSet<_> = group.iter().map(|m| m.name.as_str()).collect();
        for m in &group {
            for dep in m.imports().filter(|dep| all.contains(*dep)) {
                assert!(names.contains(dep), "{} needs {dep}", m.name);
            }
            covered.insert(m.name.clone());
        }
        for name in ["TaggedInsert", "ReadTaggedEnd", "LookupWordEnd", "LookupSliceEnd"] {
            assert_eq!(names.contains(name), shard == Shard::Tagged);
        }
        // The tagged reads share the queries and empty table. Running the
        // plain lookup and replacement traces here would duplicate long checks.
        if shard == Shard::Tagged {
            for name in ["ReadAfterEdit", "ReplaceEnd", "LastCheck", "HitCheck"] {
                assert!(!names.contains(name), "unexpected tagged dependency: {name}");
            }
        }
        assert_eq!(names.contains("EditRoundTrip"), shard == Shard::Rebalance);
        assert_eq!(names.contains("CheckedChanges"), shard == Shard::Edits);
        for name in ["SplitEditReturn", "MergeEditReturn"] {
            assert_eq!(names.contains(name), shard == Shard::Rebalance);
        }
    }
    assert_eq!(covered, all);
}

#[test]
fn reports_bind_sources_and_all_olean_parts_independently_of_directory() {
    let mut inputs = [Module { name: "Input".into(), source: "prelude".into(), mode: Mode::Spec }];
    let a = tempfile::tempdir().unwrap();
    let b = tempfile::tempdir().unwrap();
    for dir in [&a, &b] {
        for part in OLEAN_PARTS {
            fs::write(dir.path().join(inputs[0].path(part)), part).unwrap();
        }
    }
    let expected = digest(&inputs, a.path());
    assert_eq!(digest(&inputs, b.path()), expected);
    for part in OLEAN_PARTS {
        let path = b.path().join(inputs[0].path(part));
        fs::write(&path, "other").unwrap();
        assert_ne!(digest(&inputs, b.path()), expected);
        fs::write(path, part).unwrap();
    }
    inputs[0].source.push(' ');
    assert_ne!(digest(&inputs, a.path()), expected);
}
