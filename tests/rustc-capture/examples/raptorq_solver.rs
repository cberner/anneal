// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Report what capture refuses in the solver of `raptorq`.
//!
//! Use an offline checkout of https://github.com/cberner/raptorq at
//! 5bb2cd4e8d59cb9a1ff625e1f8a6846b5b9f9856 (version 2.0.2). From the Anneal
//! root, run this with the pinned Rust toolchain on x86_64 Linux:
//!
//! ```text
//! cargo run --locked -p anneal-rustc-capture-tests --example raptorq_solver \
//!   -- /path/to/raptorq
//! ```
//!
//! Capture does not look into the callees of a function that it refuses. The
//! example therefore selects every function of `pi_solver` that a release build
//! has, once for each matrix type, and does this with and without the feature
//! `std`. A build without `std` has no SIMD code. The example prints all
//! refusals by the issue that is about them.
//!
//! `KNOWN` lists what capture is known to refuse. The example fails on any
//! other refusal, and also if an entry no longer occurs, so remove an entry
//! when capture learns to handle it. If the list is empty, the solver and all
//! its callees are captured.

// Required so that `std` comes from the libraries of the compiler, as in
// `src/bin/anneal-rustc-capture-test-bin.rs`.
#![feature(rustc_private)]

extern crate rustc_driver;

use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use anneal_testkit::default_rust_sysroot;
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

/// The output of `sha256sum src/*.rs | sha256sum` in the checkout.
const SOURCES_SHA256: &str = "4dec16d1b356062e06e109ce74314e7f1912972085fbe262542c33ac7ecc3bd0";

const MATRICES: [&str; 2] = ["matrix::DenseBinaryMatrix", "sparse_matrix::SparseBinaryMatrix"];

/// Functions that are generic over the matrix type.
const GENERIC: [&str; 35] = [
    "pi_solver::FirstPhaseRowSelectionStats::add_graph_edge",
    "pi_solver::FirstPhaseRowSelectionStats::first_phase_graph_substep",
    "pi_solver::FirstPhaseRowSelectionStats::first_phase_graph_substep_build_adjacency",
    "pi_solver::FirstPhaseRowSelectionStats::first_phase_selection",
    "pi_solver::FirstPhaseRowSelectionStats::new",
    "pi_solver::FirstPhaseRowSelectionStats::rebuild_connected_components",
    "pi_solver::FirstPhaseRowSelectionStats::recompute_row",
    "pi_solver::FirstPhaseRowSelectionStats::remove_graph_edge",
    "pi_solver::FirstPhaseRowSelectionStats::resize",
    "pi_solver::IntermediateSymbolDecoder::<T>::apply_deferred_symbol_ops",
    "pi_solver::IntermediateSymbolDecoder::<T>::backwards_elimination",
    "pi_solver::IntermediateSymbolDecoder::<T>::execute",
    "pi_solver::IntermediateSymbolDecoder::<T>::fifth_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::first_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::first_phase_swap_columns_substep",
    "pi_solver::IntermediateSymbolDecoder::<T>::fma_hdpc_row",
    "pi_solver::IntermediateSymbolDecoder::<T>::fma_rows",
    "pi_solver::IntermediateSymbolDecoder::<T>::fourth_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::get_symbol_add_ops",
    "pi_solver::IntermediateSymbolDecoder::<T>::get_symbol_add_ops_by_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::get_symbol_mul_ops",
    "pi_solver::IntermediateSymbolDecoder::<T>::get_symbol_mul_ops_by_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::new",
    "pi_solver::IntermediateSymbolDecoder::<T>::new_no_hdpc",
    "pi_solver::IntermediateSymbolDecoder::<T>::record_fma_rows",
    "pi_solver::IntermediateSymbolDecoder::<T>::record_hdpc_symbol_ops",
    "pi_solver::IntermediateSymbolDecoder::<T>::record_mul_row",
    "pi_solver::IntermediateSymbolDecoder::<T>::record_reduce_to_row_echelon",
    "pi_solver::IntermediateSymbolDecoder::<T>::record_symbol_ops",
    "pi_solver::IntermediateSymbolDecoder::<T>::second_phase",
    "pi_solver::IntermediateSymbolDecoder::<T>::swap_columns",
    "pi_solver::IntermediateSymbolDecoder::<T>::swap_rows",
    "pi_solver::IntermediateSymbolDecoder::<T>::third_phase",
    "pi_solver::fused_inverse_mul_symbols",
    "pi_solver::fused_inverse_mul_symbols_no_hdpc",
];

const CONCRETE: [&str; 5] = [
    "pi_solver::FirstPhaseRowSelectionStats::first_phase_original_degree_substep",
    "pi_solver::FirstPhaseRowSelectionStats::size_in_bytes",
    "pi_solver::FirstPhaseRowSelectionStats::swap_columns",
    "pi_solver::FirstPhaseRowSelectionStats::swap_rows",
    "pi_solver::symbol_index",
];

/// A refusal that capture is known to make.
struct Known {
    /// The issue about it.
    issue: u32,
    /// Whether the issue names the operation or the type.
    named: bool,
    /// How the path of the refused function starts.
    function: &'static str,
    /// A part of the reason that capture gives.
    reason: &'static str,
}

const fn known(issue: u32, function: &'static str, reason: &'static str) -> Known {
    Known { issue, named: true, function, reason }
}

const fn unnamed(issue: u32, function: &'static str, reason: &'static str) -> Known {
    Known { issue, named: false, function, reason }
}

const MIXED_POINTERS: &str = "body mixes reference and raw-pointer locals";

/// All known refusals. The first entry that fits a refusal counts.
const KNOWN: &[Known] = &[
    unnamed(63, "sparse_vec::SparseBinaryVec::retain::<", "`alloc::vec::Vec::<T, A>::retain`"),
    unnamed(63, "sparse_vec::SparseBinaryVec::retain::<", "closure value escapes into a call"),
    known(70, "octets::", "refuses `*const T` to `*mut T` casts"),
    known(70, "octets::", "`alloc::vec::Vec::<T, A>::as_ptr` requires"),
    known(70, "symbol_slab::AlignedBytes::zeroed", "`alloc::vec::Vec::<T, A>::as_ptr` requires"),
    unnamed(70, "symbol_slab::AlignedBytes::zeroed", "<impl *const T>::align_offset`"),
    known(70, "symbol_slab::SymbolSlab::get_pair_mut", MIXED_POINTERS),
    // This one is not a `#[target_feature]` function.
    unnamed(72, "octets::add_assign_fallback", MIXED_POINTERS),
    known(72, "octets::", MIXED_POINTERS),
    known(72, "octets_gfni::", MIXED_POINTERS),
];

/// The files of the crate, which must have the pinned digest.
fn sources(checkout: &Path) -> Vec<PathBuf> {
    let mut names: Vec<String> = fs::read_dir(checkout.join("src"))
        .expect("read src of the checkout")
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    let mut digests = String::new();
    for name in &names {
        let digest = Sha256::digest(fs::read(checkout.join("src").join(name)).unwrap());
        digests += &format!("{digest:x}  src/{name}\n");
    }
    let digest = format!("{:x}", Sha256::digest(&digests));
    assert_eq!(digest, SOURCES_SHA256, "the checkout is not at the pinned commit");
    names.iter().map(|name| checkout.join("src").join(name)).collect()
}

/// Check that `GENERIC` and `CONCRETE` name every function of `pi_solver` that
/// a release build has. If two types have a function of the same name, both
/// lists together must have this name twice.
fn check_functions(checkout: &Path) {
    let source = fs::read_to_string(checkout.join("src/pi_solver.rs")).unwrap();
    let mut functions = Vec::new();
    let mut in_release = true;
    for line in source.lines().take_while(|line| *line != "mod tests {").map(str::trim) {
        let item = line.strip_prefix("pub ").unwrap_or(line);
        if let Some(signature) = item.strip_prefix("fn ") {
            if in_release {
                functions.push(signature.split(['<', '(']).next().unwrap());
            }
        } else if line == "#[cfg(debug_assertions)]" || line.contains("\"benchmarking\"") {
            in_release = false;
            continue;
        }
        in_release |= !line.starts_with("#[") && !line.starts_with("//");
    }
    let name = |path: &&'static str| path.rsplit("::").next().unwrap();
    let mut listed: Vec<&str> = GENERIC.iter().chain(&CONCRETE).map(name).collect();
    functions.sort_unstable();
    listed.sort_unstable();
    assert_eq!(listed, functions, "the solver has other functions");
}

/// The refusals of each function, with all functions for `matrix` selected.
fn refusals(checkout: &Path, matrix: &str, std: bool) -> BTreeMap<String, Vec<String>> {
    let work = tempfile::tempdir().unwrap();
    let mut capture = Command::new(env::current_exe().unwrap());
    capture
        .args(["capture", "--report-unsupported", "--crate-name=raptorq", "--edition=2024"])
        .arg("--target=x86_64-unknown-linux-gnu")
        .args(std.then_some("--cfg=feature=\"std\""))
        .arg("--sysroot")
        .arg(default_rust_sysroot().unwrap())
        .arg("--out-dir")
        .arg(work.path().join("capture"))
        .arg("--crate-root")
        .arg(checkout.join("src/lib.rs"));
    for source in sources(checkout) {
        capture.arg("--source-file").arg(source);
    }
    for path in GENERIC {
        let instance = json!({"path": path, "args": [matrix]});
        capture.arg("--instantiate").arg(instance.to_string());
    }
    for path in CONCRETE {
        capture.args(["--select", path]);
    }
    let output = capture.output().unwrap();
    let status: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("capture has no status: {error}: {output:?}"));
    let items = status["report"]["by_item"]
        .as_object()
        .unwrap_or_else(|| panic!("capture made no report: {status}"));
    let reason = |site: &Value| site["reason"].as_str().unwrap().to_owned();
    items
        .iter()
        .map(|(item, sites)| (item.clone(), sites.as_array().unwrap().iter().map(reason).collect()))
        .collect()
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let checkout = match (args.next(), args.next()) {
        // This example is also the capture tool that it runs.
        (Some(first), _) if first == "capture" => return anneal_rustc_capture::cli_main(),
        (Some(checkout), None) => PathBuf::from(checkout),
        _ => {
            eprintln!("usage: raptorq_solver <checkout of raptorq>");
            return ExitCode::from(2);
        }
    };

    check_functions(&checkout);
    let mut functions: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut without_std = BTreeSet::new();
    let mut found = vec![BTreeSet::new(); KNOWN.len()];
    let mut other = BTreeSet::new();
    for (matrix, std) in MATRICES.into_iter().flat_map(|matrix| [(matrix, true), (matrix, false)]) {
        for (function, reasons) in refusals(&checkout, matrix, std) {
            if !std {
                without_std.insert(function.clone());
            }
            let issues = functions.entry(function.clone()).or_default();
            for reason in reasons {
                let fits = |known: &Known| {
                    function.starts_with(known.function) && reason.contains(known.reason)
                };
                match KNOWN.iter().position(fits) {
                    Some(index) => {
                        issues.insert(KNOWN[index].issue);
                        found[index].insert(function.clone());
                    }
                    None => {
                        other.insert(format!("{function}: {reason}"));
                    }
                }
            }
        }
    }

    println!(
        "{} functions are refused, {} of them also in a build without `std`:",
        functions.len(),
        without_std.len()
    );
    let mut by_issue: BTreeMap<u32, usize> = BTreeMap::new();
    for (function, issues) in &functions {
        for issue in issues {
            *by_issue.entry(*issue).or_default() += 1;
        }
        let issues: Vec<String> = issues.iter().map(|issue| format!("#{issue}")).collect();
        let note = if without_std.contains(function) { " (also without `std`)" } else { "" };
        println!("  {function}: {}{note}", issues.join(" "));
    }
    println!("functions by issue:");
    for (issue, count) in by_issue {
        println!("  #{issue}: {count}");
    }
    println!("reasons, with the number of functions:");
    for (known, functions) in KNOWN.iter().zip(&found) {
        let note = if known.named { "" } else { " (the issue does not name it)" };
        let Known { issue, function, reason, .. } = known;
        println!("  #{issue} {:3} {function:?}, {reason:?}{note}", functions.len());
    }
    for refusal in &other {
        println!("not in `KNOWN`: {refusal}");
    }
    let mut gone = false;
    for (known, _) in KNOWN.iter().zip(&found).filter(|(_, functions)| functions.is_empty()) {
        let Known { function, reason, .. } = known;
        println!("no longer refused, remove it from `KNOWN`: {function:?}, {reason:?}");
        gone = true;
    }
    if other.is_empty() && !gone { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
