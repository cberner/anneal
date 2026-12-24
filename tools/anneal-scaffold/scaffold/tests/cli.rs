// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check the `anneal-scaffold` command line: writing, drift checks, and the
//! file-handling refusals.

#[path = "cli/path_validation_and_utf8.rs"]
mod path_validation_and_utf8;
#[path = "cli/write_check_and_exit_codes.rs"]
mod write_check_and_exit_codes;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

fn scaffold() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-scaffold"))
}

fn capture(identities: &[&str]) -> String {
    let bodies: Vec<_> = identities
        .iter()
        .map(|identity| {
            serde_json::json!({
                "identity": identity,
                "arg_count": 1,
                "is_unsafe": false,
                "local_tys": [
                    { "kind": "int", "width": "isize", "signed": false },
                    { "kind": "int", "width": "isize", "signed": false },
                ],
                "blocks": [{ "statements": [{}], "terminator": { "kind": "ret" } }],
            })
        })
        .collect();
    serde_json::json!({
        "schema_version": 5,
        "program": { "mir_profile_version": 1, "bodies": bodies },
    })
    .to_string()
}

struct Dir {
    dir: PathBuf,
}

impl Dir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir()
            .join(format!("anneal-scaffold-test-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn run(args: &[&Path]) -> Output {
    let mut command = scaffold();
    for arg in args {
        command.arg(arg);
    }
    command.output().unwrap()
}

fn code(output: &Output) -> Option<i32> {
    output.status.code()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn write_then_check_detects_drift_and_reordering() {
    write_check_and_exit_codes::write_then_check_detects_drift_and_reordering();
}

#[test]
fn unusable_captures_exit_one_and_usage_errors_exit_two() {
    write_check_and_exit_codes::unusable_captures_exit_one_and_usage_errors_exit_two();
}

#[test]
fn refuses_parent_components_symlinks_and_non_files() {
    path_validation_and_utf8::refuses_parent_components_symlinks_and_non_files();
}

#[cfg(unix)]
#[test]
fn non_utf8_arguments_are_usage_errors_or_paths() {
    path_validation_and_utf8::non_utf8_arguments_are_usage_errors_or_paths();
}

#[test]
fn refuses_an_output_that_names_the_capture() {
    path_validation_and_utf8::refuses_an_output_that_names_the_capture();
}

/// Run with the pinned `rustc`, `anneal-rustc-capture` and `lean` on PATH
/// and the prebuilt Trusted library on LEAN_PATH.
#[test]
#[ignore = "requires the pinned capture tool and Lean library"]
fn elaborate_large_sharded_capture() {
    let dir = Dir::new("shards");
    let source: String =
        (0..56).map(|i| format!("pub fn f{i}(d: &[u8]) -> usize {{ d.len() ^ {i} }}\n")).collect();
    let output = capture_and_elaborate(&dir, &source, &["--scope=crate"]);
    let mut shards = dir.path("capture/Captured").read_dir().unwrap();
    assert!(shards.any(|entry| entry.unwrap().path().extension().is_some_and(|ext| ext == "lean")));
    assert_eq!(output.matches("theorem admitted :").count(), 56);
}

/// Exercise both the stub signature and an executable body that calls it.
#[test]
#[ignore = "requires the pinned capture tool and Lean library"]
fn elaborate_opaque_page_stub() {
    let dir = Dir::new("page-stub");
    let source = r#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;

pub struct PageImpl { mem: Arc<[u8]>, _page_number: u32 }
impl PageImpl {
    pub fn memory(&self) -> &[u8] { &self.mem }
}
pub fn is_leaf(page: &PageImpl) -> bool { page.memory()[0] == 1 }
pub fn forward(page: PageImpl) -> PageImpl { page }
"#;
    let output = capture_and_elaborate(
        &dir,
        source,
        &["--select=is_leaf", "--select=forward", "--assume-stub=PageImpl::memory"],
    );
    assert!(output.contains("MirTy.opaqueHandle"));
    assert!(output.contains("StubBodyStaticAdmittedV2"));
    assert!(output.contains("theorem bodiesAdmitted"));
    assert_eq!(output.matches("theorem admitted :").count(), 3);
}

fn capture_and_elaborate(dir: &Dir, source: &str, selection: &[&str]) -> String {
    let lib = dir.write("lib.rs", source);
    let capture = dir.path("capture");
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output().unwrap();
    assert!(sysroot.status.success());
    let status = Command::new("anneal-rustc-capture")
        .args(["capture", "--crate-name=many", "--target=x86_64-unknown-linux-gnu"])
        .args(selection)
        .arg("--sysroot")
        .arg(String::from_utf8(sysroot.stdout).unwrap().trim())
        .arg("--crate-root")
        .arg(&lib)
        .arg("--source-file")
        .arg(&lib)
        .arg("--out-dir")
        .arg(&capture)
        .status()
        .unwrap();
    assert!(status.success());
    let out = capture.join("AutoScaffold.lean");
    let output =
        run(&[Path::new("--capture"), &capture.join("capture.json"), Path::new("--out"), &out]);
    assert_eq!(code(&output), Some(0), "{}", stderr(&output));
    let mut modules = Vec::new();
    let shards = capture.join("Captured");
    if shards.is_dir() {
        for entry in fs::read_dir(shards).unwrap() {
            modules.push(Path::new("Captured").join(entry.unwrap().file_name()));
        }
        modules.sort();
    }
    modules.extend([PathBuf::from("Captured.lean"), PathBuf::from("AutoScaffold.lean")]);
    let lib_path = std::env::var_os("LEAN_PATH").unwrap();
    let paths = std::iter::once(capture.clone()).chain(std::env::split_paths(&lib_path));
    let lean_path = std::env::join_paths(paths).unwrap();
    for file in modules {
        let status = Command::new("lean")
            .current_dir(&capture)
            .env("LEAN_PATH", &lean_path)
            .args(["-j1", "-DElab.async=false", "-o"])
            .arg(file.with_extension("olean"))
            .arg(&file)
            .status()
            .unwrap();
        assert!(status.success(), "{}", file.display());
    }
    fs::read_to_string(out).unwrap()
}
