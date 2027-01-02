// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Runs a fixture of safe functions that call one family of library
//! operations.

use std::fs;

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{VerifyOutcome, run_request, structs_request};

/// A crate with its specification and proof, for a run under
/// `"panic": "abort"`.
pub(crate) struct LibraryFixture {
    dir: TempDir,
    request: Value,
    lib: &'static str,
}

impl LibraryFixture {
    pub(crate) fn new(
        crate_name: &str,
        scope: Value,
        lib: &'static str,
        spec: &str,
        proof: &str,
    ) -> Self {
        let dir = TempDir::new().unwrap();
        let (rust_dir, lean_dir) = (dir.path().join("rust"), dir.path().join("lean"));
        fs::create_dir_all(&rust_dir).unwrap();
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(rust_dir.join("lib.rs"), lib).unwrap();
        fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
        fs::write(lean_dir.join("Proof.lean"), proof).unwrap();
        let mut request = structs_request(&rust_dir, &lean_dir, crate_name, scope);
        request["compilation"]["panic"] = json!("abort");
        request["compilation"]["edition"] = json!("2024");
        Self { dir, request, lib }
    }

    fn run(&self, name: &str) -> VerifyOutcome {
        run_request(self.dir.path(), name, &self.request)
    }

    /// Runs the fixture, which must verify. The audit points out that its
    /// specification claims the absence of undefined behavior and nothing else.
    pub(crate) fn run_ok(&self, name: &str, expected_status: &str) -> VerifyOutcome {
        let ok = self.run(name);
        ok.expect_ok_with_warnings(expected_status, &["trivial_property"]);
        ok
    }

    /// Runs the fixture, which must verify without a warning.
    pub(crate) fn run_proven(&self, name: &str, expected_status: &str) {
        self.run(name).expect_ok(expected_status);
    }

    /// Runs the unchanged proof on the crate with `from` replaced by `to`.
    pub(crate) fn run_edited(&self, name: &str, from: &str, to: &str) -> VerifyOutcome {
        assert_eq!(self.lib.matches(from).count(), 1, "{from}");
        fs::write(self.dir.path().join("rust/lib.rs"), self.lib.replace(from, to)).unwrap();
        self.run(name)
    }
}
