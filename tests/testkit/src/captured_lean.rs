// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiles emitted Lean against the checkout's `Trusted.*` modules.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::{Mutex, PoisonError},
};

use crate::{at_exit::drop_at_exit, toolchain::default_lean_path};

fn trusted_lean_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../trusted/lean")
}

/// Compiles `<src_root>/<module>.lean` to `<lib>/<module>.olean`, treating
/// warnings as errors.
fn compile_module(lean: &Path, src_root: &Path, module: &str, lean_path: &Path, lib: &Path) {
    let src = src_root.join(format!("{module}.lean"));
    let olean = lib.join(format!("{module}.olean"));
    fs::create_dir_all(olean.parent().unwrap()).expect("create Lean module directory");
    let out = Command::new(lean)
        .current_dir(src_root)
        .env("LEAN_PATH", lean_path)
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&olean)
        .arg(&src)
        .output()
        .expect("invoke pinned lean");
    assert!(
        out.status.success(),
        "failed compiling {}:\n{}{}",
        src.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn compile_with_imports(lean: &Path, module: &str, lib: &Path, compiled: &mut BTreeSet<String>) {
    if compiled.contains(module) {
        return;
    }
    let root = trusted_lean_root();
    let src = root.join(format!("{module}.lean"));
    let text = fs::read_to_string(&src)
        .unwrap_or_else(|e| panic!("cannot read Lean module {}: {e}", src.display()));
    for line in text.lines().map(str::trim) {
        let import = line.strip_prefix("public import ").or_else(|| line.strip_prefix("import "));
        let import = import.and_then(|names| names.split_whitespace().next()).unwrap_or("");
        if import == "Trusted" || import.starts_with("Trusted.") {
            compile_with_imports(lean, &import.replace('.', "/"), lib, compiled);
        }
    }
    compile_module(lean, &root, module, lib, lib);
    compiled.insert(module.to_owned());
}

/// Compiles `modules` and the `Trusted.*` modules that they import, and returns
/// the library directory that holds them.
///
/// Each module is a path below `trusted/lean`, such as `Trusted/MirAst`. All
/// tests in this process share the directory, so a module is compiled at most
/// once.
///
/// # Panics
///
/// Panics if a module is missing or does not compile.
pub fn trusted_lean_lib(lean: &Path, modules: &[&str]) -> PathBuf {
    static SHARED: Mutex<Option<(PathBuf, BTreeSet<String>)>> = Mutex::new(None);
    let mut shared = SHARED.lock().unwrap_or_else(PoisonError::into_inner);
    let (lib, compiled) = shared.get_or_insert_with(|| {
        let dir = tempfile::tempdir().expect("create shared Lean library directory");
        let lib = dir.path().to_path_buf();
        drop_at_exit(dir);
        (lib, BTreeSet::new())
    });
    for module in modules {
        compile_with_imports(lean, module, lib, compiled);
    }
    lib.clone()
}

/// Compiles `Captured.lean` against `Trusted.MirAst` with the pinned Lean, when
/// the trusted Lean sources are present.
///
/// # Panics
///
/// Panics if `captured_lean` does not compile.
pub fn elaborate_captured_lean(captured_lean: &Path) {
    if !trusted_lean_root().join("Trusted/MirAst.lean").is_file() {
        return;
    }
    let lean = default_lean_path().expect("resolve pinned Lean executable");
    let trusted_lib = trusted_lean_lib(&lean, &["Trusted/MirAst"]);
    let out = tempfile::tempdir().expect("create temporary Lean build directory");
    let src_root = captured_lean.parent().expect("Captured.lean parent");
    compile_module(&lean, src_root, "Captured", &trusted_lib, out.path());
}
