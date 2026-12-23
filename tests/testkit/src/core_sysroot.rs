// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core` for targets whose standard library is not installed.

use std::{
    fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::Command,
};

use tempfile::TempDir;

fn library_dir(sysroot: &Path, target: &str) -> PathBuf {
    sysroot.join("lib/rustlib").join(target).join("lib")
}

/// Compiles the library `name` for `target` into the target's directory of
/// `sysroot`, with the compiler and the libraries of `sysroot`.
fn compile_library(sysroot: &Path, target: &str, name: &str, source: &Path) {
    let output = Command::new(sysroot.join("bin/rustc"))
        .env_clear()
        .current_dir(sysroot)
        .args(["--edition=2024", "--crate-type=rlib", "--crate-name", name, "--target", target])
        .args(["--emit=metadata", "-Zalways-encode-mir", "-Copt-level=3"])
        .arg("--sysroot")
        .arg(sysroot)
        .arg("--out-dir")
        .arg(library_dir(sysroot, target))
        .arg(source)
        .output()
        .expect("start the compiler of the sysroot");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "cannot compile `{name}` for {target}:\n{stderr}");
}

/// Returns a temporary sysroot whose library for `target` is a `core` that the
/// compiler of `sysroot` compiled from the library source of `sysroot`.
///
/// Everything else in the new sysroot is a link into `sysroot`, the compiler
/// included. It has neither `alloc` nor `std` for `target`, so only
/// `#![no_std]` crates compile with it. This function downloads nothing and
/// writes only to the directory that it returns.
///
/// The flags make the metadata of `core` contain the MIR that capture reads:
///
/// - `--emit=metadata` generates no code, and rustc then leaves the MIR of
///   functions out of the metadata unless `-Zalways-encode-mir` is given.
/// - `-Copt-level=3` is the level of the distributed library. The metadata has
///   the MIR after optimization, and capture supports some functions of `core`,
///   such as `u16::try_from`, only in the form that this level gives them.
///
/// # Panics
///
/// Panics if `sysroot` has no library source, which is the `rust-src`
/// component, or if `core` does not compile for `target`.
pub fn sysroot_with_core(sysroot: &Path, target: &str) -> TempDir {
    let source = sysroot.join("lib/rustlib/src/rust/library/core/src/lib.rs");
    assert!(source.is_file(), "no `rust-src` component in the sysroot: {}", source.display());

    let new = tempfile::tempdir().expect("create the directory of the sysroot");
    fs::create_dir_all(library_dir(new.path(), target)).expect("create the library directory");
    for (dir, own) in [("", "lib"), ("lib", "rustlib"), ("lib/rustlib", target)] {
        for entry in fs::read_dir(sysroot.join(dir)).expect("read the sysroot") {
            let entry = entry.expect("read the sysroot");
            if entry.file_name() != own {
                symlink(entry.path(), new.path().join(dir).join(entry.file_name()))
                    .expect("link to the sysroot");
            }
        }
    }
    compile_library(new.path(), target, "core", &source);

    // A `#![no_std]` crate also loads `compiler_builtins`, which has the
    // functions that generated code calls. Metadata needs none of them.
    let builtins = new.path().join("compiler_builtins.rs");
    let text = "#![feature(compiler_builtins)]\n#![compiler_builtins]\n#![no_std]\n";
    fs::write(&builtins, text).expect("write the source of `compiler_builtins`");
    compile_library(new.path(), target, "compiler_builtins", &builtins);
    new
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::default_rust_sysroot;

    /// A target that rustc knows and rustup has no library for.
    const TARGET: &str = "aarch64_be-unknown-linux-gnu";

    #[test]
    fn no_std_crate_compiles_with_the_core_of_its_target() {
        let sysroot = sysroot_with_core(&default_rust_sysroot().unwrap(), TARGET);
        let source = sysroot.path().join("user.rs");
        // The assertions run functions of `core` in the target's byte order.
        let text = "#![no_std]\n\
            const _: () = assert!(size_of::<usize>() == 8);\n\
            const _: () = assert!(u16::from_ne_bytes([1, 2]) == 0x0102);\n";
        fs::write(&source, text).unwrap();
        compile_library(sysroot.path(), TARGET, "user", &source);
    }

    #[test]
    #[should_panic(expected = "no `rust-src` component in the sysroot")]
    fn missing_library_source_fails() {
        sysroot_with_core(tempfile::tempdir().unwrap().path(), TARGET);
    }

    #[test]
    #[should_panic(expected = "cannot compile `core` for aarch64_be-unknown-linux-gnu")]
    fn core_that_does_not_compile_fails() {
        let sysroot = tempfile::tempdir().unwrap();
        symlink(default_rust_sysroot().unwrap().join("bin"), sysroot.path().join("bin")).unwrap();
        let source = sysroot.path().join("lib/rustlib/src/rust/library/core/src");
        fs::create_dir_all(&source).unwrap();
        fs::write(source.join("lib.rs"), "not Rust").unwrap();
        sysroot_with_core(sysroot.path(), TARGET);
    }
}
