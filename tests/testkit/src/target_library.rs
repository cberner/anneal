// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! What a test can use for a target other than the host.
//!
//! CI installs the standard library of the targets in [`CI_TARGETS`]. For any
//! other target, a test uses `no_std` crates with the sysroot that
//! [`no_std_sysroot`] returns. If a part of the test needs `std`,
//! [`skips_without_std`] tells whether to leave it out.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::{Mutex, PoisonError},
};

use crate::{at_exit::drop_at_exit, core_sysroot::sysroot_with_core};

/// The targets, besides the host, whose standard library the CI image has.
/// `ci/docker/anneal-verify.Dockerfile` installs exactly these. A test for one
/// of them fails without its library.
pub const CI_TARGETS: &[&str] = &[
    "aarch64-unknown-linux-gnu",
    "riscv64gc-unknown-linux-gnu",
    "x86_64-apple-darwin",
    "aarch64-unknown-none-softfloat",
    "armv7-unknown-linux-gnueabihf",
    "i686-unknown-linux-gnu",
];

/// The sysroot for a `no_std` crate that is compiled for `target`.
///
/// This is `sysroot` for the host and for the targets in [`CI_TARGETS`]. For
/// any other target it is the one that [`sysroot_with_core`] builds, also where
/// a library is installed, so that a test does the same on every machine. A
/// process builds it once and removes it on exit.
///
/// # Panics
///
/// Panics if [`sysroot_with_core`] does.
pub fn no_std_sysroot(sysroot: &Path, target: &str) -> PathBuf {
    static BUILT: Mutex<BTreeMap<(PathBuf, String), PathBuf>> = Mutex::new(BTreeMap::new());
    if target == "x86_64-unknown-linux-gnu" || CI_TARGETS.contains(&target) {
        return sysroot.to_owned();
    }
    let mut built = BUILT.lock().unwrap_or_else(PoisonError::into_inner);
    let build = || {
        let new = sysroot_with_core(sysroot, target);
        let path = new.path().to_owned();
        drop_at_exit(new);
        path
    };
    built.entry((sysroot.to_owned(), target.to_owned())).or_insert_with(build).clone()
}

/// Whether a test leaves out `part`, which needs `std` for `target`, because
/// `sysroot` has no library for it. This then says so on standard error. It
/// never holds for a target in [`CI_TARGETS`].
pub fn skips_without_std(sysroot: &Path, target: &str, part: &str) -> bool {
    let library = sysroot.join("lib/rustlib").join(target).join("lib");
    let skips = !CI_TARGETS.contains(&target) && !library.is_dir();
    if skips {
        eprintln!("skipped {part} for {target}: no standard library at {}", library.display());
    }
    skips
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn ci_targets_are_those_that_the_ci_image_installs() {
        let image =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../ci/docker/anneal-verify.Dockerfile");
        let image = fs::read_to_string(image).unwrap();
        let command = "rustup target add --toolchain \"${CAPTURE_NIGHTLY}\"";
        let [_, installed] = image.split(command).collect::<Vec<_>>()[..] else {
            panic!("the image must install the targets with one `{command}`");
        };
        let (installed, _) = installed.split_once(';').unwrap();
        let targets: Vec<_> = installed.split_whitespace().filter(|word| *word != "\\").collect();
        assert_eq!(targets, CI_TARGETS);
    }

    #[test]
    fn only_a_part_for_an_uninstalled_target_is_skipped() {
        let sysroot = tempfile::tempdir().unwrap();
        let other = "x86_64-unknown-linux-musl";
        for target in CI_TARGETS {
            assert!(!skips_without_std(sysroot.path(), target, "a part"));
        }
        assert!(skips_without_std(sysroot.path(), other, "a part"));
        fs::create_dir_all(sysroot.path().join("lib/rustlib").join(other).join("lib")).unwrap();
        assert!(!skips_without_std(sysroot.path(), other, "a part"));
    }

    #[test]
    fn a_target_of_ci_uses_the_given_sysroot() {
        // This would panic if it built anything.
        for target in CI_TARGETS {
            assert_eq!(no_std_sysroot(Path::new("/nowhere"), target), Path::new("/nowhere"));
        }
    }
}
