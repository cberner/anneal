// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Clean-up for values that all tests in a process share.

use std::{
    any::Any,
    sync::{Mutex, PoisonError},
};

/// Keeps `value` until this process exits, then drops it.
///
/// Rust never drops statics, so a `TempDir` in a static outlives the process.
/// Platforms other than Unix leak `value`.
///
/// # Panics
///
/// Panics if the C library cannot register the exit handler.
pub fn drop_at_exit(value: impl Send + 'static) {
    static VALUES: Mutex<Vec<Box<dyn Any + Send>>> = Mutex::new(Vec::new());
    let mut values = VALUES.lock().unwrap_or_else(PoisonError::into_inner);
    #[cfg(unix)]
    if values.is_empty() {
        extern "C" fn drop_values() {
            VALUES.lock().unwrap_or_else(PoisonError::into_inner).clear();
        }
        // SAFETY: `atexit` only stores the function pointer, which stays valid
        // for the life of the process.
        assert_eq!(unsafe { libc::atexit(drop_values) }, 0, "atexit failed");
    }
    values.push(Box::new(value));
}

#[cfg(all(test, unix))]
mod tests {
    use std::{env, fs, path::PathBuf, process::Command};

    #[test]
    fn values_are_dropped_when_the_process_exits() {
        const DIR: &str = "ANNEAL_TESTKIT_AT_EXIT_DIR";
        struct WriteMarker(PathBuf);
        impl Drop for WriteMarker {
            fn drop(&mut self) {
                fs::write(&self.0, "").unwrap();
            }
        }
        if let Some(dir) = env::var_os(DIR).map(PathBuf::from) {
            super::drop_at_exit(WriteMarker(dir.join("first")));
            super::drop_at_exit(WriteMarker(dir.join("second")));
            assert!(!dir.join("first").exists());
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let status = Command::new(env::current_exe().unwrap())
            .args(["--exact", "at_exit::tests::values_are_dropped_when_the_process_exits"])
            .env(DIR, dir.path())
            .status()
            .unwrap();
        assert!(status.success());
        assert!(dir.path().join("first").exists());
        assert!(dir.path().join("second").exists());
    }
}
