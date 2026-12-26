#!/usr/bin/env bash
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Run inside the fork's anneal-verify container. The harness checks the
# digest of the selected redb sources before passing them to capture.
set -euo pipefail
test -f "${ANNEAL_TEST_REDB:?}/src/lib.rs"
export CARGO_HOME=/scratch/cargo-home CARGO_TARGET_DIR=/scratch/target
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
ANNEAL_SYSROOT="$(rustc --print sysroot)"
export ANNEAL_SYSROOT ANNEAL_LEAN=/opt/anneal-lean/bin/lean
# Match cargo anneal verify. Direct capture also needs the compiler's
# libraries and the system copy of libz.
export LD_LIBRARY_PATH="${ANNEAL_SYSROOT}/lib"
export RUSTFLAGS="-Lnative=${ANNEAL_SYSROOT}/lib"
export ANNEAL_CAPTURE="${CARGO_TARGET_DIR}/debug/anneal-rustc-capture"
cargo_cmd=(
  cargo --locked --offline --config ci/test-profile.toml
  --config 'source.crates-io.replace-with="vendored-sources"'
  --config 'source.vendored-sources.directory="/opt/anneal-cargo-vendor"'
)
"${cargo_cmd[@]}" build -p anneal-rustc-capture --bin anneal-rustc-capture

# One test process shares the compiled Lean imports. Limit parallelism
# because the largest proof modules each have a 5 GiB memory budget.
suite=("${cargo_cmd[@]}" test -p cargo-anneal-tests --no-default-features
       --test profile_v2_e2e -- --ignored pinned_redb_)
"${suite[@]}" --list > /scratch/pinned-redb-tests
cat /scratch/pinned-redb-tests
if [[ "$(grep -c ': test$' /scratch/pinned-redb-tests)" != 23 ]]; then
  echo "Expected 23 pinned redb tests" >&2
  exit 1
fi
"${suite[@]}" --test-threads=2
