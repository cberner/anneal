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
if [[ -z "${ANNEAL_CI_SHARD:-}" ]]; then
  "${suite[@]}" --test-threads=2
  exit
fi

# `ANNEAL_CI_SHARD=<i>/<n>` runs one of `n` parts of the tests. The parts
# take about equally long by these durations, in seconds on a 4-vCPU GitHub
# runner with two tests at a time. A test that is not listed counts as 100.
python3 -I -B - "${ANNEAL_CI_SHARD}" /scratch/pinned-redb-tests \
  > /scratch/pinned-redb-shard <<'PY'
import re
import sys

SECONDS = {
    "captures_pinned_redb_branch_accessors": 155,
    "captures_pinned_redb_leaf_accessors": 5,
    "captures_pinned_redb_page_builders": 251,
    "captures_pinned_redb_retained_bytes": 101,
    "checks_pinned_redb_builder_sizes": 32,
    "checks_pinned_redb_byte_separator": 24,
    "checks_pinned_redb_child_updates": 11,
    "checks_pinned_redb_entry_queries": 85,
    "checks_pinned_redb_insertion_space": 125,
    "checks_pinned_redb_leaf_count": 8,
    "checks_pinned_redb_leaf_planner": 139,
    "checks_pinned_redb_leaf_search": 267,
    "matches_pinned_redb_delete_plan_source": 1,
    "verifies_pinned_redb_branch_occupancy": 275,
    "verifies_pinned_redb_compare": 95,
    "verifies_pinned_redb_cursor_bounds": 92,
    "verifies_pinned_redb_deleted_pairs": 101,
    "verifies_pinned_redb_header": 138,
    "verifies_pinned_redb_key": 107,
    "verifies_pinned_redb_leaf_new": 98,
    "verifies_pinned_redb_leaf_occupancy": 127,
    "verifies_pinned_redb_page_number": 133,
    "verifies_pinned_redb_slice": 88,
}

match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", sys.argv[1])
if not match or int(match[1]) > int(match[2]):
    sys.exit(f"invalid shard: {sys.argv[1]!r}")
index, total = int(match[1]), int(match[2])
with open(sys.argv[2], encoding="utf-8") as listing:
    tests = sorted(line.removesuffix(": test\n") for line in listing
                   if line.endswith(": test\n"))
# The longest test first, each to the part with the least work so far.
load = [0] * total
parts: list[list[str]] = [[] for _ in range(total)]
for test in sorted(tests, key=lambda t: (-SECONDS.get(t, 100), t)):
    part = load.index(min(load))
    load[part] += SECONDS.get(test, 100)
    parts[part].append(test)
print("\n".join(sorted(parts[index - 1])))
PY
mapfile -t shard < /scratch/pinned-redb-shard
echo "Shard ${ANNEAL_CI_SHARD} runs ${#shard[@]} of the tests:"
printf '  %s\n' "${shard[@]}"
if [[ "${#shard[@]}" -eq 0 || -z "${shard[0]}" ]]; then
  echo "Shard ${ANNEAL_CI_SHARD} has no tests" >&2
  exit 1
fi
"${cargo_cmd[@]}" test -p cargo-anneal-tests --no-default-features \
  --test profile_v2_e2e -- --ignored --exact "${shard[@]}" --test-threads=2
