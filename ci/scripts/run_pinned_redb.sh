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
# because the split test checks two complete writers in the kernel.
# The test harness runs those reductions separately from the other
# standalone MIR proofs.
suite=("${cargo_cmd[@]}" test -p cargo-anneal-tests --no-default-features
       --test profile_v2_e2e -- --ignored pinned_redb_)
"${suite[@]}" --list > /scratch/pinned-redb-tests
cat /scratch/pinned-redb-tests
if [[ "$(grep -c ': test$' /scratch/pinned-redb-tests)" != 33 ]]; then
  echo "Expected 33 pinned redb tests" >&2
  exit 1
fi
if [[ -z "${ANNEAL_CI_SHARD:-}" ]]; then
  "${suite[@]}" --show-output --test-threads=2
  exit
fi

# `ANNEAL_CI_SHARD=<i>/<n>` runs one of `n` parts of the tests. The first
# test of a kind (`captures`, `checks`, `verifies`) in a process takes about
# two minutes longer than the next ones, so a part holds whole kinds where it
# can. The durations are in seconds on a 4-vCPU GitHub runner with two tests
# at a time, all in one process. The initial estimates for the lease,
# split, transaction, separator, mutator and ordered API tests come from
# local runs.
# Unlisted tests count as 100.
python3 -I -B - "${ANNEAL_CI_SHARD}" /scratch/pinned-redb-tests \
  > /scratch/pinned-redb-shard <<'PY'
import re
import sys

SECONDS = {
    "captures_pinned_redb_branch_accessors": 155,
    "captures_pinned_redb_leaf_accessors": 5,
    "captures_pinned_redb_mutator": 556,
    "captures_pinned_redb_page_builders": 251,
    "captures_pinned_redb_retained_bytes": 101,
    "checks_pinned_redb_builder_leases": 120,
    "checks_pinned_redb_builder_sizes": 32,
    "checks_pinned_redb_builder_splits": 165,
    "checks_pinned_redb_byte_separator": 245,
    "checks_pinned_redb_child_updates": 11,
    "checks_pinned_redb_entry_queries": 85,
    "checks_pinned_redb_insertion_space": 125,
    "checks_pinned_redb_leaf_count": 8,
    "checks_pinned_redb_leaf_planner": 139,
    "checks_pinned_redb_leaf_search": 267,
    "checks_pinned_redb_entry_ring": 125,
    "checks_pinned_redb_transaction_loans": 110,
    "matches_pinned_redb_delete_plan_source": 1,
    "verifies_pinned_redb_branch_occupancy": 275,
    "verifies_pinned_redb_compare": 95,
    "verifies_pinned_redb_cursor_bounds": 92,
    "verifies_pinned_redb_deleted_pairs": 101,
    "verifies_pinned_redb_header": 138,
    "verifies_pinned_redb_key": 107,
    "verifies_pinned_redb_leaf_new": 98,
    "verifies_pinned_redb_leaf_occupancy": 127,
    "verifies_pinned_redb_mutator": 1120,
    "verifies_pinned_redb_page_number": 133,
    "verifies_pinned_redb_point": 480,
    "verifies_pinned_redb_range": 1220,
    "verifies_pinned_redb_relocate": 800,
    "verifies_pinned_redb_slice": 88,
    "verifies_pinned_redb_update": 1700,
}

match = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", sys.argv[1])
if not match or int(match[1]) > int(match[2]):
    sys.exit(f"invalid shard: {sys.argv[1]!r}")
index, total = int(match[1]), int(match[2])
with open(sys.argv[2], encoding="utf-8") as listing:
    tests = sorted(line.removesuffix(": test\n") for line in listing
                   if line.endswith(": test\n"))


def seconds(group: list[str]) -> int:
    return sum(SECONDS.get(test, 100) for test in group)


def halves(group: list[str]) -> list[list[str]]:
    """Split `group` in two: the longest test first, each to the lighter half."""
    out: list[list[str]] = [[], []]
    for test in sorted(group, key=lambda t: (-SECONDS.get(t, 100), t)):
        min(out, key=seconds).append(test)
    return out


by_kind: dict[str, list[str]] = {}
for test in tests:
    by_kind.setdefault(test.split("_")[0], []).append(test)
groups = sorted(by_kind.values(), key=lambda g: (seconds(g), g))
# A kind that takes little time joins the next one, then the lightest groups
# merge and the heaviest group splits until there are `total` groups.
while len(groups) > 1 and (
        len(groups) > total or 4 * total * seconds(groups[0]) < seconds(tests)):
    groups = sorted([groups[0] + groups[1], *groups[2:]],
                    key=lambda g: (seconds(g), g))
while len(groups) < total:
    # A single long proof can outweigh every group that can still split.
    heaviest = next((g for g in reversed(groups) if len(g) > 1), None)
    if heaviest is None:
        break
    groups.remove(heaviest)
    groups = sorted([*groups, *halves(heaviest)], key=lambda g: (seconds(g), g))
if index <= len(groups):
    print("\n".join(sorted(groups[index - 1])))
PY
mapfile -t shard < /scratch/pinned-redb-shard
echo "Shard ${ANNEAL_CI_SHARD} runs ${#shard[@]} of the tests:"
printf '  %s\n' "${shard[@]}"
if [[ "${#shard[@]}" -eq 0 || -z "${shard[0]}" ]]; then
  echo "Shard ${ANNEAL_CI_SHARD} has no tests" >&2
  exit 1
fi
"${cargo_cmd[@]}" test -p cargo-anneal-tests --no-default-features \
  --test profile_v2_e2e -- --ignored --exact "${shard[@]}" --show-output --test-threads=2
