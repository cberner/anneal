#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `ws-test` driver: nextest shard runner that splits by test duration and excludes the exact 5 heavy selectors."""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor

sys.path[:0] = [str(d) for d in pathlib.Path(__file__).resolve().parents[:2]]
import _bundle_stage  # noqa: E402
import _common  # noqa: E402
import anneal_ci_lib  # noqa: E402

# This profile in `.config/nextest.toml` gives each test one slot.
NEXTEST_PROFILE = "ws-test"

# Keep the tests that share an expensive Lean cache on one shard. The XXH3
# example builds each machine's theory in a fresh directory.
ONE_SHARD_PACKAGE = "anneal-itree-diff"

HEAVY_SELECTORS: tuple[str, ...] = (
    "package(anneal-differential-tests)",
    "binary(boundary_audit) & test(/pass2_module_isolation::correspondence/)",
    "test(/sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache/)",
    "binary(batch_verify)",
    "binary(kernel_physics)",
)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run sharded workspace nextest archive tests.")
    ap.add_argument(
        "--shard",
        default=None,
        help="Partition shard `<i/n>` (defaults to `ANNEAL_CI_SHARD` or `1/4`).",
    )
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=_common.CANONICAL_BUNDLE_DIR)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--archive", type=pathlib.Path, default=None)
    ap.add_argument("--archive-sha256", default=None)
    ap.add_argument("--target-dir", type=pathlib.Path, default=_common.CANONICAL_TARGET_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/ws-test"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--zerocopy-root", type=pathlib.Path, default=pathlib.Path("/opt/zerocopy-dogfood/zerocopy"))
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def resolve_shard(args: argparse.Namespace) -> str:
    return args.shard or os.environ.get("ANNEAL_CI_SHARD") or "1/4"


def resolve_archive(args: argparse.Namespace) -> pathlib.Path:
    return args.archive or (args.bundle_dir / "anneal-ws-nextest-archive-v1/ws-nextest-archive.tar.zst")


def exclude_heavy_filter_expr() -> str:
    return " & ".join(f"not ({sel})" for sel in HEAVY_SELECTORS)


def archive_args(args: argparse.Namespace) -> list[str]:
    """Nextest arguments that unpack the archive and use its test binaries."""
    return [
        "--archive-file", str(resolve_archive(args)),
        "--workspace-remap", str(args.work_dir),
        "--extract-to", str(args.target_dir.parent),
        "--extract-overwrite",
    ]


def unpacked_archive_args(args: argparse.Namespace) -> list[str]:
    """Nextest arguments that use the test binaries of an unpacked archive.

    These serve only to list tests. A run would put the library directory of the
    image's Rust toolchain before that of the staged one.
    """
    return [
        "--binaries-metadata", str(args.target_dir / "nextest/binaries-metadata.json"),
        "--cargo-metadata", str(args.target_dir / "nextest/cargo-metadata.json"),
        "--target-dir-remap", str(args.target_dir),
        "--workspace-remap", str(args.work_dir),
    ]


def filter_args(filters: Sequence[str]) -> list[str]:
    return [arg for expr in filters for arg in ("-E", expr)]


def list_tests(args: argparse.Namespace, source: Sequence[str], filters: Sequence[str]) -> list[tuple[str, str]]:
    """Return the sorted `(binary_id, test_name)` pairs that `filters` select."""
    # Some test binaries need `librustc_driver` even to list their tests.
    env = {**os.environ, "LD_LIBRARY_PATH": f"{_common.detect_rust_sysroot()}/lib"}
    cmd = ["cargo", "nextest", "list", *source, *filter_args(filters), "--message-format", "json"]
    proc = subprocess.run(cmd, cwd=args.work_dir, env=env, stdout=subprocess.PIPE, check=True)
    return anneal_ci_lib.extract_matched_nextest_tests(json.loads(proc.stdout))


def priorities_path(args: argparse.Namespace) -> pathlib.Path:
    return args.scratch_dir / "nextest-priorities.toml"


def priority_config(tests: Sequence[tuple[str, str]]) -> str:
    """Return a nextest configuration that starts the 100 longest `tests` first."""
    longest = sorted(tests, key=lambda test: anneal_ci_lib.ws_test_weight(*test), reverse=True)[:100]
    return "\n".join(
        f"[[profile.{NEXTEST_PROFILE}.overrides]]\nfilter = {json.dumps(expr, ensure_ascii=False)}\npriority = {100 - rank}\n"
        for rank, test in enumerate(longest)
        for expr in anneal_ci_lib.format_nextest_filter_chunks([test])
    )


def prepare_shard(args: argparse.Namespace) -> list[str]:
    """Write the priorities for this shard's tests and return nextest filters that select them.

    Each shard lists all tests of this check and splits them in the same way, so
    together the shards run every test once. Only the listing of its own tests
    applies the run's default filter, so that filter cannot drop a test unseen.
    """
    index, total = anneal_ci_lib.parse_shard_spec(resolve_shard(args))
    tests = list_tests(args, [*archive_args(args), "--ignore-default-filter"], [exclude_heavy_filter_expr()])
    shard = anneal_ci_lib.partition_ws_tests(
        tests, num_shards=total, threads_fn=lambda _binary, _test: 1, longest_first=True,
        one_shard_fn=lambda binary, _test: (
            binary.split("::")[0] == ONE_SHARD_PACKAGE
            and binary != f"{ONE_SHARD_PACKAGE}::example/xxh3"
        ),
    )[index - 1]
    filters = anneal_ci_lib.format_nextest_filter_chunks(shard)
    if list_tests(args, [*unpacked_archive_args(args), "--profile", NEXTEST_PROFILE], filters) != shard:
        raise RuntimeError(f"nextest does not select exactly the {len(shard)} tests of shard {index}/{total}")
    junit = _common.nextest_junit_config(args.scratch_dir / "nextest-store", NEXTEST_PROFILE)  # The run prints no test that passes.
    priorities_path(args).write_text(junit + priority_config(shard), encoding="utf-8")
    print(f"[ws-test] shard {index}/{total} runs {len(shard)} of {len(tests)} tests", file=sys.stderr, flush=True)
    return filters


def build_steps(
    args: argparse.Namespace, filters: Sequence[str],
) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    cmd = [
        "cargo", "nextest", "run",
        "--profile", NEXTEST_PROFILE,
        "--tool-config-file", f"anneal-ci:{priorities_path(args)}",
        *archive_args(args),
        *filter_args(filters),
        "--no-fail-fast",
    ]
    env = _bundle_stage.staged_bundle_env(
        args.scratch_dir,
        args.target_dir,
        zerocopy_root=args.zerocopy_root,
    )
    return [(f"nextest-shard-{resolve_shard(args)}", cmd, args.work_dir, env)]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    # A dry run does not unpack the archive, so it shows the filter that all
    # shards share.
    filters = [exclude_heavy_filter_expr()]
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home", args.target_dir.parent):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
        _common.verify_regular_file(resolve_archive(args), expected_sha256=args.archive_sha256)
        with ThreadPoolExecutor(max_workers=1) as pool:
            pending_filters = pool.submit(prepare_shard, args)
            _bundle_stage.stage_omnibus_install_root(
                args.work_dir, args.bundle_dir, args.scratch_dir, lean_bin=args.lean_bin, with_miri=True,
            )
            filters = pending_filters.result()
    return _common.run_steps(
        "ws-test",
        build_steps(args, filters),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
        shard=resolve_shard(args),
    )


if __name__ == "__main__":
    raise SystemExit(main())
