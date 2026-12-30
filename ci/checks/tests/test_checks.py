#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for all `anneal-ci` check drivers and `vendor_crates_blob.py` (clean-room & `ci/` overlay)."""

from __future__ import annotations

import copy
import json
import os
import pathlib
import re
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

CHECKS_DIR = pathlib.Path(__file__).resolve().parents[1]
PARENT_ROOT = CHECKS_DIR.parent
REPO_ROOT = PARENT_ROOT.parent if PARENT_ROOT.name == "ci" else PARENT_ROOT
VENDOR_SCRIPT_DIR = next(
    (
        cand
        for cand in (REPO_ROOT / "envs", REPO_ROOT / "ci/docker", PARENT_ROOT / "docker")
        if (cand / "vendor_crates_blob.py").is_file()
    ),
    REPO_ROOT / "envs",
)
sys.path.insert(0, str(CHECKS_DIR))
sys.path.insert(0, str(VENDOR_SCRIPT_DIR))

import _bundle_stage  # noqa: E402
import _common  # noqa: E402
import _lint_helpers  # noqa: E402
import _olean_builder  # noqa: E402
import audit  # noqa: E402
import dogfood  # noqa: E402
import guard_mutation  # noqa: E402
import installed_smoke  # noqa: E402
import lint_and_tools  # noqa: E402
import nix_flake_eval  # noqa: E402
import platform_arm64  # noqa: E402
import preflight  # noqa: E402
import vendor_crates_blob  # noqa: E402
import ws_build  # noqa: E402
import ws_heavy  # noqa: E402
import ws_meta_and_ring0  # noqa: E402
import ws_test  # noqa: E402

REQUIRED_RUNTIME_VARS = (
    "ANNEAL_TEST_INSTALL_ROOT",
    "ANNEAL_LEAN",
    "ANNEAL_CAPTURE",
    "ANNEAL_SYSROOT",
    "ANNEAL_TEST_RUST_SYSROOT",
    "RUSTC",
    "RUSTDOC",
    "LD_LIBRARY_PATH",
    "RUSTFLAGS",
    "XDG_CACHE_HOME",
)


class TestCommonAndInvariants(unittest.TestCase):
    def test_all_check_drivers_under_200_loc(self) -> None:
        drivers = sorted(CHECKS_DIR.glob("*.py"))
        self.assertGreaterEqual(len(drivers), 13)
        expected_entry_drivers = {
            "preflight.py", "lint_and_tools.py", "ws_meta_and_ring0.py", "ws_build.py",
            "ws_test.py", "ws_heavy.py", "audit.py", "guard_mutation.py",
            "dogfood.py", "installed_smoke.py", "platform_arm64.py", "nix_flake_eval.py",
        }
        self.assertTrue(expected_entry_drivers.issubset({p.name for p in drivers}))
        for path in drivers:
            lines = path.read_text(encoding="utf-8").splitlines()
            self.assertLess(len(lines), 200, f"{path.name} has {len(lines)} lines (must be < 200)")

    def test_tiered_lean_worker_scaling(self) -> None:
        p_edge_lo = _common.compute_lean_workers(16_384, 8)
        self.assertEqual(p_edge_lo["pass1_workers"], 4)
        self.assertEqual(p_edge_lo["pass1_mem_mib"], 2048)
        self.assertEqual(p_edge_lo["pass2_workers"], 3)
        self.assertEqual(p_edge_lo["pass2_mem_mib"], 4096)

        p_small_cpu = _common.compute_lean_workers(16_384, 2)
        self.assertEqual(p_small_cpu["pass1_workers"], 2)
        self.assertEqual(p_small_cpu["pass2_workers"], 2)

        p_edge_hi = _common.compute_lean_workers(16_385, 16)
        self.assertEqual(p_edge_hi["pass1_workers"], 5)
        self.assertEqual(p_edge_hi["pass2_workers"], 2)

        p_16c = _common.compute_lean_workers(65_536, 16)
        self.assertEqual(p_16c["pass1_workers"], 16)
        self.assertEqual(p_16c["pass2_workers"], 10)

        p_32c = _common.compute_lean_workers(131_072, 32)
        self.assertEqual(p_32c["pass1_workers"], 32)
        self.assertEqual(p_32c["pass2_workers"], 20)

    def test_tail_lines_and_repro_format(self) -> None:
        big = "\n".join(f"line-{i}" for i in range(150))
        tailed = _common.tail_lines(big, 80).splitlines()
        self.assertEqual(len(tailed), 80)
        self.assertEqual(tailed[0], "line-70")
        self.assertEqual(tailed[-1], "line-149")
        self.assertEqual(_common.format_local_repro("audit-pass1"), "./ci/anneal-ci local audit-pass1")
        self.assertEqual(
            _common.format_local_repro("ws-test", "2/4"),
            "./ci/anneal-ci local ws-test --shard 2/4",
        )

    def test_verify_regular_file_rejects_symlinks_and_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            f = root / "real.bin"
            f.write_bytes(b"anneal-cleanroom")
            digest = _common.verify_regular_file(f)
            self.assertEqual(len(digest), 64)
            self.assertEqual(_common.verify_regular_file(f, digest), digest)
            with self.assertRaises(ValueError):
                _common.verify_regular_file(f, "0" * 64)
            link = root / "sym.bin"
            link.symlink_to(f)
            with self.assertRaises(OSError):
                _common.verify_regular_file(link)
            subdir = root / "dir"
            subdir.mkdir()
            with self.assertRaises(ValueError):
                _common.verify_regular_file(subdir)

    def test_emit_summary_and_meta(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            summary, meta = root / "summary.md", root / "meta.json"
            old = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary)
            try:
                _common.emit_step_summary("ws-test", False, 12.3, tail="boom\nline2", shard="1/4")
                _common.emit_check_meta(meta, {"check_id": "ws-test", "status": "failed"})
            finally:
                if old is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old
            txt = summary.read_text(encoding="utf-8")
            self.assertIn("./ci/anneal-ci local ws-test --shard 1/4", txt)
            self.assertIn("boom", txt)
            self.assertEqual(json.loads(meta.read_text(encoding="utf-8"))["status"], "failed")


class TestDriverWiring(unittest.TestCase):
    def test_audit_explicit_stable_and_real_cli_flags(self) -> None:
        args1 = audit.parse_args(["--pass", "1", "--mem-mib", "131072", "--nproc", "32"])
        steps1 = audit.build_steps(args1)
        self.assertEqual([s[0] for s in steps1], ["build-anneal-audit-stable", "run-audit-pass1", "run-audit-cargo-boundary"])
        build_cmd, build_env = steps1[0][1], steps1[0][3]
        assert build_env is not None
        self.assertEqual(build_cmd[0], "/opt/anneal-rust-stable/bin/cargo")
        self.assertEqual(build_env["RUSTUP_HOME"], "/opt/anneal-rust-stable-rustup")
        self.assertEqual(build_env["CARGO"], "/opt/anneal-rust-stable/bin/cargo")
        self.assertEqual(build_env["RUSTC"], "/opt/anneal-rust-stable/bin/rustc")
        self.assertEqual(build_env["ANNEAL_COMPILE_WORKERS"], "16")
        self.assertIn("--no-olean-cache", steps1[1][1])
        self.assertIn("--pass1-scope", steps1[1][1])
        self.assertIn("--lean", steps1[1][1])
        self.assertIn("--anneal-root", steps1[1][1])
        self.assertNotIn("--pass", steps1[1][1])
        self.assertIn("--cargo-boundary-only", steps1[2][1])

        args1_sh2 = audit.parse_args(["--pass", "1", "--shard", "2/4", "--mem-mib", "16384", "--nproc", "4"])
        steps1_sh2 = audit.build_steps(args1_sh2)
        self.assertEqual([s[0] for s in steps1_sh2], ["build-anneal-audit-stable", "run-audit-pass1"])
        self.assertIn("--pass1-theory-shard", steps1_sh2[1][1])
        self.assertIn("2/4", steps1_sh2[1][1])

        args2 = audit.parse_args(["--pass", "2", "--mem-mib", "65536", "--nproc", "16", "--miri-cache-dir", "/scratch/miri"])
        steps2 = audit.build_steps(args2)
        self.assertEqual([s[0] for s in steps2], ["build-anneal-audit-stable", "run-audit-pass2", "run-pass2-canaries"])
        # The two parts together run every step once.
        parts = [
            audit.build_steps(audit.parse_args(["--pass", "2", "--pass2-part", part, "--mem-mib", "65536", "--nproc", "16", "--miri-cache-dir", "/scratch/miri"]))
            for part in ("audit", "canaries")
        ]
        self.assertEqual(parts[0] + parts[1], steps2)
        self.assertEqual([s[0] for s in parts[1]], ["run-pass2-canaries"])
        self.assertEqual(steps2[1][3]["ANNEAL_COMPILE_WORKERS"], "10")
        self.assertIn("--correspondence-only", steps2[1][1])
        self.assertIn("--require-correspondence", steps2[1][1])
        self.assertIn("--miri-cache-dir", steps2[1][1])
        self.assertTrue(any("check_pass2_canaries.py" in a for a in steps2[2][1]))
        self.assertIn("--jobs", steps2[2][1])
        self.assertEqual(steps2[2][1][steps2[2][1].index("--jobs") + 1], "10")

        args2_64 = audit.parse_args(["--pass", "2", "--mem-mib", "262144", "--nproc", "64"])
        steps2_64 = audit.build_steps(args2_64)
        self.assertEqual(steps2_64[1][3]["ANNEAL_COMPILE_WORKERS"], "12")
        self.assertEqual(steps2_64[2][1][steps2_64[2][1].index("--jobs") + 1], "12")

    def test_ws_build_sub_sandboxes_and_direct_lean_merkle_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            work, scratch = root / "work", root / "scratch"
            (work / "trusted/rustc-capture/src").mkdir(parents=True)
            (work / "Cargo.toml").write_text("[workspace]\nmembers=[]\n", encoding="utf-8")
            (work / "Cargo.lock").write_text("version = 4\n", encoding="utf-8")
            (work / "trusted/rustc-capture/Cargo.toml").write_text('[package]\nname="anneal-rustc-capture"\nversion="0.1.0"\n', encoding="utf-8")
            (work / "trusted/rustc-capture/src/main.rs").write_text("fn main() {}\n", encoding="utf-8")

            stage = scratch / "stage-rustc-capture"
            manifest = ws_build.stage_standalone_rustc_capture(work, stage)
            self.assertTrue(manifest.is_file())
            self.assertTrue((stage / "trusted/rustc-capture/Cargo.lock").is_file())
            self.assertFalse((stage / "Cargo.toml").exists())

            args_cap = ws_build.parse_args(["--sub-sandbox", "anneal-rustc-capture-v1", "--scratch-dir", str(scratch), "--sysroot", "/opt/sysroot"])
            cap_steps = ws_build.build_capture_steps(args_cap, scratch / "out/capture")
            self.assertIn("--offline", cap_steps[0][1])
            self.assertNotIn("--locked", cap_steps[0][1])
            self.assertIn("checksum-freshness", cap_steps[0][1])
            self.assertEqual(cap_steps[0][3]["RUSTFLAGS"], "-Lnative=/opt/sysroot/lib")
            self.assertEqual(cap_steps[0][3]["CARGO_INCREMENTAL"], "0")
            self.assertIn("--add-needed libz.so.1", cap_steps[1][1][-1])

            args_nxt = ws_build.parse_args(["--sub-sandbox", "anneal-ws-nextest-archive-v1"])
            nxt_steps = ws_build.build_nextest_steps(args_nxt, scratch / "out/nextest")
            self.assertEqual(nxt_steps[0][0], "verify-lean-disabled")
            self.assertIn("ws-nextest-archive.tar.zst", " ".join(nxt_steps[1][1]))
            self.assertIn("checksum-freshness", nxt_steps[1][1])
            self.assertEqual(nxt_steps[1][3]["CARGO_INCREMENTAL"], "0")
            self.assertIn("checksum-freshness", nxt_steps[2][1])
            self.assertIn("anneal-differential-tests", nxt_steps[2][1])
            self.assertIn("anneal-diff", nxt_steps[2][1])
            self.assertIn("cargo-anneal", nxt_steps[2][1])
            self.assertEqual(nxt_steps[3][0], "export-nextest-binaries")
            args_nxt = ws_build.parse_args(["--sub-sandbox", "anneal-ws-nextest-archive-v1", "--no-standalone-binaries"])
            self.assertEqual(ws_build.build_nextest_steps(args_nxt, scratch / "out/nextest"), nxt_steps[:2])

            args_ol = ws_build.parse_args(["--sub-sandbox", "anneal-bundled-oleans-v1", "--base-cache-dir", "/scratch/base-ro"])
            ol_steps = ws_build.build_oleans_steps(args_ol, scratch / "out/oleans")
            self.assertNotIn("lake", ol_steps[0][1][0])
            self.assertTrue(any("_olean_builder.py" in a for a in ol_steps[0][1]))

            # End-to-end test of direct-lean Merkle builder + base-cache reuse
            # with stub `lean`.
            (work / "trusted/lean/Trusted").mkdir(parents=True)
            (work / "trusted/audit").mkdir(parents=True)
            (work / "theory/Anneal").mkdir(parents=True)
            (work / "trusted/lean/lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            (work / "trusted/lean/Trusted.lean").write_text("import Trusted.Base\n", encoding="utf-8")
            (work / "trusted/lean/Trusted/Base.lean").write_text("def x := 1\n", encoding="utf-8")
            (work / "trusted/audit/TrustedBoundary.lean").write_text("import Trusted\n", encoding="utf-8")
            (work / "trusted/audit/SpecPreflight.lean").write_text("import Trusted\n", encoding="utf-8")
            (work / "theory/Anneal/Core.lean").write_text("import Trusted\n", encoding="utf-8")
            (work / "theory/bundle-manifest.json").write_text(json.dumps({"modules": ["Anneal.Core"]}), encoding="utf-8")

            fake_lean = root / "fake-lean"
            log_file = root / "lean-calls.log"
            fake_lean.write_text(
                f"#!/bin/sh\necho \"$@\" >> \"{log_file}\"\nout=\"\"\nwhile [ $# -gt 0 ]; do\n"
                "  if [ \"$1\" = \"-o\" ]; then out=\"$2\"; shift 2; else shift; fi\ndone\n"
                "printf 'olean' > \"$out\"\nprintf 'srv' > \"${out}.server\"\nprintf 'prv' > \"${out}.private\"\n",
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)

            out1, out2 = root / "ol-out1", root / "ol-out2"
            rc1 = _olean_builder.main(["--work-dir", str(work), "--output-dir", str(out1), "--scratch-dir", str(root / "sc1"), "--lean", str(fake_lean), "--workers", "2"])
            self.assertEqual(rc1, 0)
            self.assertTrue((out1 / "bundled-oleans.tar.zst").is_file())
            self.assertEqual(len(log_file.read_text(encoding="utf-8").splitlines()), 5)

            # Second run with --base-cache-dir pointing at out1 reuses all 5
            # modules with 0 lean calls!
            log_file.unlink()
            rc2 = _olean_builder.main(["--work-dir", str(work), "--output-dir", str(out2), "--scratch-dir", str(root / "sc2"), "--lean", str(fake_lean), "--workers", "2", "--base-cache-dir", str(out1)])
            self.assertEqual(rc2, 0)
            self.assertFalse(log_file.exists(), "expected 100% Merkle-DAG cache reuse with 0 lean invocations")

    def test_local_cargo_settings_match_ci(self) -> None:
        """The CI builds that optimize the hashing crates use the settings of `ci/test-profile.toml`.

        The workspace archive and pinned redb tests also optimize
        the verifier and JSON processing.
        """
        local = tomllib.loads((REPO_ROOT / "ci/test-profile.toml").read_text(encoding="utf-8"))
        optimizations = {
            "cargo-anneal": {"opt-level": 1},
            "serde_core": {"opt-level": 2},
            "serde_json": {"opt-level": 2},
        }
        script = (REPO_ROOT / "ci/scripts/run_pinned_redb.sh").read_text(encoding="utf-8")
        cargo = script.split("cargo_cmd=(", 1)[1].split("\n)", 1)[0]
        self.assertIn("--config ci/test-profile.toml", cargo)
        extra = re.findall(r"--config (profile\.\S+)", cargo)
        self.assertEqual(tomllib.loads("\n".join(extra))["profile"]["dev"]["package"], optimizations)
        archive = copy.deepcopy(local)
        archive["profile"]["dev"]["package"].update(optimizations)
        archive["profile"]["dev"]["debug"] = "line-tables-only"
        nextest = ws_build.build_nextest_steps(ws_build.parse_args(["--sub-sandbox", "anneal-ws-nextest-archive-v1"]), pathlib.Path("/out"))
        ring0 = ws_meta_and_ring0.build_steps(ws_meta_and_ring0.parse_args([]))
        commands = {"FULL_OPT_ARGS": list(_bundle_stage.FULL_OPT_ARGS), **{step[0]: step[1] for step in (*nextest, *ring0)}}
        checked = set()
        for name, cmd in commands.items():
            flags = [value for flag, value in zip(cmd, cmd[1:]) if flag == "--config" and value.startswith("profile.")]
            if flags:
                expected = archive if name in [step[0] for step in nextest] else local
                self.assertEqual(tomllib.loads("\n".join(flags)), expected, name)
                checked.add(name)
        self.assertLessEqual({"FULL_OPT_ARGS", "build-nextest-archive", "bundle-freshness-check"}, checked)

    def test_ws_test_and_ws_heavy_bundle_paths_env_and_5_selectors(self) -> None:
        old_shard = os.environ.get("ANNEAL_CI_SHARD")
        os.environ["ANNEAL_CI_SHARD"] = "3/4"
        try:
            wt_args = ws_test.parse_args([])
            wt = ws_test.build_steps(wt_args, ["test(=a)", "test(=b)"])
            self.assertEqual(wt[0][0], "nextest-shard-3/4")
            self.assertIn("/scratch/ws-bundle/anneal-ws-nextest-archive-v1/ws-nextest-archive.tar.zst", wt[0][1])
            self.assertEqual([b for a, b in zip(wt[0][1], wt[0][1][1:]) if a == "-E"], ["test(=a)", "test(=b)"])
            self.assertEqual(wt[0][1][wt[0][1].index("--profile") + 1], ws_test.NEXTEST_PROFILE)
            self.assertEqual(wt[0][1][wt[0][1].index("--tool-config-file") + 1], f"anneal-ci:{ws_test.priorities_path(wt_args)}")
            for var in REQUIRED_RUNTIME_VARS:
                self.assertIn(var, wt[0][3], f"missing runtime env var {var} in ws_test")
            # CLI --shard overrides ANNEAL_CI_SHARD
            wt_cli = ws_test.build_steps(ws_test.parse_args(["--shard", "2/4"]), ["all()"])
            self.assertEqual(wt_cli[0][0], "nextest-shard-2/4")
        finally:
            if old_shard is None:
                os.environ.pop("ANNEAL_CI_SHARD", None)
            else:
                os.environ["ANNEAL_CI_SHARD"] = old_shard

        dc = ws_heavy.build_steps(ws_heavy.parse_args(["--mode", "diff-and-corresp"]))
        self.assertEqual(len(dc), 3)
        self.assertTrue(any("check_mir_differential.py" in a for a in dc[0][1]))
        self.assertIn("/scratch/ws-bundle/anneal-ws-nextest-archive-v1/anneal-diff", dc[0][1])
        self.assertIn("pass2_module_isolation::correspondence", dc[1][1][dc[1][1].index("-E") + 1])
        name, cmd, _, env = dc[2]
        self.assertEqual(name, "tree-borrows-page-probes")
        self.assertEqual(cmd[cmd.index("--test-threads") + 1], "1")
        self.assertEqual(env["TMPDIR"], "/scratch/ws-heavy")
        self.assertEqual(env["LEAN_NUM_THREADS"], "1")
        selector = cmd[cmd.index("-E") + 1]
        self.assertTrue(selector.startswith("binary(differential_oracle) & test(/"))
        pattern = selector.split("/", 2)[1]
        for test in [
            "page_index_probes::tree_borrows_page_indices_match_miri_live",
            "page_builder_probes::tree_borrows_page_builders_match_miri_live",
            "page_builder_probes::tree_borrows_page_split_match_miri_live",
            "slice_raw_parts_tb_probes::slice_raw_parts_tb_differential_probes_pass_live",
        ]:
            self.assertRegex(test, pattern)
        self.assertNotRegex("profile_v1_differential_oracle_and_mutants_pass_live", pattern)
        for var in REQUIRED_RUNTIME_VARS:
            self.assertIn(var, dc[0][3], f"missing runtime env var {var} in ws_heavy")
            self.assertIn(var, env, f"missing runtime env var {var} in page probes")

        su = ws_heavy.build_steps(ws_heavy.parse_args(["--mode", "suite"]))
        self.assertEqual(len(su), 3)
        self.assertIn("sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache", " ".join(su[0][1]))
        self.assertIn("binary(batch_verify)", " ".join(su[1][1]))
        self.assertIn("binary(kernel_physics)", " ".join(su[2][1]))

        sd = ws_heavy.build_steps(ws_heavy.parse_args(["--mode", "sharded-dag"]))
        self.assertEqual([s[0] for s in sd], ["heavy-sharded-cyclic"])
        self.assertIn("sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache", " ".join(sd[0][1]))
        bv = ws_heavy.build_steps(ws_heavy.parse_args(["--mode", "batch-verify"]))
        self.assertEqual([s[0] for s in bv], ["heavy-batch-verify"])
        self.assertIn("binary(batch_verify)", " ".join(bv[0][1]))
        kp = ws_heavy.build_steps(ws_heavy.parse_args(["--mode", "kernel-physics"]))
        self.assertEqual([s[0] for s in kp], ["heavy-kernel-physics"])
        self.assertIn("binary(kernel_physics)", " ".join(kp[0][1]))

    def test_ws_test_shards_run_every_archived_test_once(self) -> None:
        """The shards split what nextest lists, and a filter that selects anything else fails the shard."""
        packages = ("pkg", ws_test.ONE_SHARD_PACKAGE)
        tests = [(f"{packages[i % 2]}::bin_{i % 3}", f"module::case_{i}(odd, name)") for i in range(40)]
        cached = f"{ws_test.ONE_SHARD_PACKAGE}::bin_"
        example = f"{ws_test.ONE_SHARD_PACKAGE}::example/xxh3"
        tests.extend((example, f"layouts::case_{i}") for i in range(7))
        tests.sort()
        shards = ws_test.anneal_ci_lib.partition_ws_tests(
            tests, num_shards=5, threads_fn=lambda _b, _t: 1, longest_first=True,
            one_shard_fn=lambda binary, _test: binary.startswith(cached),
        )
        self.assertEqual(sorted(test for shard in shards for test in shard), tests)
        together = [s for s in shards if any(b.startswith(cached) for b, _ in s)]
        self.assertEqual(len(together), 1)
        self.assertGreater(sum(any(b == example for b, _ in s) for s in shards), 1)
        self.assertTrue(all(shard and len(shard) < len(tests) for shard in shards))
        calls: list[list[str]] = []
        listed: list[list[tuple[str, str]]] = []

        def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            calls.append(cmd)
            suites: dict[str, dict[str, object]] = {}
            for binary, name in listed.pop(0):
                suite = suites.setdefault(binary, {"binary-id": binary, "testcases": {}})
                suite["testcases"][name] = {"filter-match": {"status": "matches"}}  # type: ignore[index]
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"rust-suites": suites}))

        with (
            tempfile.TemporaryDirectory() as scratch,
            mock.patch.object(ws_test.subprocess, "run", fake_run),
            mock.patch.object(ws_test._common, "detect_rust_sysroot", lambda: "/sysroot"),
        ):
            for index, shard in enumerate(shards, start=1):
                args = ws_test.parse_args(["--shard", f"{index}/5", "--scratch-dir", scratch])
                calls.clear()
                listed[:] = [tests, shard]
                filters = ws_test.prepare_shard(args)
                self.assertIn("/scratch/ws-bundle/anneal-ws-nextest-archive-v1/ws-nextest-archive.tar.zst", calls[0])
                # If both applied the default filter, they would still agree.
                self.assertIn("--ignore-default-filter", calls[0])
                self.assertNotIn("--ignore-default-filter", calls[1])
                self.assertEqual(calls[1][calls[1].index("--profile") + 1], ws_test.NEXTEST_PROFILE)
                for sel in ws_test.HEAVY_SELECTORS:
                    self.assertIn(f"not ({sel})", calls[0][calls[0].index("-E") + 1])
                expected = ws_test.filter_args(filters)
                self.assertEqual(calls[1][calls[1].index("-E"):][:len(expected)], expected)
                config = ws_test.priorities_path(args).read_text(encoding="utf-8")
                self.assertTrue(config.endswith("\n\n" + ws_test.priority_config(shard)))
                parsed = tomllib.loads(config)
                # The record of test durations is in the scratch directory:
                # nextest's default store is in the read-only checkout.
                self.assertEqual(parsed["store"], {"dir": str(args.scratch_dir / "nextest-store")})
                self.assertEqual(parsed["profile"][ws_test.NEXTEST_PROFILE]["junit"], {"path": "junit.xml"})
                one_more = sorted([*shard, next(test for test in tests if test not in shard)])
                for wrong in (shard[1:], one_more):
                    listed[:] = [tests, wrong]
                    with self.assertRaisesRegex(RuntimeError, f"shard {index}/5"):
                        ws_test.prepare_shard(args)

    def test_ws_test_main_runs_the_shard_of_the_environment(self) -> None:
        """CI names the shard only in `ANNEAL_CI_SHARD`."""
        tests = [("pkg::bin", f"case_{i}") for i in range(12)]
        shard = ws_test.anneal_ci_lib.partition_ws_tests(tests, num_shards=4, threads_fn=lambda _b, _t: 1, longest_first=True)[2]
        with (
            tempfile.TemporaryDirectory() as scratch,
            mock.patch.dict(os.environ, {"ANNEAL_CI_SHARD": "3/4"}),
            mock.patch.object(ws_test, "list_tests", side_effect=[tests, shard]),
            mock.patch.object(ws_test._common, "verify_regular_file"),
            mock.patch.object(ws_test._bundle_stage, "stage_omnibus_install_root"),
            mock.patch.object(ws_test._common, "run_steps", return_value=7) as run_steps,
        ):
            self.assertEqual(ws_test.main(["--scratch-dir", scratch, "--target-dir", f"{scratch}/extracted/target"]), 7)
        ((_label, cmd, _cwd, _env),) = run_steps.call_args.args[1]
        self.assertEqual([b for a, b in zip(cmd, cmd[1:]) if a == "-E"], ws_test.anneal_ci_lib.format_nextest_filter_chunks(shard))

    def test_ws_test_matrices_name_every_shard(self) -> None:
        """If a matrix left out a shard, its tests would not run, and nothing would fail."""
        checks = tomllib.loads((REPO_ROOT / "ci/checks.toml").read_text(encoding="utf-8"))["checks"]
        matrices = [checks["ws-test"]["matrix"]]
        for path in sorted((REPO_ROOT / ".github/workflows").glob("*.yml")):
            workflow = path.read_text(encoding="utf-8")
            if "ci/checks/ws_test.py" in workflow:
                (job,) = re.findall(r"(?ms)^  ws-test:\n(.*?)^    steps:", workflow)
                matrices.append(re.findall(r"\d+/\d+", job))
        for matrix in matrices:
            self.assertTrue(matrix)
            self.assertEqual(matrix, [f"{i}/{len(matrix)}" for i in range(1, len(matrix) + 1)])

    def test_redb_proofs_start_before_receipt_checks(self) -> None:
        binary = "cargo-anneal-tests::profile_v2_e2e"
        weight = ws_test.anneal_ci_lib.ws_test_weight
        ordinary = weight(binary, "new_proof")
        self.assertLess(weight(binary, "redb::ordered::new_receipt"), ordinary)
        for name in ("verifies_leaf_edits", "verifies_leaf_removals"):
            self.assertGreater(weight(binary, name), ordinary)

    def test_ws_test_starts_the_longest_tests_first(self) -> None:
        """The priorities follow the durations and stay in the range that nextest accepts."""
        # JSON can write this letter in a way that TOML does not allow.
        tests = [("pkg::bin", f"case_\U0001d49c_{i:03}") for i in range(120)]
        with mock.patch.object(ws_test.anneal_ci_lib, "ws_test_weight", lambda _binary, test: float(test[-3:])):
            overrides = tomllib.loads(ws_test.priority_config(tests))["profile"][ws_test.NEXTEST_PROFILE]["overrides"]
        self.assertEqual([o["priority"] for o in overrides], list(range(100, 0, -1)))
        for override, index in zip(overrides, range(119, 19, -1), strict=True):
            self.assertIn(f"case_\U0001d49c_{index:03}", override["filter"])

    def test_ws_test_profile_gives_every_test_one_slot(self) -> None:
        """`prepare_shard` assumes one slot per test, and no test gets less time than in the default profile."""
        def limit(override: dict[str, dict[str, object]]) -> int:
            timeout = override["slow-timeout"]
            return int(str(timeout["period"]).removesuffix("s")) * int(str(timeout["terminate-after"]))

        profiles = tomllib.loads((REPO_ROOT / ".config/nextest.toml").read_text(encoding="utf-8"))["profile"]
        edits, other = profiles[ws_test.NEXTEST_PROFILE]["overrides"]
        self.assertEqual(
            edits["filter"],
            "binary_id(=cargo-anneal-tests::profile_v2_e2e) & test(=verifies_leaf_edits)",
        )
        self.assertEqual(other["filter"], "all()")
        self.assertEqual((edits["threads-required"], other["threads-required"]), (1, 1))
        self.assertEqual((limit(edits), limit(other)), (1800, 1200))

        # Only the matching local override can exceed the catch-all limit.
        default = [profiles["default"], *profiles["default"]["overrides"]]
        (local,) = [rule for rule in default if rule.get("filter") == edits["filter"]]
        self.assertEqual((local["threads-required"], limit(local)), (2, limit(edits)))
        for rule in default:
            if rule is not local and "slow-timeout" in rule:
                self.assertGreaterEqual(limit(other), limit(rule), rule.get("filter"))

        # Nextest takes the first matching value for each setting. A
        # general profile_v2_e2e rule can shadow a later exception.
        binary = "cargo-anneal-tests::profile_v2_e2e"
        rules = [
            (ws_test.anneal_ci_lib._compile_nextest_filter(rule["filter"]), rule)
            for rule in profiles["default"]["overrides"]
        ]
        expected = {
            "verifies_leaf_edits": 1800,
            "verifies_leaf_removals": 1200,
            "rejects_leaf_removals_copying_deleted_value": 1200,
            "verifies_mutation_routes": 1200,
            "verifies_page_sequence": 1200,
            "verifies_page_readers": 360,
        }
        for name, seconds in expected.items():
            matches = [rule for accepts, rule in rules if accepts(binary, name)]
            slots = next((r["threads-required"] for r in matches if "threads-required" in r), 1)
            timeout = next((limit(r) for r in matches if "slow-timeout" in r), limit(profiles["default"]))
            self.assertEqual((slots, timeout), (2, seconds), name)

    def test_ws_test_log_shows_the_failed_tests(self) -> None:
        """The driver prints the last 80 lines of a failed run, and nothing if the job is stopped before the run ends."""
        profile = tomllib.loads((REPO_ROOT / ".config/nextest.toml").read_text(encoding="utf-8"))["profile"][ws_test.NEXTEST_PROFILE]
        check = tomllib.loads((REPO_ROOT / "ci/checks.toml").read_text(encoding="utf-8"))["checks"]["ws-test"]
        # The lines of passed tests would hide why another one failed.
        self.assertEqual(profile["status-level"], "fail")
        # The driver also needs up to about a minute before the run.
        self.assertLessEqual(int(profile["global-timeout"].removesuffix("m")) * 60 + 300, check["timeout_secs"])

    def test_ring0_guard_dogfood_smoke_arm64_nix_lint_preflight(self) -> None:
        # ws_meta_and_ring0
        ring0 = ws_meta_and_ring0.build_steps(ws_meta_and_ring0.parse_args([]))
        self.assertEqual(ring0[0][0], "bundle-freshness-check")
        self.assertIn("regenerate_bundle", ring0[0][1])
        mir_ir_steps = [s for s in ring0 if s[0].startswith("bare-rustc-mir-ir-")]
        self.assertEqual([s[0] for s in mir_ir_steps], ["bare-rustc-mir-ir-none", "bare-rustc-mir-ir-raw", "bare-rustc-mir-ir-ast", "bare-rustc-mir-ir-raw-ast"])
        self.assertTrue(any(s[0] == "bare-rustc-tcb-verify-cli-smoke" for s in ring0))
        self.assertTrue(any(s[0] == "bare-rustc-stage-elab-bin" for s in ring0))
        self.assertTrue(any(s[0] == "stage-elab-tests" and s[3]["ANNEAL_REQUIRE_LEAN"] == "1" for s in ring0))

        # guard_mutation
        gl = guard_mutation.build_steps(guard_mutation.parse_args(["--lean-only", "--jobs", "16"]))
        self.assertTrue(any("check_guard_mutation.py" in a for a in gl[0][1]))
        self.assertIn("--lean", gl[0][1])
        self.assertIn("CARGO_HOME", gl[0][3])
        ge = guard_mutation.build_steps(guard_mutation.parse_args(["--suite", "extract_guards", "--jobs", "16"]))
        self.assertEqual([s[0] for s in ge], ["build-extract-unwind-baseline", "guard-mutation-extract"])
        self.assertIn("--rustc", ge[1][1])
        self.assertNotIn("--incremental", ge[1][1])
        gi = guard_mutation.build_steps(guard_mutation.parse_args(["--suite", "extract_guards", "--incremental"]))
        self.assertEqual(gi[1][1][-1], "--incremental")
        self.assertNotIn("--incremental", gi[0][1])

        # dogfood & installed_smoke
        zc = dogfood.build_steps(dogfood.parse_args(["--target", "zerocopy"]))
        self.assertTrue(any("verify_zerocopy.py" in a for a in zc[1][1]))
        self.assertEqual(zc[1][3]["ANNEAL_AXIOM_CEILING"], "propext,Quot.sound")
        self.assertIn("--src-dir", zc[1][1])
        st = dogfood.build_steps(dogfood.parse_args(["--target", "starnix-and-installed"]))
        self.assertEqual([s[0] for s in st], ["unpack-bundled-oleans", "starnix-ebpf-e2e", "anneal-spec-zerocopy", "installed-smoke-suite"])
        self.assertEqual(st[1][3]["ANNEAL_STARNIX_SOURCE_DIR"], "/opt/starnix-ebpf-src")
        st_only = dogfood.build_steps(dogfood.parse_args(["--target", "starnix"]))
        self.assertEqual([s[0] for s in st_only], ["unpack-bundled-oleans", "starnix-ebpf-e2e", "anneal-spec-zerocopy"])
        sm = installed_smoke.build_steps(installed_smoke.parse_args([]))
        self.assertEqual([s[0] for s in sm], [
            "assemble-omnibus-archive", "setup-local-archive", "probe-alpha-scalar",
            "standalone-driver-callback-probe", "zerocopy-canary", "installed-smoke-ignored-tests",
            "stage-and-cargo-package-roundtrip",
        ])
        self.assertIn("trusted/cargo-anneal/assets/scalar", sm[2][1][-1])
        self.assertIn("--ignored", sm[5][1])
        self.assertIn("--stage-package", sm[6][1][-1])

        # platform_arm64 conditional /lib64
        arm_no = platform_arm64.build_steps(platform_arm64.parse_args([]), has_lib64=False)
        arm_yes = platform_arm64.build_steps(platform_arm64.parse_args([]), has_lib64=True)
        self.assertEqual(len(arm_no), 4)
        self.assertIn("sandbox::", arm_no[1][1])
        self.assertIn("sandbox_escape", arm_no[2][1])
        self.assertNotIn("/lib64", arm_no[3][1])
        self.assertIn("/lib64", arm_yes[3][1])

        # nix_flake_eval read-only local store URI, conditional /nix/store
        # overlay on ST_RDONLY, PATH, drvPath, cache seed
        nix_rw = nix_flake_eval.build_steps(nix_flake_eval.parse_args([]), store_is_ro=False)
        self.assertEqual(nix_rw[0][1][0], "nix")
        self.assertIn("--read-only", nix_rw[0][1])
        self.assertIn("--store", nix_rw[0][1])
        self.assertTrue(any("local?store=/nix/store&state=" in a for a in nix_rw[0][1]))
        self.assertIn("/nix/var/nix/profiles/default/bin", nix_rw[0][3]["PATH"])
        self.assertIn("drvPath", " ".join(nix_rw[0][1]))
        self.assertEqual(len(nix_rw), 2)
        nix_ro = nix_flake_eval.build_steps(nix_flake_eval.parse_args([]), store_is_ro=True)
        self.assertEqual(nix_ro[0][1][0], "bwrap")
        self.assertIn("--overlay-src", nix_ro[0][1])
        self.assertIn("/nix/store", nix_ro[0][1])
        self.assertTrue(any("local?store=/nix/store&state=" in a for a in nix_ro[0][1]))
        with tempfile.TemporaryDirectory() as td:
            seed_root = pathlib.Path(td) / "seed"
            (seed_root / "nix").mkdir(parents=True)
            (seed_root / "nix/fetcher-cache-v4.sqlite").write_text("dummy", encoding="utf-8")
            scratch_root = pathlib.Path(td) / "scratch"
            seeded = nix_flake_eval.seed_writable_nix_cache(scratch_root, explicit_seed=seed_root)
            self.assertTrue((seeded / "nix/fetcher-cache-v4.sqlite").is_file())

        # lint_and_tools scoped rustfmt (NOT root --all), offline tools, static
        # checks
        with tempfile.TemporaryDirectory() as td:
            w = pathlib.Path(td)
            (w / "trusted").mkdir()
            (w / "ci/pins").mkdir(parents=True)
            (w / "ci/checks.toml").write_text("schema_version = 2\n[checks.preflight]\nenv='a'\n", encoding="utf-8")
            (w / "ci/pins/rust-stable.toml").write_text('stable = "1.100.0"\n', encoding="utf-8")
            (w / "ci/pins/rustfmt-nightly.toml").write_text('nightly = "nightly-2026-05-31"\n', encoding="utf-8")
            (w / "Cargo.toml").write_text(
                '[workspace]\nexclude = ["crates/exocrate", "tools/anneal-spec", "tools/anneal-stage-elab", "experimental"]\n',
                encoding="utf-8",
            )
            lsteps = lint_and_tools.build_steps(lint_and_tools.parse_args(["--work-dir", str(w)]))
            labels = [s[0] for s in lsteps]
            self.assertIn("rustfmt-crates/exocrate", labels)
            self.assertIn("rustfmt-tools-anneal-stage-elab", labels)
            self.assertFalse(any("--all" in s[1] for s in lsteps if s[0].startswith("rustfmt-")))
            self.assertIn("wasm32-cargo-anneal", labels)
            self.assertIn("standalone-doc-crates/exocrate", labels)
            self.assertIn("anneal-spec-feature-test", labels)
            self.assertIn("check-todo", labels)
            self.assertIn("build-site-check", labels)
            self.assertEqual(preflight.check_manifest_syntax(w), [])
            psteps = preflight.build_steps(preflight.parse_args(["--work-dir", str(w)]))
            self.assertTrue(any(s[0] == "pr-hygiene" for s in psteps))
            self.assertEqual(_lint_helpers.check_phase0_tripwires(w), [])

        self.assertEqual(preflight.check_manifest_syntax(REPO_ROOT), [])

    def test_all_12_drivers_execute_under_python_I_B_dry_run(self) -> None:
        cases: list[tuple[str, list[str]]] = [
            ("preflight.py", ["--work-dir", str(REPO_ROOT), "--dry-run"]),
            ("lint_and_tools.py", ["--work-dir", str(REPO_ROOT), "--jobs", "16", "--dry-run"]),
            ("ws_meta_and_ring0.py", ["--dry-run"]),
            ("ws_build.py", ["--sub-sandbox", "anneal-rustc-capture-v1", "--dry-run"]),
            ("ws_test.py", ["--shard", "1/4", "--dry-run"]),
            ("ws_heavy.py", ["--mode", "suite", "--dry-run"]),
            ("audit.py", ["--pass", "1", "--dry-run"]),
            ("guard_mutation.py", ["--lean-only", "--jobs", "16", "--dry-run"]),
            ("dogfood.py", ["--target", "zerocopy", "--dry-run"]),
            ("installed_smoke.py", ["--dry-run"]),
            ("platform_arm64.py", ["--dry-run"]),
            ("nix_flake_eval.py", ["--dry-run"]),
        ]
        for script, cli_args in cases:
            proc = subprocess.run([sys.executable, "-I", "-B", str(CHECKS_DIR / script), *cli_args], check=True, capture_output=True, text=True)
            self.assertTrue(json.loads(proc.stdout)["dry_run"], f"{script} missing dry_run=True")

    def test_vendor_crates_blob_multi_lockfile_and_deterministic_pack(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            repo = root / "repo"
            (repo / "crates/exocrate").mkdir(parents=True)
            (repo / "tools/anneal-spec").mkdir(parents=True)
            exp_root = "exp" + "erimental"
            exp_pkg = repo / exp_root / "scratch"
            exp_pkg.mkdir(parents=True)
            (repo / "Cargo.toml").write_text('[workspace]\nexclude = ["crates/exocrate", "tools/anneal-spec", "experimental"]\n', encoding="utf-8")
            (repo / "Cargo.lock").write_text("version = 4\n", encoding="utf-8")
            (repo / "crates/exocrate/Cargo.toml").write_text('[package]\nname="exocrate"\n', encoding="utf-8")
            (repo / "crates/exocrate/Cargo.lock").write_text("version = 4\n# exo\n", encoding="utf-8")
            (repo / "tools/anneal-spec/Cargo.toml").write_text('[package]\nname="anneal-spec"\n', encoding="utf-8")
            (repo / "tools/anneal-spec/Cargo.lock").write_text("version = 4\n# spec\n", encoding="utf-8")
            (exp_pkg / "Cargo.toml").write_text('[package]\nname="exp"\n', encoding="utf-8")

            extras = vendor_crates_blob.discover_extra_manifests(repo)
            self.assertEqual([p.relative_to(repo).as_posix() for p in extras], ["crates/exocrate/Cargo.toml", "tools/anneal-spec/Cargo.toml"])
            vcmd = vendor_crates_blob.build_vendor_cmd("cargo", repo / "Cargo.toml", extras, root / "stage")
            self.assertIn("--versioned-dirs", vcmd)
            self.assertEqual(vcmd.count("--sync"), 2)

            raw_vendor = root / "raw-vendor"
            (raw_vendor / "crate_a/src").mkdir(parents=True)
            (raw_vendor / "crate_a/src/lib.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
            (raw_vendor / ".cargo").mkdir()
            (raw_vendor / ".cargo/config.toml").write_text("[build]\n", encoding="utf-8")
            (raw_vendor / "credentials.toml").write_text("secret = 1\n", encoding="utf-8")
            (raw_vendor / "bin").mkdir()
            (raw_vendor / "bin/evil").write_text("#!/bin/sh\n", encoding="utf-8")
            (raw_vendor / "crate_a/escape").symlink_to("/etc/passwd")

            out1, out2 = root / "out1.tar.zst", root / "out2.tar.zst"
            for out in (out1, out2):
                rc = vendor_crates_blob.main(["--repo-root", str(repo), "--skip-vendor-cmd", "--existing-vendor-dir", str(raw_vendor), "--output", str(out)])
                self.assertEqual(rc, 0)
            self.assertEqual((root / "out1.tar.zst.sha256").read_text().split()[0], (root / "out2.tar.zst.sha256").read_text().split()[0])


if __name__ == "__main__":
    unittest.main()
