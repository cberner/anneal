#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/fork_plan.py`."""

from __future__ import annotations

import contextlib
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fork_plan

ROOT = Path(__file__).resolve().parent.parent
ALL = {check: True for check in fork_plan.CHECKS}


def needed(*checks: str) -> dict[str, bool]:
    return {check: check in checks for check in fork_plan.CHECKS}


class PatternTests(unittest.TestCase):
    def test_pattern_matches_as_the_manifest_means_it(self) -> None:
        cases = [
            ("Cargo.toml", "Cargo.toml", True),
            ("Cargo.toml", "tests/audit/Cargo.toml", False),
            ("Cargo.toml", "Cargo.tomlx", False),
            ("*.md", "README.md", True),
            ("*.md", "docs/alpha.md", False),
            ("theory/**", "theory/Anneal/Redb/Leaf.lean", True),
            ("theory/**", "theory", False),
            ("theory/**", "tests/theory/x", False),
            ("tests/*/Cargo.toml", "tests/audit/Cargo.toml", True),
            ("tests/*/Cargo.toml", "tests/audit/sub/Cargo.toml", False),
            ("tests/*/Cargo.toml", "tests/Cargo.toml", False),
            ("ci/guard_mutation/extract_*.toml",
             "ci/guard_mutation/extract_body.toml", True),
            ("ci/guard_mutation/extract_*.toml",
             "ci/guard_mutation/mir_step.toml", False),
            ("a/**/b.txt", "a/b.txt", True),
            ("a/**/b.txt", "a/x/y/b.txt", True),
            ("a/**/b.txt", "a/xb.txt", False),
            ("a.b", "aXb", False),
            ("a?c", "abc", True),
            ("a?c", "a/c", False),
        ]
        for pattern, path, expected in cases:
            with self.subTest(pattern=pattern, path=path):
                self.assertEqual(
                    fork_plan.matches([pattern], path), expected)


class ManifestTests(unittest.TestCase):
    """The plan against this repository's `ci/checks.toml`."""

    def setUp(self) -> None:
        self.manifest = fork_plan.load_manifest(ROOT)

    def plan_for(self, *changed: str) -> dict[str, bool]:
        inputs = {check: fork_plan.check_inputs(self.manifest, check)
                  for check in fork_plan.CHECKS}
        if any(fork_plan.matches(list(fork_plan.ALWAYS), path)
               for path in changed):
            return dict(ALL)
        return {check: any(fork_plan.matches(inputs[check], path)
                           for path in changed)
                for check in fork_plan.CHECKS}

    def test_change_runs_the_checks_that_read_it(self) -> None:
        cases = [
            (["theory/Anneal/Redb/Leaf.lean"],
             needed("audit-pass1", "audit-pass2", "ws-test", "pinned-redb")),
            (["trusted/rustc-capture/src/extract/mod.rs"],
             needed("audit-pass1", "lint-and-tools", "guard-mutation-extract",
                    "ws-test", "pinned-redb")),
            (["tests/cargo-anneal/tests/profile_v2_e2e.rs"],
             needed("lint-and-tools", "ws-test", "pinned-redb")),
            (["ci/guard_mutation/extract_body.toml"],
             needed("lint-and-tools", "guard-mutation-extract")),
            (["ci/guard_mutation/mir_step.toml"], needed("lint-and-tools")),
            (["docs/alpha.md"], needed("lint-and-tools")),
            (["skills/README.md", "AGENTS.md"], needed("lint-and-tools")),
            (["Cargo.lock"], ALL),
            (["trusted/lean/lean-toolchain"], ALL),
            (["ci/scripts/run_pinned_redb.sh"], ALL),
            (["ci/checks.toml"], ALL),
            (["ci/checks/ws_test.py"], ALL),
            ([".github/workflows/fork-ci.yml"], ALL),
            (["ci/fork_plan.py"], ALL),
            (["ci/docker/anneal-verify.Dockerfile"], ALL),
            (["docs/alpha.md", "theory/Anneal/Redb/Leaf.lean"],
             needed("audit-pass1", "audit-pass2", "lint-and-tools",
                    "ws-test", "pinned-redb")),
            (["LICENSE-MIT"], needed()),
            ([], needed()),
        ]
        for changed, expected in cases:
            with self.subTest(changed=changed):
                self.assertEqual(self.plan_for(*changed), expected)

    def test_check_reads_its_image_blobs_and_bundle(self) -> None:
        inputs = fork_plan.check_inputs(self.manifest, "ws-test")
        for pattern in (
                "ci/docker/anneal-verify.Dockerfile",   # its image
                "ci/pins/zerocopy-dogfood.json",        # a data blob
                "ci/docker/anneal-base.Dockerfile",     # the blob's image
                "trusted/rustc-capture/**",             # a bundle stage
                "theory/bundle-manifest.json",
                "tests/**"):
            with self.subTest(pattern):
                self.assertIn(pattern, inputs)
        self.assertIn("ci/scripts/run_pinned_redb.sh",
                      fork_plan.check_inputs(self.manifest, "pinned-redb"))

    def test_every_planned_job_of_the_workflow_has_a_check(self) -> None:
        import yaml
        workflow = yaml.safe_load(
            (ROOT / ".github/workflows/fork-ci.yml").read_text("utf-8"))
        jobs = workflow["jobs"]
        outputs = {fork_plan.output_name(check) for check in fork_plan.CHECKS}
        self.assertEqual(set(jobs["plan"]["outputs"]), outputs)
        for name, value in jobs["plan"]["outputs"].items():
            self.assertEqual(
                value, "${{ steps.plan.outputs." + name + " }}")
        # The job of a check, where its name is not the check's.
        job_check = {"ws-bundle": "ws-test"}
        unplanned = {"plan", "nix-rustc-capture"}
        for name, job in jobs.items():
            with self.subTest(job=name):
                condition = " ".join(str(job["if"]).split())
                if name in unplanned:
                    self.assertNotIn("needs.plan", condition)
                    continue
                check = job_check.get(name, name)
                self.assertIn(check, fork_plan.CHECKS)
                needs = job["needs"]
                self.assertIn("plan", [needs] if isinstance(needs, str)
                              else needs)
                # A missing answer runs the check.
                self.assertEqual(
                    condition,
                    "github.repository != 'google/anneal' && needs.plan."
                    f"outputs.{fork_plan.output_name(check)} != 'false'")

    def test_broken_manifest_has_no_inputs(self) -> None:
        for broken in (
                {},
                {**self.manifest, "checks": {}},
                {**self.manifest, "envs": {}},
                {**self.manifest, "data_blobs": {}},
                {**self.manifest, "stage1": {}},
                {**self.manifest, "checks": {
                    **self.manifest["checks"],
                    "ws-test": {**self.manifest["checks"]["ws-test"],
                                "input_paths": []}}},
                {**self.manifest, "checks": {
                    **self.manifest["checks"],
                    "ws-test": {**self.manifest["checks"]["ws-test"],
                                "input_paths": "theory/**"}}}):
            with self.assertRaises(ValueError):
                fork_plan.check_inputs(broken, "ws-test")


class GitTests(unittest.TestCase):
    """`plan` in a repository with a base commit and a change."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "ci").mkdir()
        shutil.copy(ROOT / fork_plan.MANIFEST, self.root / fork_plan.MANIFEST)
        self.git("init", "-q")
        self.commit("base")

    def git(self, *args: str) -> str:
        return subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.com",
             "-c", "commit.gpgsign=false", *args],
            cwd=self.root, check=True, capture_output=True, text=True).stdout

    def commit(self, message: str) -> None:
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def write(self, rel: str, text: str = "x\n") -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def test_plan_compares_head_with_the_base(self) -> None:
        self.write("docs/alpha.md")
        self.commit("docs")
        plan, reason = fork_plan.plan(self.root, "HEAD^1")
        self.assertEqual(plan, needed("lint-and-tools"))
        self.assertIn("1 files differ", reason)
        self.write("theory/Anneal/A.lean")
        self.commit("theory")
        plan, _ = fork_plan.plan(self.root, "HEAD^1")
        self.assertEqual(plan, needed(
            "audit-pass1", "audit-pass2", "ws-test", "pinned-redb"))
        # Both commits against the base of the first.
        plan, _ = fork_plan.plan(self.root, "HEAD~2")
        self.assertEqual(plan, needed(
            "audit-pass1", "audit-pass2", "lint-and-tools", "ws-test",
            "pinned-redb"))

    def test_deleted_and_renamed_files_count(self) -> None:
        self.write("theory/Anneal/A.lean")
        self.commit("theory")
        (self.root / "docs").mkdir()
        self.git("mv", "theory/Anneal/A.lean", "docs/a.md")
        self.commit("rename out of theory")
        plan, _ = fork_plan.plan(self.root, "HEAD^1")
        self.assertTrue(plan["ws-test"])
        self.git("rm", "-q", "docs/a.md")
        self.commit("delete")
        plan, _ = fork_plan.plan(self.root, "HEAD^1")
        self.assertEqual(plan, needed("lint-and-tools"))

    def test_everything_runs_when_the_plan_cannot_be_made(self) -> None:
        self.write("docs/alpha.md")
        self.commit("docs")
        for base in (None, "missing", "--output=x", "HEAD^1 HEAD", ""):
            with self.subTest(base=base):
                plan, _ = fork_plan.plan(self.root, base or None)
                self.assertEqual(plan, ALL)
        (self.root / fork_plan.MANIFEST).write_text("not toml =")
        self.assertEqual(fork_plan.plan(self.root, "HEAD^1")[0], ALL)
        (self.root / fork_plan.MANIFEST).unlink()
        self.assertEqual(fork_plan.plan(self.root, "HEAD^1")[0], ALL)

    def test_change_to_the_manifest_runs_everything(self) -> None:
        self.write(fork_plan.MANIFEST,
                   (ROOT / fork_plan.MANIFEST).read_text() + "\n# x\n")
        self.commit("manifest")
        plan, reason = fork_plan.plan(self.root, "HEAD^1")
        self.assertEqual(plan, ALL)
        self.assertIn(fork_plan.MANIFEST, reason)


class CommandLineTests(unittest.TestCase):
    def run_main(self, *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(io.StringIO()):
            code = fork_plan.main(list(argv))
        return code, out.getvalue()

    def test_plan_without_a_base_prints_every_check_as_needed(self) -> None:
        code, out = self.run_main("plan")
        self.assertEqual(code, 0)
        self.assertEqual(
            out.splitlines(),
            [f"{fork_plan.output_name(check)}=true"
             for check in fork_plan.CHECKS])
        self.assertEqual(self.run_main("plan", "--base", ""), (code, out))

    def test_inputs_prints_the_patterns_of_a_check(self) -> None:
        code, out = self.run_main("inputs", "guard-mutation-extract")
        self.assertEqual(code, 0)
        self.assertIn("trusted/rustc-capture/**", out.splitlines())
        self.assertNotIn("theory/**", out.splitlines())


if __name__ == "__main__":
    unittest.main()
