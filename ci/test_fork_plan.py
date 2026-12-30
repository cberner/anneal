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
import os
from pathlib import Path
import re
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
            # A path may hold a line break.
            ("theory/**", "theory/A\nB.lean", True),
            ("*.md", "A\nB.md", True),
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
        return fork_plan.plan_for(self.manifest, list(changed))[0]

    def test_change_runs_the_checks_that_read_it(self) -> None:
        cases = [
            (["theory/Anneal/Redb/Leaf.lean"],
             needed("audit-pass1", "audit-pass2", "ws-test", "pinned-redb")),
            (["trusted/rustc-capture/src/extract/mod.rs"],
             needed("audit-pass1", "guard-mutation-extract", "ws-test",
                    "pinned-redb")),
            (["tests/cargo-anneal/tests/profile_v2_e2e.rs"],
             needed("audit-pass1", "ws-test", "pinned-redb")),
            (["ci/guard_mutation/extract_body.toml"],
             needed("guard-mutation-extract")),
            # The audit's Cargo boundary rejects these.
            (["tools/anneal-spec/build.rs"], needed("audit-pass1")),
            (["tools/anneal-mir-eval/src/eval.rs"],
             needed("audit-pass1", "pinned-redb")),
            (["crates/exocrate/.cargo/config.toml"], needed("audit-pass1")),
            # Only `lint-and-tools` reads these, and it always runs.
            (["ci/guard_mutation/mir_step.toml"], needed()),
            (["docs/alpha.md"], needed()),
            (["skills/README.md", "AGENTS.md"], needed()),
            (["docs/alpha.md", "theory/Anneal/Redb/Leaf.lean"],
             needed("audit-pass1", "audit-pass2", "ws-test", "pinned-redb")),
            ([], needed()),
        ]
        for changed, expected in cases:
            with self.subTest(changed=changed):
                self.assertEqual(self.plan_for(*changed), expected)

    def test_change_to_how_jobs_run_runs_everything(self) -> None:
        for path in (
                ".dockerignore",
                ".github/workflows/fork-ci.yml",
                "ci/checks.toml",
                "ci/checks/ws_test.py",
                "ci/docker/anneal-verify.Dockerfile",
                "ci/fork_image.py",
                "ci/fork_plan.py",
                "ci/pins/rust-stable.toml",
                "ci/scripts/fork_container.sh",
                "ci/scripts/run_pinned_redb.sh",
                "ci/test-profile.toml"):
            with self.subTest(path=path):
                self.assertTrue(fork_plan.matches(list(fork_plan.ALWAYS), path))
                plan, reason = fork_plan.plan_for(
                    self.manifest, ["docs/alpha.md", path])
                self.assertEqual(plan, ALL)
                self.assertIn("decides how every job runs", reason)

    def test_path_that_no_check_lists_runs_everything(self) -> None:
        # The tripwires and the audit reject several of these, and Cargo
        # reads a `.cargo` directory wherever it runs.
        for path in (
                ".cargo/config.toml",
                "rust-toolchain.toml",
                ".gitmodules",
                ".gitattributes",
                "clippy.toml",
                "lakefile.toml",
                "lean-toolchain",
                "LICENSE-MIT",
                "new-top-level/file"):
            with self.subTest(path=path):
                plan, reason = fork_plan.plan_for(
                    self.manifest, ["docs/alpha.md", path])
                self.assertEqual(plan, ALL)
                self.assertIn("no check lists", reason)

    def test_every_tracked_file_has_a_check(self) -> None:
        # Otherwise most pull requests would run everything, and the plan
        # would save nothing.
        tracked = subprocess.run(
            ["git", "ls-files", "-z"], cwd=ROOT, check=True,
            capture_output=True).stdout.decode("utf-8").split("\0")
        patterns = sorted({
            pattern for check in (*fork_plan.CHECKS, *fork_plan.UNPLANNED)
            for pattern in fork_plan.check_inputs(self.manifest, check)})
        regexes = [fork_plan.pattern_regex(p) for p in patterns]
        unlisted = sorted(
            path for path in tracked
            if path and not any(r.fullmatch(path) for r in regexes))
        self.assertEqual(
            unlisted,
            [".gitignore", "LICENSE-APACHE", "LICENSE-BSD", "LICENSE-MIT"])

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
        # The fork's own check reads all that the workspace tests read.
        self.assertLess(
            set(inputs),
            set(fork_plan.check_inputs(self.manifest, "pinned-redb")))

    def test_inputs_are_all_the_lists_of_a_check(self) -> None:
        names = {name for spec in (*fork_plan.CHECKS.values(),
                                   *fork_plan.UNPLANNED.values())
                 for name in spec["manifest"]}
        manifest = {
            "envs": {env: {"context_paths": [f"context/{env}"]}
                     for env in ("check", "blob", "bundle")},
            "data_blobs": {"b": {"env": "blob", "input_paths": ["blob/in"]}},
            "checks": {name: {"env": "check", "data_blobs": ["b"],
                              "input_paths": [f"in/{name}"]}
                       for name in names},
            "stage1": {"ws_bundle": {"env": "bundle", "sub_sandboxes": [
                {"id": "one", "key_inputs": ["key/1"], "read_inputs": ["r/1"]},
                {"id": "two", "key_inputs": ["key/2"], "read_inputs": ["r/2"]},
            ]}},
        }
        always = set(fork_plan.ALWAYS)
        of_check = {"context/check", "blob/in", "context/blob"}
        of_bundle = {"context/bundle", "key/1", "r/1", "key/2", "r/2"}
        expected = {
            "audit-pass2": {"in/audit-pass2"} | of_check,
            "lint-and-tools": {"in/lint-and-tools"} | of_check,
            "audit-pass1": {"in/audit-pass1", "crates/**", "tests/**",
                            "tools/**", "trusted/**"} | of_check,
            "ws-test": {"in/ws-test"} | of_check | of_bundle,
            "pinned-redb": {"in/ws-test", "ci/scripts/run_pinned_redb.sh",
                            "tools/anneal-mir-eval/**"}
                           | of_check | of_bundle,
        }
        for check, patterns in expected.items():
            with self.subTest(check=check):
                self.assertEqual(fork_plan.check_inputs(manifest, check),
                                 sorted(always | patterns))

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
        self.assertEqual(plan, needed())
        self.assertIn("1 files differ from HEAD^1", reason)
        self.write("theory/Anneal/A.lean")
        self.commit("theory")
        plan, _ = fork_plan.plan(self.root, "HEAD^1")
        self.assertEqual(plan, needed(
            "audit-pass1", "audit-pass2", "ws-test", "pinned-redb"))
        # Both commits against the base of the first.
        plan, _ = fork_plan.plan(self.root, "HEAD~2")
        self.assertEqual(plan, needed(
            "audit-pass1", "audit-pass2", "ws-test", "pinned-redb"))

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
        self.assertEqual(plan, needed())
        self.write(".cargo/config.toml")
        self.commit("cargo configuration")
        self.git("rm", "-q", ".cargo/config.toml")
        self.commit("delete it")
        self.assertEqual(fork_plan.plan(self.root, "HEAD^1")[0], ALL)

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


# The job of a check, where its name is not the check's.
JOB_CHECK = {"ws-bundle": "ws-test", "pinned-redb-compare": "pinned-redb"}
NEEDED = "steps.plan.outputs.run != 'false'"
# The steps for the trunk's Lean modules add conditions, which only narrow.
FETCH_OLEANS = NEEDED + " && matrix.olean-cache"
PACK_OLEANS = FETCH_OLEANS + " && github.event_name == 'push'"
UPLOAD_OLEANS = PACK_OLEANS + " && steps.pack-oleans.outcome == 'success'"
OLEAN_CONDITIONS = (FETCH_OLEANS, PACK_OLEANS, UPLOAD_OLEANS)


class WorkflowTests(unittest.TestCase):
    """The jobs of `fork-ci.yml` that the plan relies on."""

    def setUp(self) -> None:
        import yaml
        self.jobs = yaml.safe_load(
            (ROOT / ".github/workflows/fork-ci.yml").read_text("utf-8")
        )["jobs"]
        self.planned = {
            name: JOB_CHECK.get(name, name) for name in self.jobs
            if JOB_CHECK.get(name, name) in fork_plan.CHECKS}

    def test_each_check_has_a_job_that_asks_the_plan(self) -> None:
        self.assertEqual(set(self.planned.values()), set(fork_plan.CHECKS))
        self.assertEqual(
            set(self.jobs) - set(self.planned),
            {"nix-rustc-capture", *fork_plan.UNPLANNED})
        for name, job in self.jobs.items():
            steps = job["steps"]
            with self.subTest(job=name):
                # No job waits for a plan: its answer is a step's.
                self.assertEqual(
                    job["if"], "github.repository != 'google/anneal'")
                self.assertEqual(job.get("needs"), {
                    "ws-test": "ws-bundle",
                    "pinned-redb-compare": "pinned-redb",
                }.get(name))
                if name not in self.planned:
                    self.assertNotIn("plan", str(steps))
                    continue
                self.assertEqual(steps[0]["with"]["fetch-depth"], 2)
                self.assertEqual(steps[1]["id"], "plan")
                self.assertEqual(
                    steps[1]["env"]["EVENT_NAME"], "${{ github.event_name }}")
                self.assertEqual(
                    steps[1]["run"].split(),
                    ["python3", "-I", "-B", "ci/fork_plan.py", "plan", "\\",
                     "--event", '"${EVENT_NAME}"', "--check",
                     self.planned[name], "\\",
                     "|", "tee", "-a", '"${GITHUB_OUTPUT}"'])
                self.assertNotIn("if", steps[0])
                self.assertNotIn("if", steps[1])
                # A missing answer runs the step.
                for step in steps[2:]:
                    allowed = [NEEDED, "${{ !cancelled() && " + NEEDED + " }}"]
                    if name == "ws-bundle":
                        allowed += OLEAN_CONDITIONS
                    self.assertIn(" ".join(step["if"].split()), allowed)

    def test_only_a_pull_request_skips_checks(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name) / "repo"
        (root / "ci").mkdir(parents=True)
        for rel in ("ci/fork_plan.py", fork_plan.MANIFEST):
            shutil.copy(ROOT / rel, root / rel)

        def git(*args: str) -> None:
            subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com",
                 "-c", "commit.gpgsign=false", *args],
                cwd=root, check=True, capture_output=True)

        def outputs(event: str) -> dict[str, str]:
            """Run the plan step of each job as the runner does."""
            answers = {}
            for name in self.planned:
                out = Path(tmp.name) / "output"
                out.write_text("")
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail",
                     "-c", self.jobs[name]["steps"][1]["run"]],
                    cwd=root, check=True, capture_output=True,
                    env={"PATH": os.environ["PATH"], "EVENT_NAME": event,
                         "GITHUB_OUTPUT": str(out)})
                answers[name] = out.read_text()
            return answers

        def all_jobs(answer: str) -> dict[str, str]:
            return {name: f"run={answer}\n" for name in self.planned}

        git("init", "-q", "-b", "trunk")
        git("add", "-A")
        git("commit", "-q", "-m", "base")
        git("checkout", "-q", "-b", "change")
        (root / "docs").mkdir()
        (root / "docs/alpha.md").write_text("x\n")
        git("add", "-A")
        git("commit", "-q", "-m", "docs")
        # A pull request's head that is not merged into its base.
        self.assertEqual(outputs("pull_request"), all_jobs("true"))
        git("checkout", "-q", "trunk")
        (root / "theory").mkdir()
        (root / "theory/A.lean").write_text("x\n")
        git("add", "-A")
        git("commit", "-q", "-m", "theory on the trunk")
        git("merge", "-q", "--no-ff", "-m", "merge", "change")
        # The merge differs from the base by the pull request alone.
        self.assertEqual(outputs("pull_request"), all_jobs("false"))
        for event in ("push", "schedule", "workflow_dispatch", ""):
            with self.subTest(event=event):
                self.assertEqual(outputs(event), all_jobs("true"))
        # A pull request that changes the proofs.
        git("checkout", "-q", "change")
        (root / "theory").mkdir()
        (root / "theory/B.lean").write_text("x\n")
        git("add", "-A")
        git("commit", "-q", "-m", "theory")
        git("checkout", "-q", "trunk")
        git("merge", "-q", "--no-ff", "-m", "merge again", "change")
        self.assertEqual(outputs("pull_request"), {
            name: f"run={'false' if 'guard' in name else 'true'}\n"
            for name in self.planned})

    def test_only_a_pull_request_builds_mutants_incrementally(self) -> None:
        step = self.jobs["guard-mutation-extract"]["steps"][-1]
        self.assertEqual(
            step["env"]["EVENT_NAME"], "${{ github.event_name }}")
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        scripts = Path(tmp.name) / "ci/scripts"
        scripts.mkdir(parents=True)
        # Stands in for the container: prints its arguments.
        (scripts / "fork_container.sh").write_text(
            '#!/bin/sh\nprintf "%s\\n" "$@"\n')
        (scripts / "fork_container.sh").chmod(0o755)
        for event in ("pull_request", "push", "schedule", ""):
            with self.subTest(event=event):
                done = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                     step["run"]],
                    cwd=tmp.name, capture_output=True, text=True, check=True,
                    env={"PATH": os.environ["PATH"], "EVENT_NAME": event,
                         "SHARD": "2/5"})
                args = done.stdout.split("\n")[:-1]
                expected = [
                    "run", "anneal-verify", "--env", "ANNEAL_CI_SHARD=2/5",
                    "--", "python3", "-I", "-B",
                    "/work/ci/checks/guard_mutation.py", "--suite",
                    "extract_guards", "--jobs", "16", "--timeout-sec", "300"]
                if event == "pull_request":
                    expected.append("--incremental")
                self.assertEqual(args, expected)

    def test_only_a_pull_request_reuses_the_lean_modules_of_the_trunk(
            self) -> None:
        import fork_image
        job = self.jobs["ws-bundle"]
        steps = {step["name"]: step for step in job["steps"]}
        cached = {entry["name"]: entry["olean-cache"]
                  for entry in job["strategy"]["matrix"]["include"]}
        self.assertEqual(cached, {"rustc-capture": False,
                                  "nextest-archive": False,
                                  "bundled-oleans": True})
        # The trunk has no token, so it compiles every module and uploads
        # nothing that an earlier run compiled.
        fetch = steps["Fetch the trunk's Lean modules"]
        self.assertEqual(
            fetch["run"], "ci/scripts/fork_container.sh fetch-oleans")
        self.assertEqual(
            fetch["env"]["FORK_IMAGE_TOKEN"].split(),
            "${{ github.event_name == 'pull_request' && github.token || '' }}"
            .split())
        self.assertEqual(fetch["if"], FETCH_OLEANS)
        # Only the trunk uploads, under the name and with the file that a
        # pull request looks for.
        upload = steps["Upload the Lean modules for pull requests"]
        pack = steps["Pack the Lean modules for pull requests"]
        self.assertEqual(" ".join(pack["if"].split()), PACK_OLEANS)
        # A cache that was not packed whole is not uploaded.
        self.assertEqual(" ".join(upload["if"].split()), UPLOAD_OLEANS)
        self.assertEqual(pack["id"], "pack-oleans")
        for step in (pack, upload):
            # `ws-test` gets the modules whether or not they are published.
            self.assertIs(step["continue-on-error"], True)
        self.assertNotIn("continue-on-error", fetch)
        self.assertNotIn("continue-on-error", steps["Build sub-sandbox"])
        # Neither step that runs a script has the runner's own credentials.
        for step in (fetch, pack):
            for variable in ("ACTIONS_CACHE_URL", "ACTIONS_RESULTS_URL",
                             "ACTIONS_RUNTIME_TOKEN", "ACTIONS_RUNTIME_URL"):
                self.assertEqual(step["env"][variable], "")
        self.assertNotIn("FORK_IMAGE_TOKEN", pack["env"])
        packed = "olean-cache.tar.zst"
        self.assertEqual(fork_image.OLEAN_MEMBER, packed)
        self.assertEqual(
            upload["with"]["path"], "${{ runner.temp }}/" + packed)
        self.assertEqual(
            upload["with"]["name"], "${{ steps.pack-oleans.outputs.name }}")
        # The pack step names the artifact as `fetch-oleans` looks for it.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        scripts = Path(tmp.name) / "ci/scripts"
        scripts.mkdir(parents=True)
        (scripts / "fork_container.sh").write_text(
            '#!/bin/sh\necho "$1" > "$2"\n')
        (scripts / "fork_container.sh").chmod(0o755)
        shutil.copy(ROOT / "ci/fork_image.py", Path(tmp.name) / "ci")
        for rel in fork_image.OLEAN_SCRIPTS:
            (Path(tmp.name) / rel).parent.mkdir(exist_ok=True)
            shutil.copy(ROOT / rel, Path(tmp.name) / rel)
        output = Path(tmp.name) / "output"
        subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
             pack["run"]],
            cwd=tmp.name, capture_output=True, check=True,
            env={"PATH": os.environ["PATH"], "RUNNER_TEMP": tmp.name,
                 "GITHUB_OUTPUT": str(output)})
        self.assertEqual((Path(tmp.name) / packed).read_text(), "save-oleans\n")
        self.assertEqual(
            output.read_text(), f"name={fork_image.olean_artifact_name()}\n")
        # A pull request accepts the cache of this workflow's trunk runs.
        self.assertEqual(
            fork_image.CI_WORKFLOW, ".github/workflows/fork-ci.yml")
        self.assertIn(
            f"  push:\n    # This fork's trunk; `main` mirrors upstream.\n"
            f"    branches: [{fork_image.TRUNK_BRANCH}]\n",
            (ROOT / fork_image.CI_WORKFLOW).read_text("utf-8"))
        # The build is told of the cache for the Lean modules alone.
        build = steps["Build sub-sandbox"]
        self.assertEqual(
            build["env"]["OLEAN_CACHE"], "${{ matrix.olean-cache }}")
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        scripts = Path(tmp.name) / "ci/scripts"
        scripts.mkdir(parents=True)
        # Stands in for the container: records its arguments.
        (scripts / "fork_container.sh").write_text(
            '#!/bin/sh\nprintf "%s\\n" "$@" > args\n')
        (scripts / "fork_container.sh").chmod(0o755)
        (Path(tmp.name) / "scratch/out/sub").mkdir(parents=True)
        for cache in ("true", "false"):
            with self.subTest(cache=cache):
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                     build["run"]],
                    cwd=tmp.name, capture_output=True, check=True,
                    env={"PATH": os.environ["PATH"], "RUNNER_TEMP": tmp.name,
                         "SUB_SANDBOX": "sub", "MASK_LEAN": "false",
                         "OLEAN_CACHE": cache})
                expected = [
                    "run", "anneal-verify", "--", "python3", "-I", "-B",
                    "/work/ci/checks/ws_build.py", "--sub-sandbox", "sub",
                    "--no-standalone-binaries"]
                if cache == "true":
                    expected += ["--base-cache-dir", "/scratch/olean-cache"]
                self.assertEqual(
                    (Path(tmp.name) / "args").read_text().splitlines(),
                    expected)

    def test_shards_of_a_job_are_complete(self) -> None:
        shards = {"audit-pass1": 4, "pinned-redb": 3,
                  "guard-mutation-extract": 5, "ws-test": 22}
        for name, job in self.jobs.items():
            matrix = job.get("strategy", {}).get("matrix", {})
            with self.subTest(job=name):
                self.assertEqual("shard" in matrix, name in shards)
                if name in shards:
                    total = shards[name]
                    expected = [f"{i}/{total}" for i in range(1, total + 1)]
                    if name == "pinned-redb":
                        expected = [
                            "ordered", "rebalance", "tagged", "mutator", "edits",
                            *expected,
                        ]
                    self.assertEqual(matrix["shard"], expected)
        self.assertEqual(
            self.jobs["audit-pass2"]["strategy"]["matrix"],
            {"part": ["audit", "canaries"]})

    def test_redb_requires_matching_verified_and_client_libraries(self) -> None:
        job = self.jobs["pinned-redb"]
        emit = job["steps"][-1]
        check = self.jobs["pinned-redb-compare"]["steps"][-1]
        self.assertEqual(emit["id"], "proofs")
        expected = ["mutator", "ordered", "verified", "edits", "rebalance", "tagged"]
        self.assertEqual(job["outputs"], {
            key: "${{ steps.proofs.outputs." + key + " }}" for key in expected})
        self.assertEqual(check["env"], {
            key.upper(): "${{ needs.pinned-redb.outputs." + key + " }}"
            for key in expected})

        def accepts(**reports: str) -> bool:
            result = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", check["run"]],
                env=reports, capture_output=True)
            return result.returncode == 0

        good = dict.fromkeys(check["env"], "a" * 64)
        good.update(MUTATOR="c" * 64, ORDERED="c" * 64)
        self.assertTrue(accepts(**good))
        for bad in ["", "a" * 63, "g" * 64]:
            self.assertFalse(accepts(**dict.fromkeys(good, bad)))
        for key in good:
            with self.subTest(key=key):
                self.assertFalse(accepts(**{**good, key: ""}))
                self.assertFalse(accepts(**{**good, key: "b" * 64}))


class PinnedRedbShardTests(unittest.TestCase):
    """The parts that `ci/scripts/run_pinned_redb.sh` makes of its tests."""

    def setUp(self) -> None:
        script = (ROOT / "ci/scripts/run_pinned_redb.sh").read_text("utf-8")
        self.program = script.split("<<'PY'\n")[1].split("\nPY\n")[0]
        start = script.index("check_pinned_listing() {")
        end = script.index("\n}", start) + 2
        self.check_names = script[start:end] + '\ncheck_pinned_listing "$1"'
        self.tests = re.findall(r'^    "(\w+)": \d+,$', self.program, re.M)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.listing = Path(tmp.name) / "listing"

    def part(self, shard: str, tests: list[str], *, reports=False) -> list[str]:
        self.listing.write_text(
            "".join(f"{test}: test\n" for test in tests) + "\n3 tests\n")
        done = subprocess.run(
            [sys.executable, "-I", "-B", "-", shard, str(self.listing)],
            input=self.program, capture_output=True, text=True,
            env={"ANNEAL_TEST_REDB_CI_REPORTS": "reports" if reports else ""})
        if done.returncode != 0:
            raise ValueError(done.stderr)
        return done.stdout.split()

    def test_fork_split_keeps_all_34_tests_and_adds_the_examples(self) -> None:
        import yaml
        jobs = yaml.safe_load(
            (ROOT / ".github/workflows/fork-ci.yml").read_text("utf-8")
        )["jobs"]
        shards = jobs["pinned-redb"]["strategy"]["matrix"]["shard"]
        parts = {s: self.part(s, self.tests, reports=True) for s in shards}
        separate = {
            "mutator": "verifies_pinned_redb_mutator",
            "ordered": "verifies_pinned_redb_update",
            "edits": "redb::ordered::edits::replay_edits",
            "rebalance": "redb::ordered::edits::replay_rebalance",
            "tagged": "redb::ordered::edits::replay_tagged_edits",
        }
        for shard, name in separate.items():
            self.assertEqual(parts[shard], [name])
            with self.assertRaisesRegex(ValueError, "invalid shard"):
                self.part(shard, self.tests)
        examples = set(separate.values()) - set(self.tests)
        point = next(p for p in parts.values() if "verifies_pinned_redb_point" in p)
        self.assertIn("checks_pinned_redb_builder_sizes", point)
        self.assertNotIn("verifies_pinned_redb_leaf_occupancy", point)
        self.assertNotIn([], parts.values())
        self.assertCountEqual(
            [test for part in parts.values() for test in part],
            [*self.tests, *examples])

    def test_renaming_a_proof_preserves_count_but_fails_the_gate(self) -> None:
        def accepted(tests):
            self.listing.write_text("".join(f"{name}: test\n" for name in tests))
            done = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                 self.check_names, "check", str(self.listing)], capture_output=True)
            return done.returncode == 0

        self.assertTrue(accepted(self.tests))
        for name in ["captures_pinned_redb_ordered",
                     *(f"verifies_pinned_redb_{op}" for op in
                       ("point", "range", "relocate", "mutator", "update"))]:
            with self.subTest(test=name):
                renamed = [t + "_other" if t == name else t for t in self.tests]
                self.assertFalse(accepted(renamed))

    def test_parts_hold_every_test_once(self) -> None:
        self.assertEqual(len(self.tests), 34)
        tests = [*self.tests, "verifies_pinned_redb_unlisted", "other_kind"]
        for total in range(1, 8):
            parts = [self.part(f"{i}/{total}", tests)
                     for i in range(1, total + 1)]
            with self.subTest(total=total):
                self.assertEqual(
                    sorted(test for part in parts for test in part),
                    sorted(tests))
                self.assertNotIn([], parts)
                for part in parts:
                    self.assertEqual("verifies_pinned_redb_mutator" in part,
                                     "verifies_pinned_redb_update" in part)

    def test_controller_pair_does_not_block_other_splits(self) -> None:
        pair = ["verifies_pinned_redb_mutator", "verifies_pinned_redb_update"]
        tests = [*pair, "verifies_a", "verifies_b"]
        parts = [self.part(f"{i}/3", tests) for i in range(1, 4)]
        self.assertCountEqual(parts, [pair, ["verifies_a"], ["verifies_b"]])
        for proof in pair:
            with self.assertRaisesRegex(ValueError, "both controller receipts"):
                self.part("1/1", [proof])
            with self.assertRaisesRegex(ValueError, "both controller receipts"):
                self.part("1/1", [*pair, proof])

    def test_part_holds_whole_kinds_where_it_can(self) -> None:
        kinds = [sorted({test.split("_")[0] for test in part})
                 for part in (self.part(f"{i}/4", self.tests)
                              for i in range(1, 5))]
        self.assertEqual(
            sorted(kinds),
            [["captures"], ["checks", "matches"], ["verifies"], ["verifies"]])

    def test_more_parts_than_tests_and_bad_shards(self) -> None:
        self.assertEqual(self.part("1/3", ["a_x"]), ["a_x"])
        self.assertEqual(self.part("3/3", ["a_x"]), [])
        for shard in ("0/3", "4/3", "1/0", "1", "a/b", "1/3 ", "-1/3"):
            with self.subTest(shard=shard):
                with self.assertRaises(ValueError):
                    self.part(shard, self.tests)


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
        self.assertEqual(self.run_main("plan", "--event", "push"), (code, out))
        for check in fork_plan.CHECKS:
            self.assertEqual(
                self.run_main("plan", "--event", "push", "--check", check),
                (0, "run=true\n"))
        for bad in (["--check", "lint-and-tools"], ["--check", "other"],
                    ["--base", "HEAD", "--event", "push"]):
            with self.assertRaises(SystemExit):
                self.run_main("plan", *bad)

    def test_inputs_prints_the_patterns_of_a_check(self) -> None:
        code, out = self.run_main("inputs", "guard-mutation-extract")
        self.assertEqual(code, 0)
        self.assertIn("trusted/rustc-capture/**", out.splitlines())
        self.assertNotIn("theory/**", out.splitlines())


if __name__ == "__main__":
    unittest.main()
