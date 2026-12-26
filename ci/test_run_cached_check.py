# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/run_cached_check.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
SCRIPT = CI_DIR / "run_cached_check.py"

# Variables that would change what Git or the script does in a test.
AMBIENT = ("CI", "GITHUB_ACTIONS", "ANNEAL_CHECK_CACHE_DIR", "XDG_CACHE_HOME")


class RunCachedCheckTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name).resolve()
        self.repo = base / "repo"
        self.cache = base / "cache"
        self.runs = base / "runs"
        self.repo.mkdir()
        self.env = {
            key: value for key, value in os.environ.items()
            if key not in AMBIENT and not key.startswith("GIT_")
        }
        self.env.update({
            "HOME": str(base / "home"),
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        })
        self.git("init", "--quiet")
        (self.repo / "input.txt").write_text("one\n", encoding="utf-8")
        self.git("add", "input.txt")
        self.git("commit", "--quiet", "-m", "First")

    def git(self, *args: str) -> str:
        proc = subprocess.run(
            ["git", "-C", str(self.repo), *args],
            check=True, capture_output=True, text=True, env=self.env,
        )
        return proc.stdout.strip()

    def check(
        self,
        *options: str,
        code: int = 0,
        env: dict[str, str] | None = None,
        command: list[str] | None = None,
        cwd: Path | None = None,
    ) -> subprocess.CompletedProcess[str]:
        """Run a check that appends a line to `self.runs` and exits `code`."""
        if command is None:
            body = (
                "import sys; open(sys.argv[1], 'a').write('run\\n'); "
                "sys.exit(int(sys.argv[2]))"
            )
            command = [sys.executable, "-c", body, str(self.runs), str(code)]
        return subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT),
             "--cache-dir", str(self.cache), *options, "--", *command],
            cwd=cwd or self.repo, capture_output=True, text=True,
            env={**self.env, **(env or {})},
        )

    def run_count(self) -> int:
        if not self.runs.exists():
            return 0
        return len(self.runs.read_text(encoding="utf-8").splitlines())

    def records(self) -> list[Path]:
        return sorted(self.cache.glob("*.json")) if self.cache.exists() else []

    def test_second_call_on_the_same_tree_reuses_the_pass(self) -> None:
        first = self.check("--name", "sample")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn("recorded the pass of `sample`", first.stderr)
        tree = self.git("rev-parse", "HEAD^{tree}")
        commit = self.git("rev-parse", "HEAD")

        second = self.check("--name", "sample")
        self.assertEqual(second.returncode, 0, second.stderr)
        self.assertEqual(self.run_count(), 1)
        self.assertIn(f"reusing the pass of `sample` on tree {tree}", second.stderr)
        self.assertIn(f"on commit {commit}", second.stderr)
        self.assertIn("not run again", second.stderr)

    def test_message_only_amend_reuses_and_names_the_commit_that_ran(self) -> None:
        self.check()
        ran_on = self.git("rev-parse", "HEAD")
        self.git("commit", "--quiet", "--amend", "-m", "Reworded")
        self.assertNotEqual(self.git("rev-parse", "HEAD"), ran_on)

        second = self.check()
        self.assertEqual(self.run_count(), 1)
        self.assertIn(f"on commit {ran_on}", second.stderr)

    def test_changed_tree_runs_again(self) -> None:
        self.check()
        (self.repo / "input.txt").write_text("two\n", encoding="utf-8")
        self.git("commit", "--quiet", "-am", "Second")
        self.check()
        self.assertEqual(self.run_count(), 2)
        self.assertEqual(len(self.records()), 2)

    def test_failure_is_returned_and_never_recorded(self) -> None:
        for _ in range(2):
            self.assertEqual(self.check(code=3).returncode, 3)
        self.assertEqual(self.run_count(), 2)
        self.assertEqual(self.records(), [])

    def test_different_commands_do_not_share_a_record(self) -> None:
        self.check()
        other = [sys.executable, "-c", "pass"]
        result = self.check(command=other)
        self.assertIn("recorded the pass", result.stderr)
        self.assertEqual(len(self.records()), 2)

    def test_nothing_is_recorded_without_an_earlier_record(self) -> None:
        (self.repo / "new.txt").write_text("new\n", encoding="utf-8")
        self.check()
        (self.repo / "new.txt").unlink()
        self.git("update-index", "--assume-unchanged", "input.txt")
        self.check()
        self.git("update-index", "--no-assume-unchanged", "input.txt")
        for var in ("CI", "GITHUB_ACTIONS"):
            self.check(env={var: "true"})
        self.assertEqual(self.run_count(), 4)
        self.assertEqual(self.records(), [])

    def test_command_that_commits_is_not_recorded(self) -> None:
        commit = ["git", "commit", "--quiet", "--allow-empty", "-m", "More"]
        moved = ["git", "rm", "--quiet", "input.txt"]
        both = ["sh", "-c", " ".join(moved) + " && git commit --quiet -m Gone"]
        self.assertEqual(self.check(command=commit).returncode, 0)
        self.assertEqual(len(self.records()), 1)  # Same tree: recorded.
        result = self.check(command=both)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("the command changed the checkout", result.stderr)
        self.assertEqual(len(self.records()), 1)

    def test_symlinked_cache_directory_in_the_checkout_is_refused(self) -> None:
        inside = self.repo / "target"
        inside.mkdir()
        link = self.cache.parent / "link"
        link.symlink_to(inside)
        result = self.check("--cache-dir", str(link))
        self.assertEqual(result.returncode, 2)
        self.assertIn("inside the checkout", result.stderr)
        self.assertEqual(self.run_count(), 0)

    def test_no_ci_check_calls_the_script(self) -> None:
        # CI must run every check, and its containers set neither `CI` nor
        # `GITHUB_ACTIONS`, so the script's own guard would not stop a reuse.
        root = CI_DIR.parent
        paths = [root / "ci" / "checks.toml"]
        for directory in (".github", "ci/checks", "ci/scripts", "ci/engine"):
            paths += [p for p in (root / directory).rglob("*") if p.is_file()]
        for path in paths:
            with self.subTest(path=path.relative_to(root)):
                text = path.read_bytes()
                self.assertNotIn(b"run_cached_check", text)

    def test_dirty_worktree_neither_reuses_nor_records(self) -> None:
        self.check()
        for path, text in (("input.txt", "edited\n"), ("new.txt", "new\n")):
            with self.subTest(path=path):
                before = self.run_count()
                (self.repo / path).write_text(text, encoding="utf-8")
                result = self.check()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("the worktree differs from `HEAD`", result.stderr)
                self.assertEqual(self.run_count(), before + 1)
                self.assertEqual(len(self.records()), 1)
                self.git("checkout", "--quiet", "--", "input.txt")
                (self.repo / "new.txt").unlink(missing_ok=True)

    def test_change_that_git_status_hides_neither_reuses_nor_records(self) -> None:
        self.check()
        for flag in ("--assume-unchanged", "--skip-worktree"):
            with self.subTest(flag=flag):
                before = self.run_count()
                self.git("update-index", flag, "input.txt")
                (self.repo / "input.txt").write_text("hidden\n", encoding="utf-8")
                self.assertEqual(self.git("status", "--porcelain"), "")
                result = self.check()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("the worktree differs from `HEAD`", result.stderr)
                self.assertEqual(self.run_count(), before + 1)
                self.assertEqual(len(self.records()), 1)
                self.git("update-index", flag.replace("--", "--no-"), "input.txt")
                self.git("checkout", "--quiet", "--", "input.txt")

    def test_command_that_changes_the_checkout_is_not_recorded(self) -> None:
        edit = [sys.executable, "-c", "open('input.txt', 'a').write('x\\n')"]
        result = self.check(command=edit)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("the command changed the checkout", result.stderr)
        self.assertEqual(self.records(), [])

    def test_command_directory_env_and_key_each_select_a_record(self) -> None:
        self.check("--env", "TOOL", env={"TOOL": "a"})
        self.check("--env", "TOOL", env={"TOOL": "a"})
        self.assertEqual(self.run_count(), 1)
        self.check("--env", "TOOL", env={"TOOL": "b"})
        self.assertEqual(self.run_count(), 2)
        self.check("--env", "TOOL")
        self.assertEqual(self.run_count(), 3)
        self.check("--key", "base-1")
        self.check("--key", "base-1")
        self.assertEqual(self.run_count(), 4)
        self.check("--key", "base-2")
        self.assertEqual(self.run_count(), 5)
        sub = self.repo / "sub"
        sub.mkdir()
        (sub / "file.txt").write_text("x\n", encoding="utf-8")
        self.git("add", "sub/file.txt")
        self.git("commit", "--quiet", "-m", "Sub")
        self.check()
        self.check(cwd=sub)
        self.assertEqual(self.run_count(), 7)

    def test_no_reuse_runs_again_and_keeps_the_record(self) -> None:
        self.check()
        result = self.check("--no-reuse")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.run_count(), 2)
        self.assertEqual(len(self.records()), 1)

    def test_ci_never_reuses_or_records(self) -> None:
        self.check()
        for var in ("CI", "GITHUB_ACTIONS"):
            with self.subTest(var=var):
                before = self.run_count()
                result = self.check(env={var: "true"})
                self.assertIn("CI runs every check", result.stderr)
                self.assertEqual(self.run_count(), before + 1)
        self.assertEqual(len(self.records()), 1)

    def test_history_checks_always_run(self) -> None:
        names = ("check_todo.sh", "pr_preflight.py", "check_pr_hygiene.py",
                 "mir_preflight_checks.py", "codex_review.py",
                 "run_anneal_check.sh", "lint_and_tools.py", "preflight.py",
                 "other.py")
        options = (*([[]] * 8), ["--diff-base", "main"])
        more = (("other.py", ["--base=main"]), ("other.py", ["--base", "main"]),
                ("other.py", ["--diff-b", "main"]), ("other.py", ["--bas=x"]))
        for name, extra in (*zip(names, options), *more):
            with self.subTest(name=name, extra=extra):
                script = self.cache.parent / name
                script.write_text(
                    f"open({str(self.runs)!r}, 'a').write('run\\n')\n",
                    encoding="utf-8",
                )
                before = self.run_count()
                for _ in range(2):
                    result = self.check(
                        command=[sys.executable, str(script), *extra])
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("history or a base branch", result.stderr)
                self.assertEqual(self.run_count(), before + 2)
        self.assertEqual(self.records(), [])
        # The same script is recorded once no option names a base.
        self.check(command=[sys.executable, str(self.cache.parent / "other.py")])
        self.assertEqual(len(self.records()), 1)

    def test_cache_directory_inside_the_checkout_is_refused(self) -> None:
        for inside in (self.repo, self.repo / "target" / "cache"):
            with self.subTest(inside=inside):
                result = subprocess.run(
                    [sys.executable, "-I", "-B", str(SCRIPT),
                     "--cache-dir", str(inside), "--", "true"],
                    cwd=self.repo, capture_output=True, text=True, env=self.env,
                )
                self.assertEqual(result.returncode, 2)
                self.assertIn("inside the checkout", result.stderr)
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_default_cache_directory_follows_the_environment(self) -> None:
        command = [sys.executable, "-I", "-B", str(SCRIPT), "--", "true"]
        xdg = self.cache.parent / "xdg"
        chosen = self.cache.parent / "chosen"
        for env, expected in (
            ({"XDG_CACHE_HOME": str(xdg)}, xdg / "anneal" / "check-cache"),
            ({"XDG_CACHE_HOME": str(xdg), "ANNEAL_CHECK_CACHE_DIR": str(chosen)},
             chosen),
        ):
            with self.subTest(expected=expected):
                result = subprocess.run(
                    command, cwd=self.repo, capture_output=True, text=True,
                    env={**self.env, **env},
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(len(list(expected.glob("*.json"))), 1)

    def test_record_that_is_not_a_pass_for_the_key_is_ignored(self) -> None:
        self.check()
        (path,) = self.records()
        good = json.loads(path.read_text(encoding="utf-8"))
        other_tree = {**good, "key": {**good["key"], "tree": "0" * 40}}
        for bad in (
            "not json",
            json.dumps([good]),
            json.dumps({**good, "exit_code": 1}),
            json.dumps(other_tree),
            json.dumps({k: v for k, v in good.items() if k != "commit"}),
        ):
            with self.subTest(bad=bad[:40]):
                path.write_text(bad, encoding="utf-8")
                before = self.run_count()
                result = self.check()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(self.run_count(), before + 1)
                self.assertEqual(json.loads(path.read_text(encoding="utf-8"))["key"],
                                 good["key"])

    def test_checkout_without_a_commit_runs_without_a_record(self) -> None:
        self.git("checkout", "--quiet", "--orphan", "empty")
        self.git("rm", "--quiet", "--cached", "input.txt")
        (self.repo / "input.txt").unlink()
        for _ in range(2):
            result = self.check()
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("`HEAD` names no commit", result.stderr)
        self.assertEqual(self.run_count(), 2)
        self.assertEqual(self.records(), [])

    def test_missing_command_and_checkout_are_usage_errors(self) -> None:
        missing = self.check(command=[str(self.repo / "no-such-program")])
        self.assertEqual(missing.returncode, 127)
        self.assertEqual(self.records(), [])
        outside = self.check(cwd=self.cache.parent)
        self.assertEqual(outside.returncode, 2)
        self.assertIn("not in a Git checkout", outside.stderr)
        self.assertEqual(self.run_count(), 0)
        empty = subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT), "--"],
            cwd=self.repo, capture_output=True, text=True, env=self.env,
        )
        self.assertEqual(empty.returncode, 2)


if __name__ == "__main__":
    unittest.main()
