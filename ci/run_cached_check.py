#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Run a local check once per tracked tree.

    ci/run_cached_check.py [--name NAME] [--env VAR]... [--key VALUE]... \\
        -- COMMAND [ARG]...

Runs COMMAND and, if it passes, records the pass under the Git tree of `HEAD`.
A later call with the same tree, command and working directory prints that
record and exits 0 without running COMMAND. A commit whose message alone
changed has the same tree, and so does a commit that a rebase recreated
without changing its files, so neither repeats a check that has passed.

Use it only for a check whose result depends on nothing but the tracked files.
The tree does not cover:

- Commit messages, history and other commits. A check of those must run on
  every new commit. This script always runs a command that names one of the
  scripts in `HISTORY_CHECKS` or has a `--base` or `--diff-base` option. It
  cannot tell that any other command runs such a check, so do not pass it one.
- The toolchain and the environment. Name each variable that selects a tool
  with `--env`, and pass anything else the result depends on, such as a
  tool's version, with `--key`.
- Files that Git ignores, such as build outputs.

A record is a note that this machine's user wrote for themselves. It is not a
receipt of `anneal-ci` and no merge gate accepts it. Anything that can write
to the cache directory can forge a record, so do not rely on one after
running code that you do not trust outside a sandbox. Whoever reports a
reused pass in a review must say that the check was not run again; the line
that this script prints names the tree, the commit and the time of the run it
reuses.

The script neither reuses nor records a pass:

- when the worktree differs from `HEAD`, before the command or after it:
  uncommitted changes, untracked files, or files that the index marks
  `assume-unchanged` or `skip-worktree`, whose changes Git does not report, or
- when `CI` or `GITHUB_ACTIONS` is set. The containers in which CI runs its
  checks set neither variable; there, no check calls this script, as
  `ci/test_run_cached_check.py` verifies.

With `--no-reuse` it runs the command and records a pass as usual.

Records live in `--cache-dir`, else in `ANNEAL_CHECK_CACHE_DIR`, else in
`$XDG_CACHE_HOME/anneal/check-cache` (`~/.cache` by default). The directory
must lie outside the checkout.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time
from typing import Any

SCHEMA = "anneal-check-cache/v1"

# Checks of commit messages, history or a base branch, none of which the tree
# of `HEAD` determines, and the scripts that run them.
HISTORY_CHECKS = frozenset({
    "check_pr_hygiene.py",
    "check_todo.sh",
    "codex_review.py",
    "lint_and_tools.py",
    "mir_preflight_checks.py",
    "pr_preflight.py",
    "preflight.py",
    "run_anneal_check.sh",
})

# Options with which a check compares `HEAD` against another commit.
BASE_OPTIONS = ("--base", "--diff-base")

# Keep hooks and file-system monitors of the checkout from running.
GIT = ("git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false")


def note(message: str) -> None:
    print(f"run_cached_check: {message}", file=sys.stderr, flush=True)


def git(root: Path, *args: str) -> str:
    """Return the output of a Git command that must succeed."""
    proc = subprocess.run(
        [*GIT, "-C", str(root), *args],
        check=True, capture_output=True, text=True,
    )
    return proc.stdout


def repo_root(cwd: Path) -> Path:
    return Path(git(cwd, "rev-parse", "--show-toplevel").strip()).resolve()


def head_tree(root: Path) -> str:
    return git(root, "rev-parse", "--verify", "HEAD^{tree}").strip()


def head_commit(root: Path) -> str:
    return git(root, "rev-parse", "--verify", "HEAD^{commit}").strip()


def is_clean(root: Path) -> bool:
    """Whether the worktree holds the tree of `HEAD` and ignored files only."""
    status = git(
        root, "status", "--porcelain=v1", "--untracked-files=all",
        "--ignore-submodules=none",
    )
    if status != "":
        return False
    # `git status` does not report a change to a file that the index marks
    # `assume-unchanged` or `skip-worktree`. `ls-files -v` tags every other
    # tracked file `H`.
    tags = git(root, "ls-files", "-v", "-z")
    return all(entry.startswith("H ") for entry in tags.split("\0") if entry)


def reads_history(command: list[str]) -> bool:
    """Whether the command's result depends on more than the tree of `HEAD`."""
    for arg in command:
        if Path(arg).name in HISTORY_CHECKS:
            return True
        # `argparse` accepts an unambiguous prefix of a long option.
        option = arg.split("=", 1)[0]
        if len(option) > 2 and any(o.startswith(option) for o in BASE_OPTIONS):
            return True
    return False


def cache_dir(arg: Path | None, env: dict[str, str]) -> Path:
    if arg is not None:
        return arg
    if value := env.get("ANNEAL_CHECK_CACHE_DIR"):
        return Path(value)
    base = env.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(base) / "anneal" / "check-cache"


def key_input(
    tree: str,
    argv: list[str],
    cwd: str,
    env: dict[str, str | None],
    extra: list[str],
) -> dict[str, Any]:
    """Everything that selects a record, in the form the record stores."""
    return {
        "schema": SCHEMA,
        "tree": tree,
        "argv": argv,
        "cwd": cwd,
        "env": env,
        "extra": extra,
    }


def record_path(directory: Path, key: dict[str, Any]) -> Path:
    canonical = json.dumps(key, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return directory / f"{digest}.json"


def load_record(path: Path, key: dict[str, Any]) -> dict[str, Any] | None:
    """Return the record at `path` if it is a pass for exactly `key`."""
    try:
        record = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(record, dict) or record.get("key") != key:
        return None
    if record.get("exit_code") != 0:
        return None
    fields = (("commit", str), ("started_at", str), ("duration_secs", int))
    if any(not isinstance(record.get(name), kind) for name, kind in fields):
        return None
    return record


def store_record(path: Path, record: dict[str, Any]) -> None:
    """Write the record so that a reader sees all of it or none of it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp-", suffix=".json")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as out:
            json.dump(record, out, sort_keys=True, indent=2)
            out.write("\n")
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run a local check once per tracked tree.",
    )
    parser.add_argument(
        "--name",
        help="Label for the check in messages (default: the command).",
    )
    parser.add_argument(
        "--env", action="append", default=[], metavar="VAR",
        help="Environment variable whose value the result depends on.",
    )
    parser.add_argument(
        "--key", action="append", default=[], metavar="VALUE",
        help="Any other value the result depends on, such as a base commit.",
    )
    parser.add_argument(
        "--cache-dir", type=Path,
        help="Directory for records, outside the checkout.",
    )
    parser.add_argument(
        "--no-reuse", action="store_true",
        help="Run the command even if a pass is recorded.",
    )
    parser.add_argument(
        "command", nargs=argparse.REMAINDER, metavar="-- COMMAND [ARG]...",
    )
    args = parser.parse_args(argv)
    if args.command[:1] == ["--"]:
        args.command = args.command[1:]
    if not args.command:
        parser.error("expected a command after `--`")
    return args


def run_command(command: list[str]) -> int:
    """Run the command and return its exit status as a shell would."""
    try:
        code = subprocess.run(command, check=False).returncode
    except OSError as error:
        note(f"cannot run {command[0]!r}: {error}")
        return 127
    return 128 - code if code < 0 else code


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    command: list[str] = args.command
    name = args.name or shlex.join(command)
    env = dict(os.environ)
    cwd = Path.cwd().resolve()
    try:
        root = repo_root(cwd)
    except (OSError, subprocess.CalledProcessError):
        note("not in a Git checkout")
        return 2
    directory = cache_dir(args.cache_dir, env).resolve()
    if directory == root or root in directory.parents:
        note(f"the cache directory {directory} is inside the checkout")
        return 2

    # Decide whether a record may stand in for a run, and whether a pass may
    # be recorded. Each reason ends both.
    reason = None
    if env.get("CI") or env.get("GITHUB_ACTIONS"):
        reason = "CI runs every check"
    elif reads_history(command):
        reason = "the check reads commit messages, history or a base branch"
    elif not is_clean(root):
        reason = "the worktree differs from `HEAD`"
    else:
        try:
            tree = head_tree(root)
            relative_cwd = cwd.relative_to(root).as_posix()
        except subprocess.CalledProcessError:
            reason = "`HEAD` names no commit"
        except ValueError:
            reason = "the working directory is outside the worktree"
    if reason is not None:
        note(f"running `{name}` without a record: {reason}")
        return run_command(command)

    key = key_input(
        tree,
        command,
        relative_cwd,
        {var: env.get(var) for var in sorted(set(args.env))},
        sorted(set(args.key)),
    )
    path = record_path(directory, key)
    if not args.no_reuse:
        record = load_record(path, key)
        if record is not None:
            note(
                f"reusing the pass of `{name}` on tree {tree}: it ran at "
                f"{record['started_at']} on commit {record['commit']} and "
                f"took {record['duration_secs']} s; not run again"
            )
            return 0

    commit = head_commit(root)
    started_at = datetime.datetime.now(datetime.timezone.utc)
    start = time.monotonic()
    code = run_command(command)
    duration = round(time.monotonic() - start)
    if code != 0:
        return code
    # The command may have changed files or moved `HEAD`.
    if not is_clean(root) or head_tree(root) != tree:
        note(f"not recording `{name}`: the command changed the checkout")
        return 0
    store_record(path, {
        "key": key,
        "name": name,
        "commit": commit,
        "started_at": started_at.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "duration_secs": duration,
        "exit_code": 0,
    })
    note(f"recorded the pass of `{name}` on tree {tree} ({duration} s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
