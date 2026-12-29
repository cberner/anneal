#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Say which checks of `fork-ci.yml` a pull request has to run.

    ci/fork_plan.py plan [--base REV | --event NAME] [--check CHECK]
    ci/fork_plan.py inputs CHECK

`ci/checks.toml` lists for each check the paths that it reads: its
`input_paths`, the `context_paths` of its image, and the `input_paths` of its
data blobs. The upstream CI engine shows a check these files alone, so there
a pull request that changes none of them gets the result that its base
already has. `fork-ci.yml` skips such a check. Most pull requests touch a
part of the tree, and the checks they skip are a large share of a run.

A job of `fork-ci.yml` sees the whole checkout, so a list can lack a path
that the job reads. Three rules bound that. `lint-and-tools` scans the whole
tree for what no path may hold, so `fork-ci.yml` always runs it, and
`CHECKS` does not plan it. A changed path that no list names runs every
check. And the trunk runs every check on every commit, so what a list lacks
shows there at the latest.

`plan` prints one `<check>=true` or `<check>=false` line for each check in
`CHECKS`, in the form that `$GITHUB_OUTPUT` takes; with `--check` it prints
`run=true` or `run=false` for that check alone. With `--base REV`, a check
runs if a file that differs between REV and `HEAD` matches one of its paths.
Every check runs if such a file matches one of `ALWAYS`, the files that
decide how every job runs, or no pattern at all, or if the changed files
cannot be listed. Without a base every check runs.

`fork-ci.yml` passes `--event` with the name of the event that started the
run. For `pull_request`, `HEAD` is the merge of the pull request into its
base branch, and the base is its first parent. For any other event, and for
a `HEAD` that is no merge, there is no base, so a push to the trunk runs
every check. `inputs` prints the patterns of one check.

A pattern is a path relative to the repository root. `*` matches within one
component, `**` matches any number of components, and `?` one character.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = "ci/checks.toml"

# The files that decide how every job of `fork-ci.yml` runs.
ALWAYS = (
    ".dockerignore",
    ".github/workflows/fork-ci.yml",
    "ci/checks.toml",
    "ci/checks/**",
    "ci/docker/**",
    "ci/fork_image.py",
    "ci/fork_plan.py",
    "ci/pins/**",
    "ci/scripts/**",
    "ci/test-profile.toml",
)

# The checks that `fork-ci.yml` plans, each with the checks of `ci/checks.toml`
# whose paths it reads, the workspace bundle if it needs one, and the paths
# that only the fork's job reads.
CHECKS: dict[str, dict[str, Any]] = {
    # The audit's Cargo boundary walks these trees for build scripts, Cargo
    # configuration and manifests that the workspace does not name.
    "audit-pass1": {
        "manifest": ["audit-pass1"],
        "extra": ["crates/**", "tests/**", "tools/**", "trusted/**"],
    },
    "audit-pass2": {"manifest": ["audit-pass2"]},
    "guard-mutation-extract": {"manifest": ["guard-mutation-extract"]},
    "ws-test": {"manifest": ["ws-test"], "bundle": True},
    # `ci/scripts/run_pinned_redb.sh` builds the capture driver and runs a
    # test binary of the workspace, which verifies Lean proofs from `theory/`.
    # The shard that captures the ordered API also checks the MIR evaluator.
    "pinned-redb": {
        "manifest": ["ws-test"],
        "bundle": True,
        "extra": ["ci/scripts/run_pinned_redb.sh", "tools/anneal-mir-eval/**"],
    },
}

# `fork-ci.yml` always runs this check, so no line of the plan is for it. A
# path that only its list names runs no other check.
UNPLANNED: dict[str, dict[str, Any]] = {
    "lint-and-tools": {"manifest": ["lint-and-tools"]},
}


def output_name(check: str) -> str:
    """The name of a check's line; a job output cannot hold a hyphen."""
    return check.replace("-", "_")


def pattern_regex(pattern: str) -> re.Pattern[str]:
    """Compile a path pattern of `ci/checks.toml`."""
    out = []
    i = 0
    while i < len(pattern):
        if pattern.startswith("**/", i):
            out.append("(?:[^/]+/)*")
            i += 3
        elif pattern.startswith("**", i):
            out.append(r"[\s\S]*")
            i += 2
        elif pattern[i] == "*":
            out.append("[^/]*")
            i += 1
        elif pattern[i] == "?":
            out.append("[^/]")
            i += 1
        else:
            out.append(re.escape(pattern[i]))
            i += 1
    return re.compile("".join(out))


def matches(patterns: list[str], path: str) -> bool:
    return any(pattern_regex(p).fullmatch(path) for p in patterns)


def strings(value: Any, where: str) -> list[str]:
    if not (isinstance(value, list) and value
            and all(isinstance(item, str) and item for item in value)):
        raise ValueError(f"{MANIFEST}: {where} is not a list of paths")
    return list(value)


def check_inputs(manifest: dict[str, Any], check: str) -> list[str]:
    """Return every pattern that decides whether `check` has to run."""
    spec = {**CHECKS, **UNPLANNED}[check]
    patterns = set(ALWAYS) | set(spec.get("extra", []))
    try:
        envs, blobs = manifest["envs"], manifest["data_blobs"]

        def context(env: str) -> list[str]:
            return strings(envs[env]["context_paths"], f"{env}.context_paths")

        for name in spec["manifest"]:
            entry = manifest["checks"][name]
            patterns.update(
                strings(entry["input_paths"], f"{name}.input_paths"))
            patterns.update(context(entry["env"]))
            for blob in entry.get("data_blobs", []):
                patterns.update(strings(
                    blobs[blob]["input_paths"], f"{blob}.input_paths"))
                patterns.update(context(blobs[blob]["env"]))
        if spec.get("bundle"):
            bundle = manifest["stage1"]["ws_bundle"]
            patterns.update(context(bundle["env"]))
            for sandbox in bundle["sub_sandboxes"]:
                for key in ("key_inputs", "read_inputs"):
                    patterns.update(
                        strings(sandbox[key], f"{sandbox['id']}.{key}"))
    except (KeyError, TypeError) as error:
        raise ValueError(
            f"{MANIFEST}: no inputs for {check}: {error!r}") from error
    return sorted(patterns)


def load_manifest(root: Path) -> dict[str, Any]:
    with open(root / MANIFEST, "rb") as handle:
        return tomllib.load(handle)


def changed_files(root: Path, base: str) -> list[str]:
    """List the files that differ between `base` and `HEAD`."""
    if not re.fullmatch(r"[0-9A-Za-z][0-9A-Za-z^~_./-]*", base):
        raise ValueError(f"invalid base revision: {base!r}")
    result = subprocess.run(
        ["git", "diff", "--name-only", "--no-renames", "-z",
         "--end-of-options", base, "HEAD"],
        cwd=root, check=True, capture_output=True)
    return [name.decode("utf-8", "surrogateescape")
            for name in result.stdout.split(b"\0") if name]


def plan_for(
        manifest: dict[str, Any], changed: list[str],
) -> tuple[dict[str, bool], str]:
    """Return which checks run for the `changed` files, and why."""
    everything = {check: True for check in CHECKS}
    inputs = {check: check_inputs(manifest, check) for check in CHECKS}
    known = sorted({pattern for check in UNPLANNED
                    for pattern in check_inputs(manifest, check)})
    needed = {check: False for check in CHECKS}
    for path in changed:
        if matches(list(ALWAYS), path):
            return everything, f"{path!r} decides how every job runs"
        wanted = [check for check in CHECKS if matches(inputs[check], path)]
        if not wanted and not matches(known, path):
            return everything, f"no check lists {path!r}"
        needed.update({check: True for check in wanted})
    return needed, f"{len(changed)} files differ"


def plan(root: Path, base: str | None) -> tuple[dict[str, bool], str]:
    """Return which checks run for the difference of `HEAD` from `base`."""
    everything = {check: True for check in CHECKS}
    if base is None:
        return everything, "no base to compare with"
    try:
        needed, reason = plan_for(
            load_manifest(root), changed_files(root, base))
    except (OSError, ValueError, subprocess.CalledProcessError,
            tomllib.TOMLDecodeError) as error:
        return everything, f"cannot compare with {base}: {error}"
    return needed, f"{reason} from {base}"


def event_base(root: Path, event: str) -> str | None:
    """Return the base of the run that `event` started, if it has one."""
    if event != "pull_request":
        return None
    merge = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", "HEAD^2"],
        cwd=root, capture_output=True, check=False)
    return "HEAD^1" if merge.returncode == 0 else None


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    plan_parser = commands.add_parser("plan")
    base = plan_parser.add_mutually_exclusive_group()
    base.add_argument("--base")
    base.add_argument("--event")
    plan_parser.add_argument("--check", choices=sorted(CHECKS))
    inputs_parser = commands.add_parser("inputs")
    inputs_parser.add_argument(
        "check", choices=sorted({**CHECKS, **UNPLANNED}))
    args = parser.parse_args(argv)
    if args.command == "inputs":
        try:
            patterns = check_inputs(load_manifest(ROOT), args.check)
        except (OSError, ValueError, tomllib.TOMLDecodeError) as error:
            print(f"fork_plan: {error}", file=sys.stderr)
            return 2
        print("\n".join(patterns))
        return 0
    if args.event is not None:
        args.base = event_base(ROOT, args.event)
    needed, reason = plan(ROOT, args.base or None)
    print(f"fork_plan: {reason}", file=sys.stderr)
    for check, run in needed.items():
        verb = "run " if run else "skip"
        print(f"fork_plan: {verb} {check}", file=sys.stderr)
        if args.check is None:
            print(f"{output_name(check)}={'true' if run else 'false'}")
    if args.check is not None:
        print(f"run={'true' if needed[args.check] else 'false'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
