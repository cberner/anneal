#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Say which checks of `fork-ci.yml` a pull request has to run.

    ci/fork_plan.py plan [--base REV]
    ci/fork_plan.py inputs CHECK

`ci/checks.toml` lists for each check the paths that it reads: its
`input_paths`, the `context_paths` of its image, and the `input_paths` of its
data blobs. A check passes or fails by these files alone, so a pull request
that changes none of them gets the result that its base already has.
`fork-ci.yml` skips such a check. Most pull requests touch a part of the
tree, and the checks they skip are a large share of a run.

`plan` prints one `<check>=true` or `<check>=false` line for each check in
`CHECKS`, in the form that `$GITHUB_OUTPUT` takes. Without `--base` every
check runs; `fork-ci.yml` gives no base for a push to the trunk, so the trunk
still runs every check on every commit, and a path that is missing from a
list here shows there at the latest. With `--base REV`, a check runs if a
file that differs between REV and `HEAD` matches one of its paths, or one of
`ALWAYS`, the files that decide how every job runs. Every check also runs if
the changed files cannot be listed. `inputs` prints the patterns of one
check.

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
    "audit-pass1": {"manifest": ["audit-pass1"]},
    "audit-pass2": {"manifest": ["audit-pass2"]},
    "lint-and-tools": {"manifest": ["lint-and-tools"]},
    "guard-mutation-extract": {"manifest": ["guard-mutation-extract"]},
    "ws-test": {"manifest": ["ws-test"], "bundle": True},
    # `ci/scripts/run_pinned_redb.sh` builds the capture driver and runs a
    # test binary of the workspace, which verifies Lean proofs from `theory/`.
    "pinned-redb": {
        "manifest": ["ws-test"],
        "bundle": True,
        "extra": ["ci/scripts/run_pinned_redb.sh"],
    },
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
            out.append(".*")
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
    spec = CHECKS[check]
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


def plan(root: Path, base: str | None) -> tuple[dict[str, bool], str]:
    """Return which checks run, and why."""
    everything = {check: True for check in CHECKS}
    if base is None:
        return everything, "no base to compare with"
    try:
        manifest = load_manifest(root)
        inputs = {check: check_inputs(manifest, check) for check in CHECKS}
        changed = changed_files(root, base)
    except (OSError, ValueError, subprocess.CalledProcessError,
            tomllib.TOMLDecodeError) as error:
        return everything, f"cannot compare with {base}: {error}"
    for path in changed:
        if matches(list(ALWAYS), path):
            return everything, f"{path} decides how every job runs"
    needed = {check: any(matches(inputs[check], path) for path in changed)
              for check in CHECKS}
    return needed, f"{len(changed)} files differ from {base}"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    plan_parser = commands.add_parser("plan")
    plan_parser.add_argument("--base")
    inputs_parser = commands.add_parser("inputs")
    inputs_parser.add_argument("check", choices=sorted(CHECKS))
    args = parser.parse_args(argv)
    if args.command == "inputs":
        try:
            patterns = check_inputs(load_manifest(ROOT), args.check)
        except (OSError, ValueError, tomllib.TOMLDecodeError) as error:
            print(f"fork_plan: {error}", file=sys.stderr)
            return 2
        print("\n".join(patterns))
        return 0
    needed, reason = plan(ROOT, args.base or None)
    print(f"fork_plan: {reason}", file=sys.stderr)
    for check, run in needed.items():
        verb = "run " if run else "skip"
        print(f"fork_plan: {verb} {check}", file=sys.stderr)
        print(f"{output_name(check)}={'true' if run else 'false'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
