#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Find what a trunk run already built for fork CI: an image, Lean modules.

    ci/fork_image.py key ENV
    ci/fork_image.py paths ENV
    ci/fork_image.py fetch ENV --out FILE
    ci/fork_image.py olean-name
    ci/fork_image.py fetch-oleans --out FILE
    ci/fork_image.py import-args CONFIG

`fork-ci.yml` builds each job's image from `ci/docker/<ENV>.Dockerfile`.
Every build downloads toolchains, so many jobs at once are slow and now and
then one download fails. `fork-images.yml` therefore builds each image on the
trunk branch and uploads its files as an artifact, a squashfs tree that a job
mounts, and `ci/scripts/fork_container.sh` asks this script for it before it
builds.

`key` prints a digest of everything in the checkout that the image is built
from: the Dockerfile, the files it copies from the build context, and the two
scripts that build and select images. `paths` prints those files. The
artifact of an image is named after its key, so a checkout that changes any of
these files finds no artifact and builds the image itself. The key does not
cover what a build downloads without a pinned digest, such as Ubuntu packages.
`fork-images.yml` rebuilds the images every week, and an artifact expires
after a month.

`fetch` downloads the newest such artifact, but only from a run that

- belongs to this repository and names its trunk branch,
- ran `fork-images.yml`,
- was started by a push, a schedule or a manual dispatch, and
- has succeeded.

A pull request can upload an artifact with any name, and its run shows the
pull request's branch or the `pull_request` event, so `fetch` does not take
it. Whoever may push to this repository is trusted: they can start such a
run, also from a tag that has the trunk's name, just as they can push to the
trunk. This is why the images are artifacts and not entries of the Actions
cache: a cache entry that one head of a pull request writes is served to its
later heads, and nothing tells which head wrote it.

`fetch` exits 0 after it has written FILE, and 3 when there is no such
artifact or GitHub cannot be reached; the caller then builds the image. It
reads the token from `FORK_IMAGE_TOKEN`, and the repository, its ID and the
API address from the variables that GitHub Actions sets. A fetch normally
makes three API requests, and one more for each newer run that it does not
take, of the thousand an hour that a workflow token may make in a
repository; past that limit jobs build their images.

`fetch-oleans` downloads, by the same rules, the cache of compiled Lean
modules that the newest passing trunk run of `fork-ci.yml` uploaded, as the
archive that the run packed. The `bundled-oleans` job of a pull request
gives the unpacked cache to `ci/prebuild_bundled_oleans.py`, which takes a
module from it only if the module's source, its imports and the toolchain
have the digests that the cache records, and compiles every other module.
Those digests do not cover how a module is compiled, so `olean-name`, the
name of the artifact, ends with a digest of the scripts that compile: a
checkout that changes one of them finds no cache. The name does not depend
on the Lean sources, because a cache of older sources still holds most
modules. What the cache holds is trusted as the run is: the compiled files
are checked against the cache's own record, not compiled again. A run
uploads its cache before its tests end, so the newest cache often belongs
to a run that has not passed yet, and an older one is taken. `fetch-oleans`
exits 3 when there is no cache; the job then compiles every module.

`import-args` prints the `docker import` options that give an image made of
the tree's files the environment and working directory of the image that was
saved, which CONFIG records. Each option ends with a NUL character.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from typing import Any
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent.parent
ENV_RE = re.compile(r"^anneal-[a-z0-9-]+$")
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
KEY_VERSION = "fork-image/v2"
# The scripts that decide how an image is built and which one is loaded.
SCRIPTS = ("ci/fork_image.py", "ci/scripts/fork_container.sh")
TRUNK_BRANCH = "my_fork"
IMAGE_WORKFLOW = ".github/workflows/fork-images.yml"
CI_WORKFLOW = ".github/workflows/fork-ci.yml"
# The cache of compiled Lean modules that a trunk run of `fork-ci.yml` uploads.
OLEAN_ARTIFACT = "fork-olean-cache"
OLEAN_MEMBER = "olean-cache.tar.zst"
OLEAN_KEY_VERSION = "fork-olean-cache/v1"
# The scripts that decide how the modules are compiled and which are reused,
# with every module of `ci/` that one of them imports.
OLEAN_SCRIPTS = (
    "ci/anneal_ci_lib.py",
    "ci/checks/_common.py",
    "ci/checks/_olean_builder.py",
    "ci/checks/ws_build.py",
    "ci/prebuild_bundled_oleans.py",
    "ci/workflow_yaml.py",
)
# The events of a run that someone with push access started. Not among
# them: `pull_request`, which a fork can cause.
TRUSTED_EVENTS = frozenset({"push", "schedule", "workflow_dispatch"})
# Runs to look at before giving up. For an image the newest trunk run
# normally matches; for Lean modules the newest runs may still be running.
MAX_CANDIDATES = 5
MAX_IMAGE_BYTES = 16 * 1024**3
TIMEOUT_SECS = 60
NO_IMAGE = 3


class NoImage(Exception):
    """A trunk run built nothing that can be trusted; the caller builds."""


def dockerfile(env_name: str) -> str:
    if not ENV_RE.fullmatch(env_name):
        raise ValueError(f"invalid environment name: {env_name!r}")
    return f"ci/docker/{env_name}.Dockerfile"


def instructions(text: str) -> list[list[str]]:
    """Split a Dockerfile into instructions, each a list of words."""
    logical: list[str] = []
    pending = ""
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("#"):
            # This directive changes the line-continuation character.
            if re.match(r"#\s*escape\s*=", stripped, re.IGNORECASE):
                raise ValueError("the `escape` directive is not supported")
            continue
        if stripped.endswith("\\"):
            pending += stripped[:-1] + " "
            continue
        if not stripped and pending:
            continue  # Docker skips an empty line inside an instruction.
        pending += stripped
        if pending:
            logical.append(pending)
        pending = ""
    if pending:
        logical.append(pending)
    return [line.split() for line in logical]


def context_files(env_name: str, root: Path = ROOT) -> list[str]:
    """Return the checkout files that the image of `env_name` is built from.

    Raises `ValueError` for a Dockerfile whose use of the build context this
    function cannot enumerate; such an image has no key.
    """
    name = dockerfile(env_name)
    files = {name, *SCRIPTS}
    text = (root / name).read_text(encoding="utf-8")
    try:
        parsed = instructions(text)
    except ValueError as error:
        raise ValueError(f"{name}: {error}") from error
    for words in parsed:
        keyword = words[0].upper()
        if keyword in ("ADD", "ONBUILD"):
            raise ValueError(f"{name}: `{keyword}` is not supported")
        if any(word.startswith("--mount") for word in words):
            raise ValueError(f"{name}: `--mount` is not supported")
        if keyword != "COPY":
            continue
        flags = [word for word in words[1:] if word.startswith("--")]
        if any(flag.startswith("--from=") for flag in flags):
            continue  # Copies from another stage, not from the checkout.
        sources = [word for word in words[1:] if not word.startswith("--")][:-1]
        if not sources:
            raise ValueError(f"{name}: `COPY` without a source")
        files.update(sources)
    for rel in sorted(files):
        path = root / rel
        if (re.search(r"[*?\[\]$]", rel) or Path(rel).is_absolute()
                or ".." in Path(rel).parts
                or path.is_symlink() or not path.is_file()):
            raise ValueError(f"{name}: not a plain file in the checkout: {rel}")
    return sorted(files)


def image_key(env_name: str, root: Path = ROOT) -> str:
    digest = hashlib.sha256(KEY_VERSION.encode())
    for rel in context_files(env_name, root):
        content = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        digest.update(f"\0{rel}\0{content}".encode())
    return digest.hexdigest()[:32]


def olean_artifact_name(root: Path = ROOT) -> str:
    """The name of the cache of Lean modules that this checkout may use."""
    digest = hashlib.sha256(OLEAN_KEY_VERSION.encode())
    for rel in OLEAN_SCRIPTS:
        path = root / rel
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"not a plain file in the checkout: {rel}")
        content = hashlib.sha256(path.read_bytes()).hexdigest()
        digest.update(f"\0{rel}\0{content}".encode())
    return f"{OLEAN_ARTIFACT}-{digest.hexdigest()[:32]}"


def artifact_name(env_name: str, key: str) -> str:
    return f"fork-tree-{env_name}-{key}"


class NoRedirect(urllib.request.HTTPRedirectHandler):
    """Report a redirect as an error instead of following it."""

    def redirect_request(self, *args: Any, **kwargs: Any) -> None:
        return None


class GitHub:
    """The few read-only API calls that `fetch` needs."""

    def __init__(self, api_url: str, repo: str, token: str) -> None:
        if not REPO_RE.fullmatch(repo):
            raise NoImage(f"invalid repository name: {repo!r}")
        self.base = f"{api_url.rstrip('/')}/repos/{repo}"
        self.token = token
        # No request that carries the token follows a redirect, which could
        # lead to another host.
        self.opener = urllib.request.build_opener(NoRedirect)

    def request(self, path: str) -> Any:
        return urllib.request.Request(f"{self.base}{path}", headers={
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {self.token}",
        })

    def json(self, path: str) -> Any:
        with self.opener.open(
                self.request(path), timeout=TIMEOUT_SECS) as response:
            return json.load(response)

    def download(self, artifact_id: int, out: Path) -> None:
        """Save the artifact's zip archive to `out`."""
        # GitHub answers with a redirect to a signed storage address, which
        # is fetched without the token.
        request = self.request(f"/actions/artifacts/{artifact_id}/zip")
        try:
            self.opener.open(request, timeout=TIMEOUT_SECS).close()
        except urllib.error.HTTPError as error:
            location = error.headers.get("Location")
            if error.code not in (302, 303, 307) or not location:
                raise
        else:
            raise NoImage("the artifact download did not redirect")
        # Plain HTTP only where the API itself is, as in the tests.
        schemes = {"https", urllib.parse.urlsplit(self.base).scheme}
        if urllib.parse.urlsplit(location).scheme not in schemes:
            raise NoImage("the artifact download redirects to another scheme")
        storage = urllib.request.Request(location)
        with urllib.request.urlopen(
                storage, timeout=TIMEOUT_SECS) as response, \
                open(out, "wb") as archive:
            copy_limited(response, archive)


def copy_limited(source: Any, target: Any) -> None:
    total = 0
    while chunk := source.read(1024 * 1024):
        total += len(chunk)
        if total > MAX_IMAGE_BYTES:
            raise NoImage("the artifact is larger than expected")
        target.write(chunk)


def trusted_run(run: Any, repo_id: int,
                workflow: str = IMAGE_WORKFLOW) -> bool:
    """Whether a trunk run of `workflow` in this repository passed."""
    try:
        return (
            run["repository"]["id"] == repo_id
            and run["head_repository"]["id"] == repo_id
            and run["head_branch"] == TRUNK_BRANCH
            and run["event"] in TRUSTED_EVENTS
            and run["path"] == workflow
            and run["status"] == "completed"
            and run["conclusion"] == "success"
        )
    except (KeyError, TypeError):
        return False


def select_artifact(github: GitHub, name: str, repo_id: int,
                    workflow: str = IMAGE_WORKFLOW) -> int:
    """Return the ID of the newest artifact `name` from a trusted run."""
    query = urllib.parse.urlencode({"name": name, "per_page": 100})
    listed = github.json(f"/actions/artifacts?{query}")["artifacts"]
    candidates = []
    for artifact in listed:
        run = artifact.get("workflow_run") or {}
        if (artifact.get("name") == name and artifact.get("expired") is False
                and run.get("repository_id") == repo_id
                and run.get("head_repository_id") == repo_id
                and run.get("head_branch") == TRUNK_BRANCH
                and type(artifact.get("id")) is int
                and type(run.get("id")) is int):
            candidates.append(artifact)
    candidates.sort(key=lambda a: str(a.get("created_at")), reverse=True)
    for artifact in candidates[:MAX_CANDIDATES]:
        # The listing does not say which event or workflow started the run.
        try:
            run = github.json(
                f"/actions/runs/{artifact['workflow_run']['id']}")
        except (OSError, ValueError):
            continue
        if trusted_run(run, repo_id, workflow):
            return artifact["id"]
    raise NoImage(f"no trunk run has built {name}")


def extract_member(archive: Path, member: str, out: Path) -> None:
    """Write the one file that the artifact's archive holds to `out`."""
    with zipfile.ZipFile(archive) as bundle:
        if bundle.namelist() != [member]:
            raise NoImage(f"the artifact does not hold exactly {member}")
        with bundle.open(member) as source, open(out, "wb") as target:
            copy_limited(source, target)


def import_args(config: Any) -> list[str]:
    """Return the `docker import` options that restore an image's settings.

    `config` is the `Config` of the image, as `docker image inspect` prints
    it. `fork_container.sh` imports the image's files, which carry neither
    the environment nor the working directory. A value with `$`, which
    `docker import` would expand, or with a character outside printable
    ASCII is refused, so that no value changes on the way.
    """
    if not isinstance(config, dict):
        raise ValueError("the image configuration is not an object")
    args = []
    env = config.get("Env") or []
    if not isinstance(env, list):
        raise ValueError("the image's environment is not a list")
    for item in env:
        match = re.fullmatch(
            r"([A-Za-z_][A-Za-z0-9_]*)=([ !-#%-~]*)", str(item))
        if not match or not isinstance(item, str):
            raise ValueError(f"unsupported environment entry: {item!r}")
        args += ["--change", f"ENV {match[1]}={json.dumps(match[2])}"]
    workdir = config.get("WorkingDir") or ""
    if not isinstance(workdir, str) or re.search(r"[^ !-#%-~]", workdir):
        raise ValueError(f"unsupported working directory: {workdir!r}")
    if workdir:
        args += ["--change", f"WORKDIR {json.dumps(workdir)}"]
    for key in ("Entrypoint", "User", "Volumes", "Shell", "OnBuild"):
        if config.get(key):
            raise ValueError(f"the image sets {key}, which is not restored")
    return args


def fetch(env_name: str, out: Path, env: dict[str, str]) -> None:
    """Write the image of `env_name` that a trunk run built to `out`."""
    try:
        name = artifact_name(env_name, image_key(env_name))
    except (OSError, ValueError) as error:
        raise NoImage(f"the image has no key: {error}") from error
    fetch_member(name, f"{env_name}.squashfs", IMAGE_WORKFLOW, out, env)


def fetch_oleans(out: Path, env: dict[str, str]) -> None:
    """Write the archive of the trunk's cache of Lean modules to `out`."""
    try:
        name = olean_artifact_name()
    except (OSError, ValueError) as error:
        raise NoImage(f"the cache has no name: {error}") from error
    fetch_member(name, OLEAN_MEMBER, CI_WORKFLOW, out, env)


def fetch_member(name: str, member: str, workflow: str, out: Path,
                 env: dict[str, str]) -> None:
    """Write the file in the newest artifact `name` of a trusted run."""
    token = env.get("FORK_IMAGE_TOKEN", "")
    repo = env.get("GITHUB_REPOSITORY", "")
    repo_id = env.get("GITHUB_REPOSITORY_ID", "")
    if not token or not repo or not repo_id.isascii() or not repo_id.isdigit():
        raise NoImage("`FORK_IMAGE_TOKEN`, `GITHUB_REPOSITORY` or "
                      "`GITHUB_REPOSITORY_ID` is not set")
    github = GitHub(env.get("GITHUB_API_URL", "https://api.github.com"),
                    repo, token)
    archive = out.with_name(out.name + ".zip")
    try:
        artifact_id = select_artifact(github, name, int(repo_id), workflow)
        github.download(artifact_id, archive)
        extract_member(archive, member, out)
    except (OSError, ValueError, KeyError, TypeError,
            zipfile.BadZipFile) as error:
        out.unlink(missing_ok=True)
        raise NoImage(f"cannot fetch {name}: {error}") from error
    except NoImage:
        out.unlink(missing_ok=True)
        raise
    finally:
        archive.unlink(missing_ok=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("key", "paths", "fetch"):
        sub = commands.add_parser(command)
        sub.add_argument("env_name", metavar="ENV")
        if command == "fetch":
            sub.add_argument("--out", type=Path, required=True)
    commands.add_parser("olean-name")
    commands.add_parser("fetch-oleans").add_argument(
        "--out", type=Path, required=True)
    commands.add_parser("import-args").add_argument("config", type=Path)
    args = parser.parse_args(argv)
    if args.command == "import-args":
        try:
            options = import_args(json.loads(args.config.read_bytes()))
        except (OSError, ValueError) as error:
            print(f"fork_image: {error}", file=sys.stderr)
            return 2
        # Each option ends with a NUL, for `mapfile -d ''`.
        sys.stdout.write("".join(option + "\0" for option in options))
        return 0
    try:
        if args.command == "key":
            print(image_key(args.env_name))
        elif args.command == "paths":
            print("\n".join(context_files(args.env_name)))
        elif args.command == "olean-name":
            print(olean_artifact_name())
        elif args.command == "fetch-oleans":
            fetch_oleans(args.out, dict(os.environ))
            print(f"fork_image: fetched {args.out}", file=sys.stderr)
        else:
            fetch(args.env_name, args.out, dict(os.environ))
            print(f"fork_image: fetched {args.out}", file=sys.stderr)
    except NoImage as error:
        print(f"fork_image: {error}", file=sys.stderr)
        return NO_IMAGE
    except (OSError, ValueError) as error:
        print(f"fork_image: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
