# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/fork_image.py`."""

from __future__ import annotations

import contextlib
import http.server
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
from typing import Any, Iterator
import unittest
import unittest.mock
import urllib.error
import urllib.parse
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fork_image

ROOT = Path(__file__).resolve().parent.parent
REPO_ID = 11
ENV = "anneal-base"
IMAGE = b"image bytes"


def run(run_id: int, **changes: Any) -> dict[str, Any]:
    """A successful trunk run of the image workflow, with `changes`."""
    out: dict[str, Any] = {
        "id": run_id,
        "repository": {"id": REPO_ID},
        "head_repository": {"id": REPO_ID},
        "head_branch": "my_fork",
        "event": "push",
        "path": ".github/workflows/fork-images.yml",
        "status": "completed",
        "conclusion": "success",
    }
    out.update(changes)
    return out


def artifact(artifact_id: int, name: str, of: dict[str, Any], *,
             created_at: str = "2026-01-01T00:00:00Z",
             expired: bool = False) -> dict[str, Any]:
    return {
        "id": artifact_id,
        "name": name,
        "expired": expired,
        "created_at": created_at,
        "workflow_run": {
            "id": of["id"],
            "repository_id": of["repository"]["id"],
            "head_repository_id": of["head_repository"]["id"],
            "head_branch": of["head_branch"],
        },
    }


def archive(members: dict[str, bytes]) -> bytes:
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as bundle:
        for name, data in members.items():
            bundle.writestr(name, data)
    return buffer.getvalue()


@contextlib.contextmanager
def fake_github(runs: list[dict[str, Any]], artifacts: list[dict[str, Any]],
                archives: dict[int, bytes]) -> Iterator[tuple[str, list[str]]]:
    """Serve a repository's runs and artifacts; record each request."""
    seen: list[str] = []
    by_id = {r["id"]: r for r in runs}

    class Handler(http.server.BaseHTTPRequestHandler):
        def reply(self, status: int, body: bytes, **headers: str) -> None:
            self.send_response(status)
            for key, value in headers.items():
                self.send_header(key, value)
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:  # noqa: N802
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query)
            authorized = self.headers["Authorization"] == "Bearer tok"
            seen.append(f"{'auth' if authorized else 'anon'} {url.path}")
            parts = url.path.strip("/").split("/")
            if parts[0] == "storage":
                # The storage host must not see the token.
                if self.headers["Authorization"] is not None:
                    return self.reply(403, b"")
                return self.reply(200, archives[int(parts[1])])
            if not authorized or parts[:3] != ["repos", "o", "r"]:
                return self.reply(404, b"{}")
            rest = parts[3:]
            if rest == ["moved"]:
                # An API address that redirects must not pass the token on.
                host = self.headers["Host"]
                return self.reply(
                    302, b"", Location=f"http://{host}/storage/10")
            if rest == ["actions", "artifacts"]:
                listed = [a for a in artifacts if a["name"] == query["name"][0]]
                body = json.dumps({"artifacts": listed}).encode()
                return self.reply(200, body)
            if rest[:2] == ["actions", "runs"] and int(rest[2]) in by_id:
                return self.reply(200, json.dumps(by_id[int(rest[2])]).encode())
            if rest[:2] == ["actions", "artifacts"] and rest[3:] == ["zip"]:
                host = self.headers["Host"]
                return self.reply(
                    302, b"", Location=f"http://{host}/storage/{rest[2]}")
            return self.reply(404, b"{}")

        def log_message(self, *args: Any) -> None:
            pass

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(
        target=server.serve_forever, kwargs={"poll_interval": 0.01},
        daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_address[1]}", seen
    finally:
        server.shutdown()
        server.server_close()


class KeyTests(unittest.TestCase):
    def tree(self, dockerfile: str, **files: str) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        contents = {
            f"ci/docker/{ENV}.Dockerfile": dockerfile,
            "ci/fork_image.py": "select",
            "ci/scripts/fork_container.sh": "build",
            **files,
        }
        for rel, text in contents.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return root

    def test_key_covers_the_dockerfile_its_copies_and_the_scripts(self) -> None:
        dockerfile = (
            "FROM base AS first\n"
            "# COPY not/a/file /tmp/x\n"
            "COPY pins/a.toml \\\n  /tmp/a.toml\n"
            "FROM base\n"
            "COPY --from=first /opt /opt\n"
            "copy --chmod=0644 pins/b.toml pins/c.toml /tmp/\n"
        )
        files = {"pins/a.toml": "a", "pins/b.toml": "b", "pins/c.toml": "c",
                 "pins/unused.toml": "u"}
        root = self.tree(dockerfile, **files)
        self.assertEqual(
            fork_image.context_files(ENV, root),
            ["ci/docker/anneal-base.Dockerfile", "ci/fork_image.py",
             "ci/scripts/fork_container.sh", "pins/a.toml", "pins/b.toml",
             "pins/c.toml"],
        )
        key = fork_image.image_key(ENV, root)
        self.assertRegex(key, r"^[0-9a-f]{32}$")
        for rel in fork_image.context_files(ENV, root):
            with self.subTest(changed=rel):
                changed = self.tree(dockerfile, **files)
                with open(changed / rel, "a", encoding="utf-8") as out:
                    out.write("\n# changed\n")
                self.assertNotEqual(fork_image.image_key(ENV, changed), key)
        unused = self.tree(dockerfile, **{**files, "pins/unused.toml": "v"})
        self.assertEqual(fork_image.image_key(ENV, unused), key)
        # Two files that swap contents are not the same inputs.
        swapped = self.tree(dockerfile, **{**files, "pins/a.toml": "b",
                                           "pins/b.toml": "a"})
        self.assertNotEqual(fork_image.image_key(ENV, swapped), key)

    def test_dockerfile_that_cannot_be_enumerated_has_no_key(self) -> None:
        cases = {
            "ADD": "ADD pins/a.toml /tmp/\n",
            "ONBUILD": "ONBUILD COPY pins/a.toml /tmp/\n",
            "escape": "# escape=`\nCOPY pins/a.toml /tmp/\n",
            "mount on a later line": "RUN \\\n  --mount=type=bind true\n",
            "mount": "RUN --mount=type=bind,source=pins,target=/p true\n",
            "directory": "COPY pins /tmp/pins\n",
            "glob": "COPY pins/*.toml /tmp/\n",
            "missing": "COPY pins/none.toml /tmp/\n",
            "parent": "COPY ../a.toml /tmp/\n",
            "variable": "COPY ${PIN} /tmp/\n",
            "no source": "COPY /tmp/\n",
        }
        for label, line in cases.items():
            with self.subTest(label):
                root = self.tree("FROM base\n" + line, **{"pins/a.toml": "a"})
                with self.assertRaises(ValueError):
                    fork_image.image_key(ENV, root)
        # An instruction may span lines, with comments and empty lines.
        spans = "COPY \\\n  pins/a.toml \\\n\n  # note\n  /tmp/\n"
        root = self.tree("FROM base\n" + spans, **{"pins/a.toml": "a"})
        self.assertIn("pins/a.toml", fork_image.context_files(ENV, root))
        root = self.tree("FROM base\nCOPY pins/link.toml /tmp/\n",
                         **{"pins/a.toml": "a"})
        (root / "pins/link.toml").symlink_to("a.toml")
        with self.assertRaises(ValueError):
            fork_image.image_key(ENV, root)
        with self.assertRaises(ValueError):
            fork_image.image_key("../other", root)

    def test_image_workflow_runs_when_an_input_of_a_fork_ci_image_changes(
            self) -> None:
        # Otherwise the trunk has no image for the new key until the weekly
        # run, and every job builds its own.
        import yaml
        workflow = yaml.safe_load(
            (ROOT / fork_image.IMAGE_WORKFLOW).read_text(encoding="utf-8"))
        # PyYAML reads the key `on` as `True`.
        triggers = workflow[True]
        self.assertEqual(set(triggers), fork_image.TRUSTED_EVENTS)
        push = triggers["push"]
        self.assertEqual(push["branches"], [fork_image.TRUNK_BRANCH])
        envs = workflow["jobs"]["image"]["strategy"]["matrix"]["env"]
        self.assertEqual(envs, ["anneal-base", "anneal-verify"])
        for env_name in envs:
            for rel in fork_image.context_files(env_name):
                with self.subTest(env=env_name, path=rel):
                    self.assertIn(rel, push["paths"])
        self.assertIn(fork_image.IMAGE_WORKFLOW, push["paths"])


class FetchTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / f"{ENV}.squashfs"
        self.name = fork_image.artifact_name(ENV, fork_image.image_key(ENV))
        self.good = archive({f"{ENV}.squashfs": IMAGE})

    def fetch(self, runs: list[dict[str, Any]],
              artifacts: list[dict[str, Any]],
              archives: dict[int, bytes] | None = None,
              **env: str) -> tuple[bool, list[str]]:
        """Run `fetch`; return whether it found an image, and the requests."""
        with fake_github(runs, artifacts, archives or {}) as (url, seen):
            variables = {"FORK_IMAGE_TOKEN": "tok", "GITHUB_REPOSITORY": "o/r",
                         "GITHUB_REPOSITORY_ID": str(REPO_ID),
                         "GITHUB_API_URL": url, **env}
            try:
                fork_image.fetch(ENV, self.out, variables)
            except fork_image.NoImage:
                self.assertFalse(self.out.exists())
                found = False
            else:
                found = True
            leftovers = [p.name for p in self.out.parent.iterdir()
                         if p != self.out]
            self.assertEqual(leftovers, [])
            return found, seen

    def test_newest_artifact_of_a_trusted_run_is_fetched(self) -> None:
        runs = [run(1), run(2, event="schedule"),
                run(3, event="pull_request")]
        artifacts = [
            artifact(10, self.name, runs[0], created_at="2026-01-01T00:00:00Z"),
            artifact(20, self.name, runs[1], created_at="2026-01-08T00:00:00Z"),
            artifact(30, self.name, runs[2], created_at="2026-01-09T00:00:00Z"),
            artifact(40, "fork-tree-anneal-base-" + "0" * 32, runs[1],
                     created_at="2026-01-10T00:00:00Z"),
        ]
        archives = {10: archive({f"{ENV}.squashfs": b"old"}), 20: self.good,
                    30: archive({f"{ENV}.squashfs": b"untrusted"})}
        found, seen = self.fetch(runs, artifacts, archives)
        self.assertTrue(found)
        self.assertEqual(self.out.read_bytes(), IMAGE)
        self.assertIn("anon /storage/20", seen)
        self.assertNotIn("auth /storage/20", seen)
        # The listing, the two newest runs and the download: a workflow
        # token may make only a thousand requests an hour.
        self.assertEqual(len([s for s in seen if s.startswith("auth ")]), 4)

    def test_only_the_newest_few_runs_are_looked_at(self) -> None:
        count = fork_image.MAX_CANDIDATES + 1
        runs = [run(1)] + [
            run(i, event="pull_request") for i in range(2, count + 1)]
        artifacts = [
            artifact(10 * i, self.name, runs[i - 1],
                     created_at=f"2026-01-{i:02d}T00:00:00Z")
            for i in range(1, count + 1)]
        found, seen = self.fetch(runs, artifacts, {10: self.good})
        self.assertFalse(found)
        self.assertNotIn("auth /repos/o/r/actions/runs/1", seen)
        found, _ = self.fetch(runs[:-1], artifacts[:-1], {10: self.good})
        self.assertTrue(found)

    def test_run_that_cannot_be_read_is_skipped(self) -> None:
        artifacts = [
            artifact(10, self.name, run(1), created_at="2026-01-01T00:00:00Z"),
            artifact(20, self.name, run(2), created_at="2026-01-02T00:00:00Z"),
        ]
        found, seen = self.fetch([run(1)], artifacts, {10: self.good})
        self.assertTrue(found)
        self.assertIn("auth /repos/o/r/actions/runs/2", seen)

    def test_artifact_of_any_other_run_is_refused(self) -> None:
        cases = {
            "pull request": run(1, event="pull_request"),
            "pull request target": run(1, event="pull_request_target"),
            "run of another run": run(1, event="workflow_run"),
            "no event": run(1, event=None),
            "other branch": run(1, head_branch="feature"),
            "other workflow": run(1, path=".github/workflows/fork-ci.yml"),
            "fork": run(1, head_repository={"id": 99}),
            "deleted fork": run(1, head_repository=None),
            "other repository": run(1, repository={"id": 99}),
            "failed": run(1, conclusion="failure"),
            "cancelled": run(1, conclusion="cancelled"),
            "running": run(1, status="in_progress", conclusion=None),
        }
        for label, bad in cases.items():
            with self.subTest(label):
                # The run's own record decides, whatever the listing says.
                listed = artifact(10, self.name, run(1))
                found, seen = self.fetch([bad], [listed], {10: self.good})
                self.assertFalse(found)
                self.assertNotIn("anon /storage/10", seen)

    def test_run_that_someone_with_push_access_started_is_trusted(
            self) -> None:
        for event in sorted(fork_image.TRUSTED_EVENTS):
            with self.subTest(event):
                listed = artifact(10, self.name, run(1))
                found, _ = self.fetch(
                    [run(1, event=event)], [listed], {10: self.good})
                self.assertTrue(found)

    def test_listing_alone_does_not_make_a_run_trusted(self) -> None:
        # An artifact whose listing names another branch or repository is
        # skipped without a look at its run.
        for field, value in (("head_branch", "feature"),
                             ("head_repository_id", 99),
                             ("repository_id", 99)):
            with self.subTest(field):
                listed = artifact(10, self.name, run(1))
                listed["workflow_run"][field] = value
                found, seen = self.fetch([run(1)], [listed], {10: self.good})
                self.assertFalse(found)
                self.assertNotIn("auth /repos/o/r/actions/runs/1", seen)

    def test_expired_or_missing_artifact_is_no_image(self) -> None:
        found, _ = self.fetch([run(1)], [])
        self.assertFalse(found)
        expired = artifact(10, self.name, run(1), expired=True)
        found, seen = self.fetch([run(1)], [expired], {10: self.good})
        self.assertFalse(found)
        self.assertNotIn("anon /storage/10", seen)

    def test_archive_must_hold_exactly_the_image(self) -> None:
        cases = {
            "other name": archive({"other.squashfs": IMAGE}),
            "extra member": archive({f"{ENV}.squashfs": IMAGE, "x": b""}),
            "path": archive({f"../{ENV}.squashfs": IMAGE}),
            "empty": archive({}),
            "not a zip": b"not a zip",
        }
        for label, data in cases.items():
            with self.subTest(label):
                listed = artifact(10, self.name, run(1))
                found, _ = self.fetch([run(1)], [listed], {10: data})
                self.assertFalse(found)

    def test_missing_token_or_unreachable_github_is_no_image(self) -> None:
        listed = artifact(10, self.name, run(1))
        for env in ({"FORK_IMAGE_TOKEN": ""}, {"GITHUB_REPOSITORY": ""},
                    {"FORK_IMAGE_TOKEN": "wrong"},
                    {"GITHUB_REPOSITORY": "o/r/../x"},
                    {"GITHUB_REPOSITORY_ID": ""},
                    {"GITHUB_REPOSITORY_ID": "x"},
                    {"GITHUB_REPOSITORY_ID": "99"},
                    {"GITHUB_API_URL": "http://127.0.0.1:9"}):
            with self.subTest(env=env):
                found, _ = self.fetch([run(1)], [listed], {10: self.good},
                                      **env)
                self.assertFalse(found)

    def test_token_does_not_follow_a_redirect(self) -> None:
        with fake_github([], [], {10: self.good}) as (url, seen):
            github = fork_image.GitHub(url, "o/r", "tok")
            with self.assertRaises(urllib.error.HTTPError):
                github.json("/moved")
            self.assertEqual(seen, ["auth /repos/o/r/moved"])

    def test_download_refuses_another_scheme(self) -> None:
        class Storage:
            """An opener whose answer redirects to `location`."""

            def __init__(self, location: str) -> None:
                self.location = location

            def open(self, request: Any, timeout: float) -> Any:
                raise urllib.error.HTTPError(
                    request.full_url, 302, "Found",
                    {"Location": self.location}, None)  # type: ignore[arg-type]

        for api, location in (("https://api.example", "http://store/x"),
                              ("https://api.example", "file:///etc/passwd"),
                              ("http://127.0.0.1:9", "ftp://store/x")):
            with self.subTest(location):
                github = fork_image.GitHub(api, "o/r", "tok")
                github.opener = Storage(location)  # type: ignore[assignment]
                with self.assertRaisesRegex(fork_image.NoImage, "scheme"):
                    github.download(10, self.out)
                self.assertFalse(self.out.exists())

    def test_image_larger_than_the_limit_is_refused(self) -> None:
        source, target = io.BytesIO(b"x" * 9), io.BytesIO()
        limit = fork_image.MAX_IMAGE_BYTES
        self.addCleanup(setattr, fork_image, "MAX_IMAGE_BYTES", limit)
        fork_image.MAX_IMAGE_BYTES = 8
        with self.assertRaises(fork_image.NoImage):
            fork_image.copy_limited(source, target)

    def test_command_line_reports_no_image_with_exit_code_three(self) -> None:
        env = {"FORK_IMAGE_TOKEN": ""}
        with unittest.mock.patch.dict(os.environ, env):
            self.assertEqual(
                fork_image.main(["fetch", ENV, "--out", str(self.out)]), 3)
        self.assertEqual(fork_image.main(["key", "anneal-none"]), 2)
        self.assertEqual(fork_image.main(["paths", ENV]), 0)


class FetchOleansTests(unittest.TestCase):
    """The cache of Lean modules comes from a trunk run of `fork-ci.yml`."""

    NAME = fork_image.olean_artifact_name()
    MEMBER = "olean-cache.tar.zst"
    CI = ".github/workflows/fork-ci.yml"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / self.MEMBER
        self.good = archive({self.MEMBER: b"modules"})

    def fetch(self, runs: list[dict[str, Any]],
              artifacts: list[dict[str, Any]],
              archives: dict[int, bytes]) -> bool:
        with fake_github(runs, artifacts, archives) as (url, seen):
            self.seen = seen
            variables = {"FORK_IMAGE_TOKEN": "tok", "GITHUB_REPOSITORY": "o/r",
                         "GITHUB_REPOSITORY_ID": str(REPO_ID),
                         "GITHUB_API_URL": url}
            try:
                fork_image.fetch_oleans(self.out, variables)
            except fork_image.NoImage:
                self.assertEqual(list(self.out.parent.iterdir()), [])
                return False
            self.assertEqual(
                [p.name for p in self.out.parent.iterdir()], [self.MEMBER])
            return True

    def test_name_covers_the_scripts_that_compile_the_modules(self) -> None:
        self.assertRegex(self.NAME, r"^fork-olean-cache-[0-9a-f]{32}$")
        self.assertIn("ci/prebuild_bundled_oleans.py", fork_image.OLEAN_SCRIPTS)
        root = self.out.parent / "root"
        for rel in fork_image.OLEAN_SCRIPTS:
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / rel, root / rel)
        self.assertEqual(fork_image.olean_artifact_name(root), self.NAME)
        names = {self.NAME}
        for rel in fork_image.OLEAN_SCRIPTS:
            with self.subTest(rel):
                text = (root / rel).read_bytes()
                (root / rel).write_bytes(text + b"\n")
                names.add(fork_image.olean_artifact_name(root))
                (root / rel).write_bytes(text)
                (root / rel).rename(root / "moved")
                with self.assertRaises(ValueError):
                    fork_image.olean_artifact_name(root)
                (root / rel).symlink_to(root / "moved")
                with self.assertRaises(ValueError):
                    fork_image.olean_artifact_name(root)
                (root / rel).unlink()
                (root / "moved").rename(root / rel)
        self.assertEqual(len(names), 1 + len(fork_image.OLEAN_SCRIPTS))

    def test_name_covers_what_the_compiling_scripts_import(self) -> None:
        # A module of `ci/` that one of the scripts imports also decides how
        # the modules are compiled.
        local = {path.stem: str(path.relative_to(ROOT))
                 for directory in ("ci", "ci/checks")
                 for path in (ROOT / directory).glob("*.py")}
        self.assertIn("anneal_ci_lib", local)
        for rel in fork_image.OLEAN_SCRIPTS:
            imported = re.findall(
                r"^\s*(?:from|import)\s+([A-Za-z_][A-Za-z0-9_]*)",
                (ROOT / rel).read_text("utf-8"), re.MULTILINE)
            for module in sorted(set(imported) & set(local)):
                with self.subTest(script=rel, module=module):
                    self.assertIn(local[module], fork_image.OLEAN_SCRIPTS)
        # The scripts that start one another.
        for rel, started in (
                ("ci/checks/ws_build.py", "_olean_builder.py"),
                ("ci/checks/_olean_builder.py", "prebuild_bundled_oleans.py")):
            self.assertIn(started, (ROOT / rel).read_text("utf-8"))

    def test_cache_that_other_scripts_compiled_is_not_taken(self) -> None:
        for name in ("fork-olean-cache", "fork-olean-cache-" + "0" * 32):
            with self.subTest(name):
                listed = artifact(10, name, run(1, path=self.CI))
                self.assertFalse(self.fetch(
                    [run(1, path=self.CI)], [listed], {10: self.good}))
                self.assertNotIn("anon /storage/10", self.seen)

    def test_newest_cache_of_a_passing_trunk_run_is_fetched(self) -> None:
        runs = [run(1, path=self.CI), run(2, path=self.CI),
                run(3, path=self.CI, event="pull_request"),
                run(4, path=self.CI, status="in_progress", conclusion=None)]
        artifacts = [
            artifact(10 * r["id"], self.NAME, r,
                     created_at=f"2026-01-0{r['id']}T00:00:00Z")
            for r in runs]
        archives = {10: archive({self.MEMBER: b"old"}), 20: self.good,
                    30: archive({self.MEMBER: b"pull request"}),
                    40: archive({self.MEMBER: b"not yet passed"})}
        self.assertTrue(self.fetch(runs, artifacts, archives))
        self.assertEqual(self.out.read_bytes(), b"modules")

    def test_cache_of_any_other_run_is_refused(self) -> None:
        cases = {
            "pull request": run(1, path=self.CI, event="pull_request"),
            "other branch": run(1, path=self.CI, head_branch="feature"),
            # A run of the image workflow may not name the cache, nor a run
            # of this workflow an image.
            "image workflow": run(1),
            "fork": run(1, path=self.CI, head_repository={"id": 99}),
            "failed": run(1, path=self.CI, conclusion="failure"),
        }
        for label, bad in cases.items():
            with self.subTest(label):
                listed = artifact(10, self.NAME, run(1, path=self.CI))
                self.assertFalse(self.fetch([bad], [listed], {10: self.good}))
                self.assertNotIn("anon /storage/10", self.seen)
        self.assertFalse(fork_image.trusted_run(run(1, path=self.CI), REPO_ID))
        self.assertTrue(
            fork_image.trusted_run(run(1, path=self.CI), REPO_ID, self.CI))

    def test_archive_must_hold_exactly_the_cache(self) -> None:
        listed = artifact(10, self.NAME, run(1, path=self.CI))
        for members in ({"other.tar.zst": b"x"},
                        {self.MEMBER: b"x", "more": b"y"}, {}):
            with self.subTest(sorted(members)):
                self.assertFalse(self.fetch(
                    [run(1, path=self.CI)], [listed], {10: archive(members)}))

    def test_command_line_reports_no_cache_with_exit_code_three(self) -> None:
        with unittest.mock.patch.dict(os.environ, {"FORK_IMAGE_TOKEN": ""}):
            self.assertEqual(
                fork_image.main(["fetch-oleans", "--out", str(self.out)]), 3)
        self.assertFalse(self.out.exists())
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertEqual(fork_image.main(["olean-name"]), 0)
        self.assertEqual(printed.getvalue(), self.NAME + "\n")

    def test_command_line_fetches_the_cache(self) -> None:
        runs = [run(1, path=self.CI)]
        with fake_github(runs, [artifact(10, self.NAME, runs[0])],
                         {10: self.good}) as (url, _):
            env = {"FORK_IMAGE_TOKEN": "tok", "GITHUB_REPOSITORY": "o/r",
                   "GITHUB_REPOSITORY_ID": str(REPO_ID), "GITHUB_API_URL": url}
            with unittest.mock.patch.dict(os.environ, env):
                self.assertEqual(fork_image.main(
                    ["fetch-oleans", "--out", str(self.out)]), 0)
        self.assertEqual(self.out.read_bytes(), b"modules")


class ImportArgsTests(unittest.TestCase):
    def test_options_restore_environment_and_working_directory(self) -> None:
        config = {
            "Env": ["PATH=/opt/lean/bin:/usr/bin", "LANG=C.UTF-8",
                    'ODD=a b "c" \\ d', "EMPTY="],
            "Cmd": ["/bin/bash"], "WorkingDir": "/work",
            "Entrypoint": None, "Labels": {"x": "y"}, "Volumes": None,
        }
        self.assertEqual(fork_image.import_args(config), [
            "--change", 'ENV PATH="/opt/lean/bin:/usr/bin"',
            "--change", 'ENV LANG="C.UTF-8"',
            "--change", 'ENV ODD="a b \\"c\\" \\\\ d"',
            "--change", 'ENV EMPTY=""',
            "--change", 'WORKDIR "/work"',
        ])
        self.assertEqual(fork_image.import_args({}), [])
        self.assertEqual(fork_image.import_args({"Env": None}), [])

    def test_settings_that_are_not_restored_are_refused(self) -> None:
        for config in (
                [], "x", {"Env": ["NOVALUE"]}, {"Env": ["1A=b"]},
                {"Env": ["A=b\nENV C=d"]}, {"Env": [["A=b"]]},
                {"Env": ["A=b\tc"]}, {"WorkingDir": "/work\nUSER 0"},
                {"Env": ["A=$PATH"]}, {"Env": ["A=caf\u00e9"]},
                {"Env": {"A=b": 1}}, {"WorkingDir": "/w/$HOME"},
                {"WorkingDir": "/caf\u00e9"},
                {"WorkingDir": ["/work"]}, {"Entrypoint": ["/bin/sh"]},
                {"User": "0"}, {"Volumes": {"/data": {}}},
                {"Shell": ["/bin/sh"]}, {"OnBuild": ["RUN x"]}):
            with self.subTest(config=config):
                with self.assertRaises(ValueError):
                    fork_image.import_args(config)

    def test_command_prints_each_option_with_a_nul(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        config = Path(tmp.name) / "config.json"
        config.write_text('{"Env": ["A=b c"], "WorkingDir": "/work"}')
        done = subprocess.run(
            [sys.executable, "-I", "-B", str(ROOT / "ci/fork_image.py"),
             "import-args", str(config)], capture_output=True, check=True)
        self.assertEqual(
            done.stdout,
            b'--change\0ENV A="b c"\0--change\0WORKDIR "/work"\0')
        for text in ("{", '{"User": "0"}'):
            config.write_text(text)
            done = subprocess.run(
                [sys.executable, "-I", "-B", str(ROOT / "ci/fork_image.py"),
                 "import-args", str(config)], capture_output=True)
            self.assertEqual((done.returncode, done.stdout), (2, b""))


FAKE_DOCKER = """#!/bin/sh
echo "docker $*" >> "$FAKE_LOG"
case "$1" in
  import) tar -tf - | sort > "$FAKE_IMPORTED"; exit "${FAKE_IMPORT_RC:-0}" ;;
  image) [ "$2" = inspect ] && exit "${FAKE_INSPECT_RC:-0}"; exit 0 ;;
  create) echo container; exit 0 ;;
  export) printf tree; exit 0 ;;
esac
exit 0
"""

# Stands in for `mount` of a tree that `save` wrote: makes the tree's
# directories where the script wants it mounted. `mountpoint` and `umount`
# go by the file `.mounted`.
FAKE_MOUNT = """#!/bin/sh
echo "mount $*" >> "$FAKE_LOG"
[ "${FAKE_MOUNT_RC:-0}" = 0 ] || exit "$FAKE_MOUNT_RC"
for root; do :; done
mkdir -p "$root/etc" "$root/work"
files="etc/passwd .fork-image.json"
if [ -z "${FAKE_SMALL_TREE:-}" ]; then
  mkdir -p "$root/usr/bin" "$root/usr/lib" "$root/usr/sbin"
  mkdir -p "$root/opt/tool/bin"
  ln -s lib "$root/usr/lib64"
  files="$files usr/bin/sh usr/lib/libc usr/sbin/init opt/tool/bin/tool"
  files="$files opt/note"
fi
for file in $files; do
  echo x > "$root/$file"
done
touch "$root/.mounted"
"""

FAKE_TOOLS = {
    "docker": FAKE_DOCKER,
    "mount": FAKE_MOUNT,
    "sudo": '#!/bin/sh\nexec "$@"\n',
    "mountpoint": '#!/bin/sh\n[ -e "$2/.mounted" ]\n',
    "umount": ('#!/bin/sh\necho "umount $*" >> "$FAKE_LOG"\n'
               'mv "$1/.mounted" "$1/.unmounted"\n'),
    "mksquashfs": ('#!/bin/sh\necho "mksquashfs $*" >> "$FAKE_LOG"\n'
                   'cat > "$2"\n'),
}

# Stands in for `ci/fork_image.py`.
FAKE_FETCH = """import os, sys
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write("fork_image " + " ".join(sys.argv[1:]) + "\\n")
if sys.argv[1] == "import-args":
    sys.stdout.write('--change\\0ENV A="b c"\\0')
    sys.exit(int(os.environ.get("FAKE_ARGS_RC", "0")))
rc = int(os.environ.get("FAKE_FETCH_RC", "0"))
if rc == 0:
    with open(sys.argv[sys.argv.index("--out") + 1], "wb") as out:
        data = b"tree"
        if sys.argv[1] == "fetch-oleans" and "FAKE_OLEANS" in os.environ:
            with open(os.environ["FAKE_OLEANS"], "rb") as packed:
                data = packed.read()
        out.write(data)
sys.exit(rc)
"""


class ContainerScriptTests(unittest.TestCase):
    """`fork_container.sh` with a fake Docker and a fake `mount`."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.workspace = self.tmp / "work"
        self.log = self.tmp / "log"
        self.imported = self.tmp / "imported"
        bin_dir = self.tmp / "bin"
        for directory in (self.workspace / "ci", bin_dir):
            directory.mkdir(parents=True)
        (self.workspace / "ci/fork_image.py").write_text(FAKE_FETCH)
        for name, text in FAKE_TOOLS.items():
            (bin_dir / name).write_text(text)
            (bin_dir / name).chmod(0o755)
        self.env = {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "GITHUB_WORKSPACE": str(self.workspace),
            "FAKE_LOG": str(self.log),
            "FAKE_IMPORTED": str(self.imported),
        }
        self.fresh_runner_temp("temp")

    def fresh_runner_temp(self, name: str) -> None:
        self.runner_temp = self.tmp / name
        self.runner_temp.mkdir()
        self.env["RUNNER_TEMP"] = str(self.runner_temp)
        self.tree = self.runner_temp / "tree/anneal-base"
        self.archive = self.runner_temp / "anneal-base.squashfs"

    def run_script(self, *args: str, **env: str) -> list[str]:
        """Run the script; return the commands that the fakes saw."""
        self.log.write_text("")
        subprocess.run(
            ["bash", str(ROOT / "ci/scripts/fork_container.sh"), *args],
            env={**self.env, **env}, check=True, capture_output=True)
        return self.log.read_text().splitlines()

    def short(self, *args: str, **env: str) -> list[str]:
        return [" ".join(line.split()[:2])
                for line in self.run_script(*args, **env)]

    def left_over(self) -> list[str]:
        return sorted(path.name for path in self.runner_temp.iterdir())

    def mounted(self) -> bool:
        return (self.tree / ".mounted").exists()

    def test_image_is_built_unless_a_trunk_tree_is_used(self) -> None:
        build = ["docker build", "docker image"]
        fetch = ["fork_image fetch"]
        mount = fetch + ["mount -t"]
        used = mount + ["fork_image import-args", "docker import"]
        drop = ["umount " + str(self.tmp), "docker image"]
        cases = [
            ("no token", {}, build),
            ("no artifact", {"FAKE_FETCH_RC": "3"}, fetch + build),
            ("fetch fails", {"FAKE_FETCH_RC": "1"}, fetch + build),
            ("used", {}, used + ["docker image", "docker image"]),
            ("mount fails", {"FAKE_MOUNT_RC": "32"},
             mount + ["docker image"] + build),
            ("no large directory", {"FAKE_SMALL_TREE": "1"},
             mount + drop + build),
            ("no settings", {"FAKE_ARGS_RC": "2"},
             mount + ["fork_image import-args"] + drop + build),
            ("import fails", {"FAKE_IMPORT_RC": "1"}, used + drop + build),
            ("no image", {"FAKE_INSPECT_RC": "1"},
             used + ["docker image"] + drop + build),
        ]
        for number, (label, env, expected) in enumerate(cases):
            with self.subTest(label):
                self.fresh_runner_temp(f"temp{number}")
                if label != "no token":
                    env = {"FORK_IMAGE_TOKEN": "tok", **env}
                log = self.short("image", "anneal-base", **env)
                self.assertEqual(
                    [line.replace(str(self.tree), str(self.tmp))
                     for line in log],
                    expected)
                # Only a tree that is used stays mounted, with its file.
                self.assertEqual(self.mounted(), label == "used")
                self.assertEqual(self.archive.exists(), label == "used")

    def test_use_imports_the_small_part_and_run_mounts_the_rest(self) -> None:
        self.archive.write_text("tree")
        log = self.run_script("use", "anneal-base", str(self.archive))
        self.assertEqual(log, [
            f"mount -t squashfs -o loop,ro {self.archive} {self.tree}",
            f"fork_image import-args {self.tree}/.fork-image.json",
            'docker import --change ENV A="b c" - anneal-base:fork',
        ])
        # The large directories are empty in the image; `/usr/sbin`, where
        # Docker mounts its init program, and the rest are whole.
        self.assertEqual(self.imported.read_text().split(), [
            "./", "./.mounted", "./etc/", "./etc/passwd", "./opt/",
            "./opt/note", "./opt/tool/", "./usr/", "./usr/bin/", "./usr/lib/",
            "./usr/lib64", "./usr/sbin/", "./usr/sbin/init", "./work/"])
        (self.runner_temp / "vendor").mkdir()
        run = self.run_script("run", "anneal-base", "--", "true")
        self.assertEqual(len(run), 1)
        mounts = [arg for arg in run[0].split() if str(self.tree) in arg]
        self.assertEqual(mounts, [
            f"{self.tree}/usr/bin:/usr/bin:ro",
            f"{self.tree}/usr/lib:/usr/lib:ro",
            f"{self.tree}/opt/tool:/opt/tool:ro"])
        # Another image has no tree, so nothing more is mounted for it.
        other = self.run_script("run", "anneal-verify", "--", "true")[0]
        self.assertNotIn(str(self.tree), other)
        (self.tree / ".mounted").unlink()
        built = self.run_script("run", "anneal-base", "--", "true")[0]
        self.assertNotIn(str(self.tree), built)

    def test_vendoring_mounts_the_tree_of_its_image(self) -> None:
        archive = self.runner_temp / "anneal-verify.squashfs"
        archive.write_text("tree")
        self.run_script("use", "anneal-verify", str(archive))
        tree = self.runner_temp / "tree/anneal-verify"
        # The fake Docker vendors nothing, so the script then fails.
        self.log.write_text("")
        subprocess.run(
            ["bash", str(ROOT / "ci/scripts/fork_container.sh"), "blobs"],
            env=self.env, check=False, capture_output=True)
        vendor = self.log.read_text().splitlines()[0]
        self.assertIn(f"-v {tree}/usr/bin:/usr/bin:ro", vendor)
        self.assertIn(f"-v {tree}/opt/tool:/opt/tool:ro", vendor)
        # The image's Cargo home is in a tree directory, which is read-only.
        self.assertIn("-e CARGO_HOME=/tmp/cargo-home", vendor)

    def test_image_built_here_gets_no_tree(self) -> None:
        self.archive.write_text("tree")
        self.run_script("use", "anneal-base", str(self.archive))
        self.assertTrue(self.mounted())
        # No token: the image is built, and the tree of an earlier `use`
        # must not reach its containers.
        self.assertEqual(self.short("image", "anneal-base"), [
            f"umount {self.tree}", "docker image", "docker build",
            "docker image"])
        self.assertFalse(self.mounted())
        (self.runner_temp / "vendor").mkdir()
        run = self.run_script("run", "anneal-base", "--", "true")[0]
        self.assertNotIn(str(self.tree), run)

    def test_lean_modules_of_the_trunk_are_packed_and_unpacked(self) -> None:
        cache = self.runner_temp / "scratch/olean-cache"
        packed = self.tmp / "olean-cache.tar.zst"
        # Without a token, as on the trunk: nothing is fetched, and the
        # build fills the empty directory.
        unpacked = self.runner_temp / "olean-cache.unpacked"
        for args in (("fetch-oleans", "more"), ("save-oleans", str(packed))):
            with self.subTest(args), self.assertRaises(
                    subprocess.CalledProcessError) as failed:
                self.run_script(*args)
            self.assertEqual(failed.exception.returncode, 2)
            self.assertEqual(self.left_over(), [])
        unpacked.mkdir()
        with self.assertRaises(subprocess.CalledProcessError) as failed:
            self.run_script("fetch-oleans")
        self.assertEqual(failed.exception.returncode, 2)
        unpacked.rmdir()
        self.assertEqual(self.run_script("fetch-oleans"), [])
        self.assertEqual(list(cache.iterdir()), [])
        for args in (("save-oleans", str(packed)), ("save-oleans",),
                     ("fetch-oleans",)):
            with self.subTest(args), self.assertRaises(
                    subprocess.CalledProcessError) as failed:
                self.run_script(*args)
            self.assertEqual(failed.exception.returncode, 2)
        self.assertEqual(
            sorted(path.name for path in self.tmp.glob("olean-cache*")), [])
        (cache / "lib").mkdir()
        (cache / "manifest.json").write_text("{}")
        (cache / "lib/A.olean").write_text("compiled")
        (cache / "lib/A.olean").chmod(0o444)
        self.run_script("save-oleans", str(packed))
        self.assertEqual(
            sorted(path.name for path in self.tmp.glob("olean-cache*")),
            [packed.name])

        self.fresh_runner_temp("pull-request")
        cache = self.runner_temp / "scratch/olean-cache"
        # Not under the name that the trunk's job uploads.
        fetch = ["fork_image fetch-oleans --out "
                 f"{self.runner_temp}/olean-cache.fetched.tar.zst"]
        self.assertEqual(self.run_script(
            "fetch-oleans", FORK_IMAGE_TOKEN="tok",
            FAKE_OLEANS=str(packed)), fetch)
        self.assertEqual(
            sorted(str(path.relative_to(cache)) for path in cache.rglob("*")),
            ["lib", "lib/A.olean", "manifest.json"])
        self.assertEqual((cache / "lib/A.olean").read_text(), "compiled")
        self.assertEqual((cache / "lib/A.olean").stat().st_mode & 0o777, 0o444)
        self.assertEqual(self.left_over(), ["scratch"])

        # An archive that ends early leaves nothing where the build looks,
        # though `tar` had unpacked a part of it.
        cut = self.tmp / "cut.tar.zst"
        (self.tmp / "big").mkdir()
        for index in range(64):
            (self.tmp / "big" / f"{index}.olean").write_bytes(
                os.urandom(64 * 1024))
        (self.tmp / "big/manifest.json").write_text("{}")
        subprocess.run(
            ["tar", "--zstd", "-cf", str(cut), "-C", str(self.tmp / "big"),
             "."], check=True)
        cut.write_bytes(cut.read_bytes()[:cut.stat().st_size // 2])
        self.fresh_runner_temp("cut")
        cache = self.runner_temp / "scratch/olean-cache"
        self.run_script(
            "fetch-oleans", FORK_IMAGE_TOKEN="tok", FAKE_OLEANS=str(cut))
        self.assertEqual(list(cache.iterdir()), [])
        self.assertEqual(self.left_over(), ["scratch"])

    def test_missing_or_damaged_lean_modules_leave_an_empty_cache(
            self) -> None:
        cases = {"none": {"FAKE_FETCH_RC": "3"},
                 "fails": {"FAKE_FETCH_RC": "1"},
                 # The fake writes a file that is no archive.
                 "damaged": {}}
        for label, env in cases.items():
            with self.subTest(label):
                self.fresh_runner_temp(label)
                cache = self.runner_temp / "scratch/olean-cache"
                self.assertEqual(self.short(
                    "fetch-oleans", FORK_IMAGE_TOKEN="tok", **env),
                    ["fork_image fetch-oleans"])
                self.assertEqual(list(cache.iterdir()), [])
                self.assertEqual(self.left_over(), ["scratch"])

    def test_save_writes_the_tree_with_the_image_settings(self) -> None:
        out = self.runner_temp / "anneal-base.squashfs"
        config = self.runner_temp / "anneal-base.config.json"
        seen = self.run_script("save", "anneal-base", str(out))
        # The two commands of the pipeline start at once, in either order.
        piped = [
            "docker export container",
            f"mksquashfs - {out} -tar -comp zstd -Xcompression-level 9 "
            "-b 1M -noappend -no-progress -quiet",
        ]
        self.assertEqual(sorted(seen[3:5]), piped)
        self.assertEqual(seen[:3] + seen[5:], [
            "docker image inspect --format {{json .Config}} "
            "anneal-base:fork",
            "docker create anneal-base:fork true",
            f"docker cp {config} container:/.fork-image.json",
            "docker rm container",
        ])
        self.assertEqual(out.read_text(), "tree")
        self.assertEqual(self.left_over(), ["anneal-base.squashfs"])

    def test_use_and_save_reject_bad_arguments(self) -> None:
        for args in (["use"], ["use", "anneal-base"], ["use", "x", "y"],
                     ["save", "anneal-base"], ["save", "../x", "y"]):
            with self.subTest(args=args):
                with self.assertRaises(subprocess.CalledProcessError):
                    self.run_script(*args)
                self.assertEqual(self.log.read_text(), "")


if __name__ == "__main__":
    unittest.main()
