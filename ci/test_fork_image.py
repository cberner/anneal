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
        self.out = Path(tmp.name) / f"{ENV}.tar.zst"
        self.name = fork_image.artifact_name(ENV, fork_image.image_key(ENV))
        self.good = archive({f"{ENV}.tar.zst": IMAGE})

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
            artifact(40, "fork-image-anneal-base-" + "0" * 32, runs[1],
                     created_at="2026-01-10T00:00:00Z"),
        ]
        archives = {10: archive({f"{ENV}.tar.zst": b"old"}), 20: self.good,
                    30: archive({f"{ENV}.tar.zst": b"untrusted"})}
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
            "other name": archive({"other.tar.zst": IMAGE}),
            "extra member": archive({f"{ENV}.tar.zst": IMAGE, "x": b""}),
            "path": archive({f"../{ENV}.tar.zst": IMAGE}),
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


FAKE_DOCKER = """#!/bin/sh
echo "docker $*" >> "$FAKE_LOG"
case "$1" in
  load) cat > /dev/null; echo "Loaded image: x"; exit "${FAKE_LOAD_RC:-0}" ;;
  image) [ "$2" = inspect ] && exit "${FAKE_INSPECT_RC:-0}"; exit 0 ;;
  save) printf image; exit 0 ;;
esac
exit 0
"""

# Stands in for `zstd`: copies its input, from a file or from standard input.
FAKE_ZSTD = """#!/bin/sh
out=
for arg in "$@"; do
  case "$arg" in
    -o) out=next ;;
    -*) ;;
    *) if [ "$out" = next ]; then out="$arg"; else in="$arg"; fi ;;
  esac
done
if [ -n "$out" ]; then cat > "$out"; else cat "$in"; fi
"""

# Stands in for `ci/fork_image.py`.
FAKE_FETCH = """import os, sys
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write("fetch " + " ".join(sys.argv[1:]) + "\\n")
rc = int(os.environ.get("FAKE_FETCH_RC", "0"))
if rc == 0:
    with open(sys.argv[sys.argv.index("--out") + 1], "w") as out:
        out.write("image")
sys.exit(rc)
"""


class ContainerScriptTests(unittest.TestCase):
    """`fork_container.sh image` and `save`, with a fake Docker."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.workspace = self.tmp / "work"
        self.runner_temp = self.tmp / "temp"
        self.log = self.tmp / "log"
        bin_dir = self.tmp / "bin"
        for directory in (self.workspace / "ci", self.runner_temp, bin_dir):
            directory.mkdir(parents=True)
        (self.workspace / "ci/fork_image.py").write_text(FAKE_FETCH)
        for name, text in (("docker", FAKE_DOCKER), ("zstd", FAKE_ZSTD)):
            (bin_dir / name).write_text(text)
            (bin_dir / name).chmod(0o755)
        self.env = {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "GITHUB_WORKSPACE": str(self.workspace),
            "RUNNER_TEMP": str(self.runner_temp),
            "FAKE_LOG": str(self.log),
        }

    def run_script(self, *args: str, **env: str) -> list[str]:
        """Run the script; return what it asked Docker and the fetcher."""
        self.log.write_text("")
        subprocess.run(
            ["bash", str(ROOT / "ci/scripts/fork_container.sh"), *args],
            env={**self.env, **env}, check=True, capture_output=True)
        return [" ".join(line.split()[:2])
                for line in self.log.read_text().splitlines()]

    def test_image_is_built_unless_a_trunk_image_loads(self) -> None:
        build = ["docker build", "docker image"]
        fetch = ["fetch fetch"]
        loaded = fetch + ["docker load", "docker image"]
        cases = [
            ("no token", {}, build),
            ("no artifact", {"FAKE_FETCH_RC": "3"}, fetch + build),
            ("fetch fails", {"FAKE_FETCH_RC": "1"}, fetch + build),
            ("loaded", {}, loaded + ["docker image"]),
            ("load fails", {"FAKE_LOAD_RC": "1"},
             fetch + ["docker load"] + build),
            ("archive holds another image", {"FAKE_INSPECT_RC": "1"},
             loaded + build),
        ]
        for label, env, expected in cases:
            with self.subTest(label):
                if label != "no token":
                    env = {"FORK_IMAGE_TOKEN": "tok", **env}
                self.assertEqual(
                    self.run_script("image", "anneal-base", **env), expected)
                self.assertEqual(list(self.runner_temp.iterdir()), [])

    def test_save_writes_the_compressed_image(self) -> None:
        out = self.runner_temp / "anneal-base.tar.zst"
        self.assertEqual(
            self.run_script("save", "anneal-base", str(out)), ["docker save"])
        self.assertEqual(out.read_text(), "image")


if __name__ == "__main__":
    unittest.main()
