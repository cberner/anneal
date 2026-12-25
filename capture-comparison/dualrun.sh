#!/bin/bash
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# dualrun.sh TREE BASE_TOOL WORK_DIR [TEST ARGUMENTS…]
#
# Runs the capture integration tests of TREE. Every capture is also done by
# BASE_TOOL, an `anneal-rustc-capture` built from the tree to compare with.
# WORK_DIR takes the log. See README.md.
set -u
here=$(cd "$(dirname "$0")" && pwd)
tree=$(cd "$1" && pwd) || exit 1
base=$(readlink -f "$2")
mkdir -p "$3" && work=$(cd "$3" && pwd) || exit 1
shift 3
[ -e "$work/log.jsonl" ] && { echo "$work already has a log"; exit 1; }
: "${CARGO_TARGET_DIR:?set it to a directory that only TREE uses}"
cargo="cargo --config ci/test-profile.toml"
bin=$CARGO_TARGET_DIR/debug/anneal-rustc-capture-test-bin
cd "$tree" || exit 1

$cargo build --locked -p anneal-rustc-capture > "$work/build.log" 2>&1 || { tail -5 "$work/build.log"; exit 1; }
export ANNEAL_CAPTURE=$CARGO_TARGET_DIR/debug/anneal-rustc-capture
rm -f "$bin" # In case an earlier run was stopped and left the wrapper.
$cargo test --locked --no-run -p anneal-rustc-capture-tests --message-format=json \
  2>> "$work/build.log" | python3 -c '
import json, sys
for line in sys.stdin:
    try: message = json.loads(line)
    except ValueError: continue
    if message.get("executable") and "test" in message["target"]["kind"]: print(message["executable"])
' > "$work/tests.txt"
[ -s "$work/tests.txt" ] && [ -f "$bin" ] || { tail -5 "$work/build.log"; exit 1; }

cp "$bin" "$work/new-tool"
printf '{"new": "%s", "base": "%s", "log": "%s"}\n' "$work/new-tool" "$base" "$work/log.jsonl" > "$work/conf.json"
trap 'rm -f "$bin"; cp "$work/new-tool" "$bin"' EXIT
rm "$bin"
sed "s|@CONF@|$work/conf.json|" "$here/dualcap.py" > "$bin"
chmod +x "$bin"

cd tests/rustc-capture || exit 1
export CARGO_MANIFEST_DIR=$PWD
while read -r test; do
  echo "== $(basename "$test")" >> "$work/output.txt"
  "$test" "$@" >> "$work/output.txt" 2>&1 < /dev/null
  echo "exit $?" >> "$work/output.txt"
done < "$work/tests.txt"

python3 - "$work/log.jsonl" <<'PY'
import collections, json, sys
rows = [json.loads(line) for line in open(sys.argv[1])]
print(len(rows), "captures")
for (mode, verdict), n in sorted(collections.Counter((r["mode"], r["verdict"]) for r in rows).items()):
    print(f"  {mode:13} {verdict:13} {n}")
for r in rows:
    if r["verdict"] in ("CHANGED", "OTHER"): print(json.dumps(r)[:500])
PY
grep -a "FAILED" "$work/output.txt" | sort -u
