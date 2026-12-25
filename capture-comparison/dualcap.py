#!/usr/bin/python3 -I
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stands for `anneal-rustc-capture-test-bin` in a test run (see dualrun.sh).
Runs the base's tool with exactly the same arguments, puts the output path back
into its former state, and runs the new tool, whose result the test sees.
Appends one JSON line per capture to the log. What the base captures must stay
the same, byte for byte."""
import hashlib, json, os, shutil, subprocess, sys, tempfile
CONF = json.load(open("@CONF@"))
NEW, BASE, LOG = CONF["new"], CONF["base"], CONF["log"]
args = sys.argv[1:]
at = next((i for i, a in enumerate(args) if a == "--out-dir" or a.startswith("--out-dir=")), None)
if args[:1] != ["capture"] or at is None or (args[at] == "--out-dir" and at + 1 == len(args)):
    os.execv(NEW, [NEW] + args)
split = args[at] == "--out-dir"
out = args[at + 1] if split else args[at].split("=", 1)[1]
tmp = tempfile.mkdtemp(prefix="dual")

# The output path, what it links to, and the parents that do not exist yet.
places = [out] + ([os.path.realpath(out)] if os.path.islink(out) else [])
fresh, parent = [], os.path.dirname(os.path.abspath(out))
while not os.path.lexists(parent): fresh.append(parent); parent = os.path.dirname(parent)
def remove(p):
    if os.path.isdir(p) and not os.path.islink(p): shutil.rmtree(p)
    elif os.path.lexists(p): os.remove(p)
def move(src, dst):
    if os.path.isdir(src) and not os.path.islink(src): shutil.copytree(src, dst, symlinks=True)
    elif os.path.lexists(src): shutil.copy2(src, dst, follow_symlinks=False)
for i, p in enumerate(places): move(p, f"{tmp}/{i}")
def restore():
    for i, p in enumerate(places): remove(p); move(f"{tmp}/{i}", p)
    for p in fresh:
        if os.path.isdir(p) and not os.listdir(p): os.rmdir(p)

def run(tool, argv): return subprocess.run([tool] + argv, capture_output=True, stdin=subprocess.DEVNULL)
def report(r):
    try: return json.loads(r.stdout.decode().strip().splitlines()[-1])
    except (ValueError, IndexError): return {"status": f"exit {r.returncode}"}
def files(root):
    found = {}
    for d, _, names in os.walk(root):
        for n in names:
            p = os.path.join(d, n); found[os.path.relpath(p, root)] = open(p, "rb").read()
    return found
def reasons(j): return sorted([u.get("path", ""), u.get("reason", "")] for u in j.get("unsupported", []))

old = run(BASE, args); fo = files(out) if os.path.isdir(out) else {}; restore()
new = run(NEW, args)
jo, jn = report(old), report(new)
so, sn = jo.get("status"), jn.get("status")
mode = ("tree-borrows" if "--experimental-tree-borrows" in args else
        "concurrent" if "--concurrent" in args else "default")
rec = {"base": so, "new": sn, "mode": mode}
if so == "captured":
    fn = files(out) if os.path.isdir(out) else {}
    diff = sorted(f for f in fo.keys() | fn.keys() if fo.get(f) != fn.get(f))
    rec["verdict"] = "same" if sn == so and not diff else "CHANGED"
    if rec["verdict"] == "CHANGED": rec["files"], rec["new_reasons"] = diff, reasons(jn)[:3]
elif sn == so:
    rec["verdict"] = "same refusal" if reasons(jo) == reasons(jn) else "other reason"
else:
    rec["verdict"] = "new capture" if sn == "captured" else "OTHER"
if not rec["verdict"].startswith("same"):
    rec["base_reasons"] = reasons(jo)[:2]
    if rec["verdict"] == "other reason": rec["new_reasons"] = reasons(jn)[:2]
    root = next((args[i + 1] for i, a in enumerate(args[:-1]) if a == "--crate-root"), "")
    if os.path.isfile(root):
        text = open(root, "rb").read(); key = hashlib.sha256(text).hexdigest()[:12]
        os.makedirs(LOG + ".src", exist_ok=True); open(f"{LOG}.src/{key}.rs", "wb").write(text); rec["source"] = key
with open(LOG, "a") as f: f.write(json.dumps(rec) + "\n")
shutil.rmtree(tmp, ignore_errors=True)
sys.stdout.buffer.write(new.stdout); sys.stderr.buffer.write(new.stderr); sys.stdout.flush(); sys.stderr.flush()
sys.exit(new.returncode if new.returncode >= 0 else 128 - new.returncode)
