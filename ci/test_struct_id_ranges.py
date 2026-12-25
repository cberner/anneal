# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Capture gives the struct types of each owner the ids that the model expects.

`StructIdRange` in capture and `StructIdRangeV2.start` in the model are one
table in two languages. The capture crate cannot compare them in a test of its
own, because it is also built without the sources of the model.
"""

from pathlib import Path
import re
import unittest

_ROOT = Path(__file__).resolve().parent.parent
_RUST = "trusted/rustc-capture/src/ir/struct_ids.rs"
_LEAN = "trusted/lean/Trusted/MirSemantics/Enum.lean"


def _read(path: str) -> str:
    return (_ROOT / path).read_text(encoding="utf-8")


def _rows(source: str, head: str, row: str, end: str) -> list[tuple[str, int]]:
    """Each name and first id between the lines `head` and `end`, in order.

    Every line in between must match `row`, unless it is a doc comment.
    """
    _, rest = source.split(f"\n{head}\n")
    rows = []
    for line in rest.split(f"\n{end}\n")[0].splitlines():
        if line.startswith("    /// "):
            continue
        match = re.fullmatch(row, line)
        if match is None:
            raise ValueError(f"not a row of the table: {line!r}")
        rows.append((match[1], int(match[2])))
    return rows


def rust_ranges(source: str) -> list[tuple[str, int]]:
    """The table of capture, with the names as Lean writes them."""
    head = "pub(super) enum StructIdRange {"
    rows = _rows(source, head, r"    ([A-Z]\w*) = (\d+),", "}")
    return [(name[0].lower() + name[1:], first) for name, first in rows]


def lean_ranges(source: str) -> list[tuple[str, int]]:
    """The table of the model, which has every constructor of the type."""
    head = "noncomputable def StructIdRangeV2.start : StructIdRangeV2 → Nat"
    return _rows(source, head, r"  \| \.([a-z]\w*) => (\d+)", "")


class StructIdRangesTests(unittest.TestCase):
    def test_capture_and_the_model_have_the_same_ranges(self) -> None:
        rust, lean = _read(_RUST), _read(_LEAN)
        self.assertEqual(rust_ranges(rust), lean_ranges(lean))
        # Each range has an id for every number of 32 bits, so no two owners
        # share one.
        starts = [first for _, first in rust_ranges(rust)]
        self.assertEqual(starts, [n << 32 for n in range(len(starts))])
        self.assertGreater(len(starts), 1)
        self.assertIn(
            "    pub(super) fn id(self, number: u32) -> u64 {\n"
            "        self as u64 + u64::from(number)\n",
            rust,
        )
        self.assertIn(
            "(r : StructIdRangeV2) (id : Nat) : Bool :=\n"
            "  Nat.ble r.start id && Nat.blt id (r.start + 4294967296)\n",
            lean,
        )

    def test_a_difference_is_found(self) -> None:
        rust, lean = _read(_RUST), lean_ranges(_read(_LEAN))
        for old, new in [
            ("    OwnedBytes = 8589934592,\n", ""),
            ("OwnedBytes = 8589934592", "OwnedBytes = 8589934593"),
            ("OwnedBytes = 8589934592", "OwnedText = 8589934592"),
        ]:
            with self.subTest(new=new):
                self.assertEqual(rust.count(old), 1)
                self.assertNotEqual(rust_ranges(rust.replace(old, new)), lean)

    def test_a_row_that_cannot_be_read_is_an_error(self) -> None:
        rust = _read(_RUST)
        for row in ["    OwnedBytes,\n", "    OwnedBytes = 2 << 32,\n"]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                old = "    OwnedBytes = 8589934592,\n"
                rust_ranges(rust.replace(old, row))


if __name__ == "__main__":
    unittest.main()
