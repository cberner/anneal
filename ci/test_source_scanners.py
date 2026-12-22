#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tests of the Lean and Rust source scanners that several checks rely on.

The scanners jump to the next character that a stop pattern names. A pattern
that lacks a character would make a check miss the start of a string or a
comment, so CI must run these tests. It skips the test modules of the checks
themselves (`legacy_v1_skip` in `ci/checks/_lint_helpers.py`).
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
import itertools
from pathlib import Path
import random
import sys
from types import ModuleType
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_guard_mutation
import check_pass2_canaries
from tripwire_checker import parsers


def random_texts(tokens: tuple[str, ...], longest: int) -> Iterator[str]:
    """Yields 20,000 strings of up to `longest` random `tokens`."""
    rng = random.Random(0)
    for _ in range(20_000):
        yield "".join(rng.choices(tokens, k=rng.randint(1, longest)))


def scan_canary(text: str, **options: bool) -> tuple[str, str]:
    """Returns the stripped text, or the error for unterminated constructs."""
    try:
        return "ok", check_pass2_canaries.strip_lean_comments_and_strings(
            text, **options
        )
    except ValueError as exc:
        return "error", str(exc)


class SourceScannerTests(unittest.TestCase):
    def assert_jumps_over_no_branch(
        self,
        module: ModuleType,
        scan: Callable[..., object],
        text: str,
        **options: bool,
    ) -> None:
        """Jumping between stop characters equals stepping one at a time."""
        with mock.patch.object(
            module, "_skip_to", lambda _stop_re, _text, start: start
        ):
            stepped = scan(text, **options)
        self.assertEqual(scan(text, **options), stepped, (text, options))

    def test_guard_mutation_scanner_jumps_over_no_branch(self) -> None:
        tokens = (
            '"', "'", "\\", "/-", "-/", "--", "-", "/", "r", 'r"', 'r#"', '"#',
            "#", "'a'", "'\\n'", "x", "_", "»", " ", "\n", "\r\n",
        )
        scan = check_guard_mutation._strip_lean_comments_and_strings
        for text in random_texts(tokens, 16):
            self.assert_jumps_over_no_branch(check_guard_mutation, scan, text)

    def test_canary_scanner_jumps_over_no_branch(self) -> None:
        tokens = (
            '"', "'", "\\", "{", "}", "{{", "«", "»", "/-", "-/", "--", "-",
            "/", "r", 'r"', 'r#"', '"#', "#", "s!", "m!", "f!", "println!",
            's!"', 'f!r#"', "'a'", "'\\n'", "x", "_", "!", " ", "\n", "\r\n",
        )
        names = (
            "preserve_guillemets",
            "fail_unterminated",
            "fail_interpolated",
            "strip_strings",
        )
        combinations = itertools.product((False, True), repeat=len(names))
        for text, values in zip(
            random_texts(tokens, 16), itertools.cycle(combinations)
        ):
            # Nested braces matter only inside a splice, which random text
            # rarely enters.
            for start in ("", 's!"{'):
                self.assert_jumps_over_no_branch(
                    check_pass2_canaries,
                    scan_canary,
                    start + text,
                    **dict(zip(names, values)),
                )

    def test_rust_scanner_jumps_over_no_branch(self) -> None:
        tokens = (
            '"', "'", "\\", "/*", "*/", "//", "/", "*", "r", 'r"', 'r#"', 'br"',
            'br#"', 'cr#"', 'cr"', '"#', "#", 'b"', "b", "c", "'a'", "'\\n'",
            "x", "_", " ", "\n", "\r\n",
        )
        for text in random_texts(tokens, 16):
            self.assert_jumps_over_no_branch(parsers, parsers.scan_rust_tokens, text)

    def test_rust_attributes_are_found_after_other_hash_characters(self) -> None:
        code = "# a ##[b[c]] #! d #![e] #[f #[g]"
        self.assertEqual(
            [
                (code[start:end], inner, is_inner)
                for start, end, inner, is_inner in parsers.find_rust_attributes(code)
            ],
            [("#[b[c]]", "b[c]", False), ("#![e]", "e", True), ("#[g]", "g", False)],
        )
        self.assertEqual(parsers.find_rust_attributes("no attributes #"), [])

    def test_canary_dir_references_in_code_and_strings(self) -> None:
        references = check_pass2_canaries._references_canary_dir
        for text, expected in (
            ('def p := "ci/fixtures/canaries/A.lean"', True),
            ("-- ci/fixtures/canaries", False),
            ("/- ci/fixtures/canaries -/", False),
            ("ci/fixtures/«canaries»", True),
            ("ci/«fixtures»/can«aries»", True),
            ("ci/fixtures/ canaries", False),
        ):
            self.assertIs(references(text), expected, text)
        tokens = (
            "ci/fixtures/", "canaries", "can", "aries", "ci/", "fixtures/",
            "«", "»", '"', "--", "/-", "-/", "'", "\n", " ",
        )
        for text in random_texts(tokens, 10):
            code = check_pass2_canaries.strip_lean_comments_and_strings(
                text, strip_strings=False
            )
            self.assertIs(references(text), "ci/fixtures/canaries" in code, text)


if __name__ == "__main__":
    unittest.main()
