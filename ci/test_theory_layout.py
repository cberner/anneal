# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Catch explicit uses of the default layout before replaying target proofs."""

from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_pass2_canaries import strip_lean_comments_and_strings


# Framework exposes envelopes for 64-bit targets. These five canaries
# deliberately check particular layouts.
LP64_MODULES = {
    "Anneal/Framework.lean",
    "Anneal/Framework/Canaries.lean",
    "Anneal/LoopInvV2/IntRangeCanary.lean",
    "Anneal/MirSymExec/V2/Canaries/ByteOrder.lean",
    "Anneal/MirSymExec/V2/Canaries/TargetLayout.lean",
    "Anneal/MiriTreeBorrows/TargetCanaries.lean",
}


def layout_uses(module: str, source: str) -> list[str]:
    if module in LP64_MODULES or "lp64Layout" not in source:
        return []
    code = strip_lean_comments_and_strings(source, preserve_guillemets=True)
    return [
        f"theory/{module}:{n}: use the target layout instead of lp64Layout"
        for n, line in enumerate(code.splitlines(), 1)
        if re.search(r"\blp64Layout\b", line)
    ]


class TheoryLayoutTests(unittest.TestCase):
    def test_theory_uses_target_layout(self) -> None:
        theory = Path(__file__).resolve().parents[1] / "theory"
        modules = sorted(theory.rglob("*.lean"))
        self.assertTrue(modules, "no theory modules found")
        errors = []
        for path in modules:
            self.assertFalse(path.is_symlink(), path)
            errors.extend(layout_uses(
                path.relative_to(theory).as_posix(), path.read_text(encoding="utf-8")
            ))
        self.assertFalse(errors, "\n".join(errors))

    def test_layout_name(self) -> None:
        code = (
            '-- lp64Layout\n/- lp64Layout -/ "lp64Layout" mylp64Layout\n'
            'def x := Trusted.MirAst.lp64Layout\n'
            'def y := lp64Layout.aligns\n'
            'def z := «lp64Layout»\n'
        )
        self.assertEqual(layout_uses("Anneal/Framework.lean", code), [])
        errors = layout_uses("Anneal/Other/Framework.lean", code)
        self.assertEqual([e.split(":")[1] for e in errors], ["3", "4", "5"])


if __name__ == "__main__":
    unittest.main()
