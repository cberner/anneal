# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Exercise Lean's negative verdict for closed mutation checks."""

import unittest

import check_guard_mutation


class KernelVerdictTests(unittest.TestCase):
    def test_private_helper_failures_do_not_refute_the_preceding_theorem(self):
        for modifier in ("private", "private noncomputable", "protected"):
            with self.subTest(modifier=modifier):
                fixture = (
                    "theorem target : True := trivial\n"
                    f"{modifier} def helper : Bool := false\n"
                )
                span = check_guard_mutation.find_theorem_line_span(
                    fixture, "target"
                )
                self.assertEqual(span, (1, 1))
                status, _ = check_guard_mutation.classify_refutation_failure(
                    1,
                    "Fixture.lean:2:5: error: Tactic `decide` proved that "
                    "the proposition\n  False\nis false\n",
                    "Fixture.lean",
                    span,
                )
                self.assertEqual(status, "ERROR")

    def test_classify_kernel_decision_on_target(self):
        fixture = "StepCoreDispatchRefutations.lean"
        header = f"{fixture}:31:5: error: "
        verdict = (
            "Tactic `decide` proved that the proposition\n"
            "  checkTag (run op) =\n    true\nis false"
        )
        other = header.replace("31:", "41:") + "Type mismatch"
        stuck = header + "Tactic `decide` failed to reduce"
        for rc, output, expected in (
            (1, header + verdict, "KILLED"),
            (1, "/tmp/" + header + verdict + "\n", "KILLED"),
            (1, header.replace("31:", "41:") + verdict, "ERROR"),
            (1, "Other" + header + verdict, "ERROR"),
            (1, header + verdict.replace("proposition", "result"), "ERROR"),
            (1, header + verdict.removesuffix("is false"), "ERROR"),
            (1, header + verdict + "\n" + header + verdict, "ERROR"),
            (1, stuck, "ERROR"),
            (1, stuck + "\n" + other, "ERROR"),
            (1, other + "\n" + header + verdict, "ERROR"),
            (1, header + verdict + "\n" + other, "ERROR"),
            (1, stuck + " using rfl", "ERROR"),
            (1, header + "Type mismatch", "KILLED"),
            (1, header + verdict.replace("run op", "deterministic timeout"), "ERROR"),
            (-9, header + verdict, "ERROR"),
            (0, "", "SURVIVED"),
        ):
            with self.subTest(rc=rc, output=output):
                actual, _ = check_guard_mutation.classify_refutation_failure(
                    rc, output, fixture, (28, 32)
                )
                self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
