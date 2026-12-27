# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Exercise Lean's negative verdict for closed mutation checks."""

from pathlib import Path
import re
import textwrap
import unittest

import check_guard_mutation


CI_DIR = Path(__file__).resolve().parent


class IsolatedTheoremTests(unittest.TestCase):
    FIXTURE = textwrap.dedent(
        """\
        namespace Guards

        /-- Not a theorem:
        theorem target : False := value -/
        def value : Nat := 1

        /-- The proof of `step` uses this one. -/
        theorem Value.base : value = 1 :=
          rfl

        private theorem step : value = 1 := by

          exact Value.base

        /-- `unused` does not matter for a guard with this theorem. -/
        theorem target :
            value = 1 :=
          step

        /-- A mutant may break this one, too. -/
        theorem unused : value = 1 :=
          target
        private def after : Nat := value

        end Guards
        """
    )

    def test_keeps_a_theorem_with_those_that_it_uses(self):
        for name, lines in (
            ("Value.base", {8, 9}),
            ("step", {8, 9, 11, 12, 13}),
            ("target", {8, 9, 11, 12, 13, 16, 17, 18}),
            ("unused", {8, 9, 11, 12, 13, 16, 17, 18, 21, 22}),
        ):
            with self.subTest(name=name):
                isolated = check_guard_mutation.isolate_theorem(
                    self.FIXTURE, name
                )
                old = self.FIXTURE.split("\n")
                new = isolated.split("\n")
                self.assertEqual(len(new), len(old))
                self.assertEqual(
                    {n: line for n, line in enumerate(new, 1) if line.strip()},
                    {
                        n: line
                        for n, line in enumerate(old, 1)
                        if n in lines | {1, 5, 23, 25} and line
                    },
                )

    def test_rejects_a_name_of_no_theorem_or_of_two(self):
        twice = self.FIXTURE + "theorem step : True := trivial\n"
        for find in (
            check_guard_mutation.isolate_theorem,
            check_guard_mutation.find_theorem_line_span,
        ):
            with self.subTest(find=find.__name__):
                with self.assertRaisesRegex(ValueError, "'value' not found"):
                    find(self.FIXTURE, "value")
                with self.assertRaisesRegex(ValueError, "two theorems named 'step'"):
                    find(twice, "target")

    def test_every_guard_keeps_the_line_of_its_theorem(self):
        for guard in check_guard_mutation.MIR_SEMANTICS_GUARDS:
            path = f"fixtures/guard_mutation/{guard.fixture_module}.lean"
            text = (CI_DIR / path).read_text(encoding="utf-8")
            isolated = check_guard_mutation.isolate_theorem(
                text, guard.theorem_name
            )
            with self.subTest(guard=guard.guard_id):
                self.assertEqual(
                    check_guard_mutation.find_theorem_line_span(
                        isolated, guard.theorem_name
                    )[0],
                    check_guard_mutation.find_theorem_line_span(
                        text, guard.theorem_name
                    )[0],
                )


class ProofStartTests(unittest.TestCase):
    def test_finds_the_proof_after_the_statement(self):
        # The mark is at the expected position.
        for marked in (
            "theorem t : True ¦:= trivial",
            "theorem t (n : Nat := 1) : n = n ¦:= by\n  have h := 1",
            "theorem t : f (g := 1) { x := 2 } ⟨3⟩ ¦:=\n  rfl",
            'theorem t : f "(" \'(\' x\' ¦:= rfl',
            "theorem t :\n    let a := 1\n    have h\n      : a = 1 := rfl\n"
            "    a = 1 ¦:=\n  rfl",
            "theorem t :\n    let f : Nat → Nat\n      | 0 => 1\n      | _ => 2\n"
            "    (f 0 == 1 || false) = true ¦:=\n  rfl",
        ):
            with self.subTest(marked):
                before, after = marked.split("¦")
                self.assertEqual(
                    check_guard_mutation.find_proof_start(before + after, "t"),
                    (before.count("\n") + 1, len(before.rpartition("\n")[2])),
                )

    def test_rejects_a_theorem_without_one(self):
        fixture = "theorem t : ∀ n : Nat, n = n\n  | _ => rfl\n"
        with self.assertRaisesRegex(ValueError, "'t' has no `:=`"):
            check_guard_mutation.find_proof_start(fixture, "t")


class NegatedTheoremTests(unittest.TestCase):
    def test_negates_a_decided_statement_in_place(self):
        fixture = textwrap.dedent(
            """\
            /-- The statement binds a name. -/
            theorem target :
                let one := 1
                one = 1 ∧ one ≠ 2 :=
              by decide +kernel

            theorem short : 1 = 1 := by decide
            theorem by_rfl : 1 = 1 := rfl
            theorem has_argument (n : Nat) : n = n ∨ 1 = 1 := by decide
            theorem does_more : 1 = 1 := by
              first | decide +kernel | rfl
            """
        )
        negated = check_guard_mutation.negate_decided_theorem(fixture, "target")
        self.assertEqual(
            negated.split("\n")[1:6],
            [
                "theorem target : ¬ (",
                "    let one := 1",
                "    one = 1 ∧ one ≠ 2 ) :=",
                "  by decide +kernel",
                "",
            ],
        )
        self.assertEqual(negated.count("\n"), fixture.count("\n"))
        negated = check_guard_mutation.negate_decided_theorem(fixture, "short")
        self.assertEqual(
            negated.split("\n")[6], "theorem short : ¬ ( 1 = 1 ) := by decide"
        )
        for name in ("by_rfl", "has_argument", "does_more"):
            with self.subTest(name=name):
                self.assertIsNone(
                    check_guard_mutation.negate_decided_theorem(fixture, name)
                )

    def test_lean_can_refute_every_decided_guard(self):
        """The runner accepts no message of `decide` as a kill, so a guard whose
        theorem uses it needs a negation."""
        for guard in check_guard_mutation.MIR_SEMANTICS_GUARDS:
            path = f"fixtures/guard_mutation/{guard.fixture_module}.lean"
            text = (CI_DIR / path).read_text(encoding="utf-8")
            start, end = check_guard_mutation.find_theorem_line_span(
                text, guard.theorem_name
            )
            theorem = "\n".join(text.split("\n")[start - 1 : end])
            with self.subTest(guard=guard.guard_id):
                self.assertEqual(
                    check_guard_mutation.negate_decided_theorem(
                        text, guard.theorem_name
                    )
                    is not None,
                    re.search(r"\bdecide\b", theorem.split("/--")[0]) is not None,
                )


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
                    "Fixture.lean:2:5: error: Type mismatch\n",
                    "Fixture.lean",
                    span,
                    check_guard_mutation.find_proof_start(fixture, "target"),
                )
                self.assertEqual(status, "ERROR")

    def test_failures_of_a_later_command_do_not_refute_the_theorem(self):
        for command in ("attribute [simp] value", "open Nat in", "example :"):
            with self.subTest(command=command):
                fixture = (
                    "theorem target : True :=\n  trivial\n\n"
                    f"theorem other : True :=\n  trivial\n{command}\n"
                )
                isolated = check_guard_mutation.isolate_theorem(
                    fixture, "target"
                )
                span = check_guard_mutation.find_theorem_line_span(
                    isolated, "target"
                )
                proof = check_guard_mutation.find_proof_start(isolated, "target")
                for line, expected in ((2, "KILLED"), (6, "ERROR")):
                    status, _ = (
                        check_guard_mutation.classify_refutation_failure(
                            1,
                            f"Fixture.lean:{line}:0: error: Type mismatch\n",
                            "Fixture.lean",
                            span,
                            proof,
                        )
                    )
                    self.assertEqual(status, expected)

    def test_only_an_error_in_the_proof_is_a_kill(self):
        fixture = "def one := 1\n\ntheorem target :\n    one = 1 :=\n  rfl\n"
        span = check_guard_mutation.find_theorem_line_span(fixture, "target")
        proof = check_guard_mutation.find_proof_start(fixture, "target")
        kill = "Fixture.lean:5:2: error: Type mismatch\n"
        other = "Fixture.lean:5:2: error: another failure\n"
        for output, expected in (
            (kill, "proof failed"),
            # Lean reports some errors at the start of the theorem.
            (f"Fixture.lean:3:0: error: not equal\n{kill}", "proof failed"),
            # "rfl" is in a directory, in a longer word, in a warning, in an
            # error with a name, and in one at the start of the theorem.
            (f"/tmp/rfl/{other}", "without a recognized"),
            (other.replace("another", "overflow"), "without a recognized"),
            (f"{other}Fixture.lean:5:2: warning: `rfl`\n", "without a recognized"),
            ("Fixture.lean:5:2: error(lean.x): `rfl`\n", "without a recognized"),
            (f"{other}Fixture.lean:3:0: error: `rfl`\n", "without a recognized"),
            # The mutant breaks the statement or another part of the fixture.
            (f"Fixture.lean:4:4: error: Type mismatch\n{kill}", "the statement"),
            (f"Fixture.lean:4:4: error(lean.x): message\n{kill}", "the statement"),
            (f"Fixture.lean:1:4: error: message\n{kill}", "errors only in"),
            (f"/tmp/PANIC/{kill}", "'PANIC'"),
        ):
            with self.subTest(output=output):
                status, detail = (
                    check_guard_mutation.classify_refutation_failure(
                        1, output, "Fixture.lean", span, proof
                    )
                )
                self.assertIn(expected, detail)
                self.assertEqual(
                    status, "KILLED" if expected == "proof failed" else "ERROR"
                )

    def test_no_message_of_decide_is_a_kill(self):
        fixture = "StepCoreDispatchRefutations.lean"
        header = f"{fixture}:31:5: error: "
        verdict = (
            "Tactic `decide` proved that the proposition\n"
            "  checkTag (run op) =\n    true\nis false"
        )
        for rc, output, expected in (
            (1, header + verdict, "ERROR"),
            (1, header + verdict.replace("run op", "rfl"), "ERROR"),
            (1, header + verdict + "\n" + header + "Type mismatch", "ERROR"),
            (1, header + "Tactic `decide` failed to reduce", "ERROR"),
            (1, header + "Type mismatch", "KILLED"),
            (-9, header + "Type mismatch", "ERROR"),
            (0, "", "SURVIVED"),
        ):
            with self.subTest(rc=rc, output=output):
                actual, _ = check_guard_mutation.classify_refutation_failure(
                    rc, output, fixture, (28, 32), (30, 4)
                )
                self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
