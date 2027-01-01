// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The starter of `cargo anneal init --replace`: a Profile v2 specification
//! that one function can take the place of another
//! (`Trusted.MirSemantics.ReplacesV2`), and its proof.

/// The prefix of every `Body.identity` key.
const IDENTITY_PREFIX: &str = "rust-path-v1::";

/// The module of the starter proof that compares the two functions.
pub(super) const PROOF_IMPORT: &str = "import Anneal.EquivV2\n";

/// The theorems of the starter before its main theorem. Lean limits the work
/// for one theorem, so each check has a theorem of its own.
pub(super) const THEOREMS: &str = "\
/-- `Anneal.AutoV2` checks all captured bodies. If it does not support one of
them, a goal about this body remains. Then prove `BodyVerifiedV2` by hand for
all bodies, and `property` with `Anneal.EquivV2.replaces_of_safe`. If the
functions can store a reference in the memory of their caller, for example
through a parameter `&mut Option<&T>`, prove `property` by hand. -/
theorem safe : Anneal.AutoV2.autoProgram Captured.program = true :=
  Anneal.AutoV2.autoProgram_each (by decide +kernel) (by
    repeat (first | exact .nil | refine .cons (by decide +kernel) ?_))

/-- `replaces_auto` runs both functions side by side in the kernel.
`replaces_direct_auto` does the same with functions that take no references to
their own locals or to constants. If both fail, the last alternative leaves a
hole. This also happens if a name in `Spec.lean` is no identity of a captured
function, or if a check needs more memory than Lean may use. The command that
`cargo anneal init` prints allows 4096 MiB. If that is not enough, pass a higher
limit, for example `--lean-memory-mb 8192`. -/
theorem property : Spec.specs.property Captured.program := by
  first
  | exact Anneal.EquivV2.replaces_auto safe safe
      ⟨rfl, rfl, rfl, rfl⟩ (by decide +kernel)
  | exact Anneal.EquivV2.Direct.replaces_direct_auto (by decide +kernel)
      safe safe (by decide +kernel) (by decide +kernel)
      ⟨rfl, rfl, rfl, rfl⟩ (by decide +kernel)
  | exact ?«no automatic proof: wrong name in Spec, or low --lean-memory-mb?»

";

/// The limits in the command that `cargo anneal init` prints. To compare two
/// functions, Lean can need more memory for compiling a proof than its default
/// limit allows. The audit exports the soundness proof of the checker with
/// every claim. That proof almost reaches the default limit of the export, and
/// it grows with the trusted model.
pub(super) const LIMIT_FLAGS: &str = " --lean-memory-mb 4096 --max-proof-export-bytes 402653184";

pub(super) const PROOF_NOTE: &str = "\
`Proof.lean` proves the specification if the automatic checkers support all
  captured bodies and can match the two functions. Otherwise its theorem `safe`
  or `property` is incomplete, and verification fails until you complete it.";

pub(super) const PROFILE_NOTE: &str = "
The starter checks only if capture emits MIR Profile v2
(`program.mir_profile_version = 2`). `ReplacesV2` is not defined for Profile v1,
which capture uses if no captured function needs more than scalars.
";

/// The two functions of `init --replace`, as paths of the package.
pub(super) struct Replacement {
    original: String,
    replacement: String,
}

impl Replacement {
    /// Read the values of `--replace`, of which clap provides two.
    pub(super) fn new(paths: &[String]) -> Result<Self, String> {
        let [original, replacement] = paths else {
            return Err("--replace takes the original and the replacement".into());
        };
        for path in [original, replacement] {
            if path.trim().is_empty() || path.contains(char::is_control) {
                return Err("--replace function path cannot be empty or multiline".into());
            }
        }
        Ok(Self { original: original.clone(), replacement: replacement.clone() })
    }

    /// `--select` options for both functions, quoted for a shell if necessary.
    pub(super) fn select_flags(&self) -> String {
        let mut paths = vec![definition_path(&self.original)];
        let replacement = definition_path(&self.replacement);
        if replacement != paths[0] {
            paths.push(replacement);
        }
        paths.iter().map(|path| format!(" --select {}", shell_word(path))).collect()
    }

    pub(super) fn spec_lean(&self) -> String {
        let (f, g) = (identity(&self.original), identity(&self.replacement));
        format!(
            "\
module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The second function can take the place of the first one. Both get the same
valid arguments and memory. Whenever the first returns, the second always
returns the same result and leaves the same memory. Where the first panics or
runs forever, the second may do anything safe. Neither has undefined behavior or
leaves its caller a dangling reference.

Each name is an `identity` of `program.bodies` in `capture/capture.json`, which
`cargo anneal verify --artifacts <dir>` keeps. The identity of a trait method
or of a generic instance can differ from its path.

For a target that is big-endian or has another data layout than `x86_64`, copy
the `attribute [instance]` lines of the captured module to before this
definition. -/
def specs : SpecsV2 where
  safety := fun _ _ => True
  property := fun p =>
    ReplacesV2
      p {}
      p {}

end Spec

end
",
            lean_string(&f),
            lean_string(&g)
        )
    }
}

/// The path that `--select` takes for a path or an identity key.
fn definition_path(path: &str) -> &str {
    let path = path.trim();
    path.strip_prefix(IDENTITY_PREFIX).unwrap_or(path)
}

/// The `Body.identity` key of a function that is neither a trait method nor a
/// generic instance.
fn identity(path: &str) -> String {
    format!("{IDENTITY_PREFIX}{}", definition_path(path))
}

/// `text` as a Lean string literal.
fn lean_string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `text` as one word of a POSIX shell command.
fn shell_word(text: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | ':' | '-' | '.' | '/');
    if text.chars().all(plain) {
        text.to_owned()
    } else {
        format!("'{}'", text.replace('\'', "'\\''"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn replacement(original: &str, replacement: &str) -> Result<Replacement, String> {
        Replacement::new(&[original.to_owned(), replacement.to_owned()])
    }

    #[test]
    fn names_both_functions_by_identity() {
        let pair = replacement("sum::slow", "rust-path-v1::sum::fast").unwrap();
        let spec = pair.spec_lean();
        assert!(
            spec.contains(
                "ReplacesV2\n      p \"rust-path-v1::sum::slow\"\n      \
                 p \"rust-path-v1::sum::fast\"\n"
            ),
            "{spec}"
        );
        assert!(spec.lines().all(|line| line.chars().count() <= 80), "{spec}");
        assert!(!spec.contains("import Anneal") && !spec.contains("sorry"), "{spec}");
        assert_eq!(pair.select_flags(), " --select sum::slow --select sum::fast");
        let same = replacement("sum::fast ", "rust-path-v1::sum::fast").unwrap();
        assert_eq!(same.select_flags(), " --select sum::fast");
    }

    #[test]
    fn quotes_paths_for_lean_and_the_shell() {
        let trait_path = "<Octet as std::ops::Add>::add";
        let pair = replacement(trait_path, trait_path).unwrap();
        assert_eq!(pair.select_flags(), " --select '<Octet as std::ops::Add>::add'");
        assert_eq!(shell_word("it's"), "'it'\\''s'");
        assert_eq!(lean_string("a\"b\\c"), "\"a\\\"b\\\\c\"");
    }

    #[test]
    fn rejects_empty_multiline_and_missing_paths() {
        for (original, new) in [("", "f"), ("f", " "), ("f\ng", "f"), ("f", "g\u{0}")] {
            assert!(replacement(original, new).is_err(), "{original:?} {new:?}");
        }
        assert!(Replacement::new(&["f".to_owned()]).is_err());
    }
}
