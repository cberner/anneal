// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The starter of `cargo anneal init --replace` and
//! `cargo anneal init --baseline-manifest-path`: a Profile v2 specification
//! that one function can take the place of another
//! (`Trusted.MirSemantics.ReplacesV2`), and its proof.

use std::path::{Path, PathBuf};

use super::InitArgs;

/// The prefix of every `Body.identity` key.
const IDENTITY_PREFIX: &str = "rust-path-v1::";

/// The module of the starter proof that compares the two functions.
pub(super) const PROOF_IMPORT: &str = "import Anneal.EquivV2\n";

/// The first theorem of the starter. Lean limits the work for one theorem, so
/// each check has a theorem of its own.
const SAFE: &str = "\
/-- `Anneal.AutoV2` checks all captured bodies. If it does not support one of
them, a goal about this body remains. Then prove `BodyVerifiedV2` by hand for
all bodies, and `property` with `Anneal.EquivV2.replaces_of_safe`. If the
functions can store a reference in the memory of their caller, for example
through a parameter `&mut Option<&T>`, prove `property` by hand. -/
theorem safe : Anneal.AutoV2.autoProgram Captured.program = true :=
  Anneal.AutoV2.autoProgram_each (by decide +kernel) (by
    repeat (first | exact .nil | refine .cons (by decide +kernel) ?_))
";

/// The same as `SAFE` for the baseline, and what else a comparison of two
/// programs needs.
const BASELINE_THEOREMS: &str = "
/-- The same for the bodies of the baseline. -/
theorem baseline_safe :
    Anneal.AutoV2.autoProgram Captured.Baseline.program = true :=
  Anneal.AutoV2.autoProgram_each (by decide +kernel) (by
    repeat (first | exact .nil | refine .cons (by decide +kernel) ?_))

/-- Both programs come from the same build. The last part is false if a captured
body of the baseline detects x86 features at run time. `ReplacesV2` cannot hold
then. -/
theorem same_build :
    SameBuildV2 Captured.Baseline.program Captured.program :=
  .inr ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩
";

/// The memory limit in the command that `cargo anneal init` prints. To compare
/// two functions, Lean can need more than its default limit for compiling a
/// proof.
pub(super) const LEAN_MEMORY_FLAG: &str = " --lean-memory-mb 4096";

pub(super) const PROOF_NOTE: &str = "\
`Proof.lean` proves the specification if the automatic checkers support all
  captured bodies and can match the two functions. Otherwise one of its theorems
  is incomplete, and verification fails until you complete it.";

pub(super) const PROFILE_NOTE: &str = "
The starter checks only if capture emits MIR Profile v2
(`program.mir_profile_version = 2`). `ReplacesV2` is not defined for Profile v1,
which capture uses if no captured function needs more than scalars.
";

/// The two functions of the starter, as paths of the package.
pub(super) struct Replacement {
    original: String,
    replacement: String,
    /// The manifest of the revision that has the original. Without one, the
    /// package has both functions.
    baseline: Option<PathBuf>,
}

impl Replacement {
    /// The functions that `args` compares, if any.
    pub(super) fn from_args(args: &InitArgs) -> Result<Option<Self>, String> {
        let (option, original, replacement) =
            match (&args.baseline_manifest_path, &args.select, args.replace.as_deref()) {
                (Some(_), Some(function), None) => ("--select", function, function),
                (None, _, Some([original, replacement])) => ("--replace", original, replacement),
                (None, _, None) => return Ok(None),
                _ => {
                    return Err("give either --replace with the original and the replacement, or \
                                --baseline-manifest-path with --select"
                        .into());
                }
            };
        for path in [original, replacement] {
            if path.trim().is_empty() || path.contains(char::is_control) {
                return Err(format!("{option} function path cannot be empty or multiline"));
            }
        }
        Ok(Some(Self {
            original: original.clone(),
            replacement: replacement.clone(),
            baseline: args.baseline_manifest_path.clone(),
        }))
    }

    /// The manifest of the revision that has the original, if the package does
    /// not have it.
    pub(super) fn baseline(&self) -> Option<&Path> {
        self.baseline.as_deref()
    }

    /// The options of `cargo anneal verify` that capture both functions, quoted
    /// for a shell if necessary.
    pub(super) fn verify_flags(&self) -> String {
        let mut paths = vec![definition_path(&self.original)];
        let replacement = definition_path(&self.replacement);
        if replacement != paths[0] {
            paths.push(replacement);
        }
        let mut flags: String =
            paths.iter().map(|path| format!(" --select {}", shell_word(path))).collect();
        if let Some(baseline) = &self.baseline {
            let manifest = shell_word(&baseline.display().to_string());
            flags.push_str(&format!(" --baseline-manifest-path {manifest}"));
        }
        flags
    }

    /// The specification that the canonical claim uses.
    pub(super) fn specs(&self) -> &'static str {
        match self.baseline {
            None => "Spec.specs",
            Some(_) => "(Spec.specs Captured.Baseline.program)",
        }
    }

    /// The theorems of the starter before its main theorem.
    pub(super) fn theorems(&self) -> String {
        let (baseline, statement, old, build) = match self.baseline {
            None => ("", " Spec.specs.property Captured.program", "safe", "(.inl rfl)"),
            Some(_) => (
                BASELINE_THEOREMS,
                "\n    (Spec.specs Captured.Baseline.program).property Captured.program",
                "baseline_safe",
                "same_build",
            ),
        };
        format!(
            "\
{SAFE}{baseline}
/-- `replaces_auto` runs both functions side by side in the kernel.
`replaces_direct_auto` does the same with functions that take no references to
their own locals or to constants. If both fail, the last alternative leaves a
hole. This also happens if a name in `Spec.lean` is no identity of a captured
function, or if a check needs more memory than Lean may use. The command that
`cargo anneal init` prints allows 4096 MiB. If that is not enough, pass a higher
limit, for example `--lean-memory-mb 8192`. -/
theorem property :{statement} := by
  first
  | exact Anneal.EquivV2.replaces_auto {old} safe
      {build} (by decide +kernel)
  | exact Anneal.EquivV2.Direct.replaces_direct_auto (by decide +kernel)
      {old} safe (by decide +kernel) (by decide +kernel)
      {build} (by decide +kernel)
  | exact ?«no automatic proof: wrong name in Spec, or low --lean-memory-mb?»

"
        )
    }

    pub(super) fn spec_lean(&self) -> String {
        let (f, g) = (identity(&self.original), identity(&self.replacement));
        let (summary, names, parameter, old) = match self.baseline {
            None => (
                "The second function can take the place of the first one.",
                "Each name is an `identity` of `program.bodies` in `capture/capture.json`, which\n\
                 `cargo anneal verify --artifacts <dir>` keeps. The identity of a trait method\n\
                 or of a generic instance can differ from its path.",
                "",
                "p",
            ),
            Some(_) => (
                "The second function can take the place of the first one, which belongs to\n\
                 `baseline`, the program of `--baseline-manifest-path`.",
                "Each name is an `identity` of `program.bodies` in `capture/capture.json`, or in\n\
                 `baseline/capture/capture.json` for the first one. The option\n\
                 `--artifacts <dir>` of `cargo anneal verify` keeps these files. The identity of\n\
                 a trait method or of a generic instance can differ from its path.",
                "(baseline : Program) ",
                "baseline",
            ),
        };
        format!(
            "\
module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- {summary}

Both get the same valid arguments and memory. Whenever the first returns, the
second always returns the same result and leaves the same memory. Where the
first panics or runs forever, the second may do anything safe. Neither has
undefined behavior or leaves its caller a dangling reference.

{names}

For a target that is big-endian or has another data layout than `x86_64`, copy
the `attribute [instance]` lines of the captured module to before this
definition. -/
def specs {parameter}: SpecsV2 where
  safety := fun _ _ => True
  property := fun p =>
    ReplacesV2
      {old} {}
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

    fn args(select: Option<&str>, replace: Option<&[&str]>, baseline: Option<&str>) -> InitArgs {
        InitArgs {
            manifest_path: None,
            baseline_manifest_path: baseline.map(PathBuf::from),
            proof_dir: None,
            select: select.map(str::to_owned),
            standalone: false,
            profile: Default::default(),
            replace: replace.map(|paths| paths.iter().map(|&path| path.to_owned()).collect()),
        }
    }

    fn replacement(original: &str, replacement: &str) -> Result<Replacement, String> {
        Replacement::from_args(&args(None, Some(&[original, replacement]), None))
            .map(Option::unwrap)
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
        assert_eq!(pair.verify_flags(), " --select sum::slow --select sum::fast");
        let same = replacement("sum::fast ", "rust-path-v1::sum::fast").unwrap();
        assert_eq!(same.verify_flags(), " --select sum::fast");
        assert!(pair.baseline().is_none());
        assert_eq!(pair.specs(), "Spec.specs");
    }

    #[test]
    fn compares_a_function_with_the_baseline() {
        let args = args(Some("sum::fast"), None, Some("old rev/Cargo.toml"));
        let pair = Replacement::from_args(&args).unwrap().unwrap();
        assert_eq!(pair.baseline(), Some(Path::new("old rev/Cargo.toml")));
        assert_eq!(
            pair.verify_flags(),
            " --select sum::fast --baseline-manifest-path 'old rev/Cargo.toml'"
        );
        let spec = pair.spec_lean();
        for part in [
            "def specs (baseline : Program) : SpecsV2 where\n",
            "ReplacesV2\n      baseline \"rust-path-v1::sum::fast\"\n      \
             p \"rust-path-v1::sum::fast\"\n",
        ] {
            assert!(spec.contains(part), "missing {part:?}: {spec}");
        }
        assert!(spec.lines().all(|line| line.chars().count() <= 80), "{spec}");
        let theorems = pair.theorems();
        let property = format!("{}.property", pair.specs());
        assert!(theorems.contains(&property), "{theorems}");
        assert!(theorems.lines().all(|line| line.chars().count() <= 80), "{theorems}");
    }

    #[test]
    fn quotes_paths_for_lean_and_the_shell() {
        let trait_path = "<Octet as std::ops::Add>::add";
        let pair = replacement(trait_path, trait_path).unwrap();
        assert_eq!(pair.verify_flags(), " --select '<Octet as std::ops::Add>::add'");
        assert_eq!(shell_word("it's"), "'it'\\''s'");
        assert_eq!(lean_string("a\"b\\c"), "\"a\\\"b\\\\c\"");
    }

    #[test]
    fn rejects_empty_multiline_and_missing_paths() {
        for (original, new) in [("", "f"), ("f", " "), ("f\ng", "f"), ("f", "g\u{0}")] {
            assert!(replacement(original, new).is_err(), "{original:?} {new:?}");
        }
        for bad in [
            args(None, Some(&["f"]), None),
            args(None, None, Some("Cargo.toml")),
            args(Some(" "), None, Some("Cargo.toml")),
            args(None, Some(&["f", "f"]), Some("Cargo.toml")),
        ] {
            assert!(Replacement::from_args(&bad).is_err());
        }
        assert!(Replacement::from_args(&args(Some("f"), None, None)).unwrap().is_none());
    }
}
