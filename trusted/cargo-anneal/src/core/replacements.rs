// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Equivalence claims that a verified specification makes about two functions
//! (`Trusted.MirSemantics.ReplacesV2`), as the target audit and receipts
//! record them.

use std::fmt;

use serde::{Deserialize, Serialize};

/// The label of the program that a run verifies.
pub const CAPTURED_PROGRAM: &str = "captured";

/// A function of an equivalence claim: a label for its program and its
/// identity key in that program.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReplacedFunction {
    pub program: String,
    pub function: String,
}

/// A proved claim that `replacement` can take the place of `original`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionReplacement {
    pub original: ReplacedFunction,
    pub replacement: ReplacedFunction,
}

impl fmt::Display for ReplacedFunction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({})", self.function, self.program)
    }
}

impl fmt::Display for FunctionReplacement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} -> {}", self.original, self.replacement)
    }
}

/// Reject claims that do not name two functions of known programs.
pub fn validate_replacements(replacements: &[FunctionReplacement]) -> Result<(), String> {
    for claim in replacements {
        for side in [&claim.original, &claim.replacement] {
            if side.program != CAPTURED_PROGRAM {
                return Err(format!("unknown program `{}` in replacements", side.program));
            }
            if side.function.trim().is_empty() {
                return Err("empty function identity in replacements".into());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn claim(program: &str, function: &str) -> FunctionReplacement {
        serde_json::from_value(json!({
            "original": {"program": "captured", "function": "rust-path-v1::f"},
            "replacement": {"program": program, "function": function},
        }))
        .unwrap()
    }

    #[test]
    fn accepts_and_renders_functions_of_the_captured_program() {
        let ok = claim("captured", "rust-path-v1::g");
        assert_eq!(validate_replacements(std::slice::from_ref(&ok)), Ok(()));
        assert_eq!(ok.to_string(), "rust-path-v1::f (captured) -> rust-path-v1::g (captured)");
    }

    #[test]
    fn rejects_unknown_programs_empty_identities_and_extra_fields() {
        for bad in [claim("other", "rust-path-v1::g"), claim("captured", " ")] {
            assert!(validate_replacements(&[bad.clone()]).is_err(), "{bad:?}");
        }
        let extra = json!({
            "original": {"program": "captured", "function": "f"},
            "replacement": {"program": "captured", "function": "g", "note": 1},
        });
        assert!(serde_json::from_value::<FunctionReplacement>(extra).is_err());
    }
}
