// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! What a whole-crate receipt says about functions and constants with type or
//! const parameters.
//!
//! Capture verifies such a definition through its instances. Its census entry
//! has a `generic` object that lists them and says whether downstream crates
//! may create others. The entry is `selected` only if the listed instances are
//! all that can exist. The receipt repeats the other entries under
//! [`UNVERIFIED_GENERIC_ITEMS`].

use serde_json::Value;

/// The receipt field that names the generic definitions that the whole-crate
/// claim does not cover for every instance.
pub const UNVERIFIED_GENERIC_ITEMS: &str = "unverified_generic_items";

/// The assumption that a receipt with `count` such definitions states.
pub fn assumption(count: usize) -> String {
    format!(
        "the whole-crate claim covers the {count} generic definition(s) in \
         {UNVERIFIED_GENERIC_ITEMS} only for the instances listed there; downstream crates may \
         instantiate them with other arguments, or nothing in the crate instantiates them"
    )
}

/// Whether the claim can cover a definition of census kind `kind` completely.
/// A function needs an instance, since nothing else of it was verified. A
/// constant has none of its own, because a body that reads it holds its value.
pub fn is_covered(kind: &str, has_instances: bool, instantiable_downstream: bool) -> bool {
    let is_const = kind.starts_with("Const ") || kind.starts_with("AssocConst ");
    !instantiable_downstream && (is_const || has_instances)
}

/// Return the entries of `census` that belong in [`UNVERIFIED_GENERIC_ITEMS`],
/// in order, or say which entry is malformed or contradicts itself.
pub fn unverified(census: &[Value]) -> Result<Vec<&Value>, String> {
    let mut unverified = Vec::new();
    for item in census.iter().filter(|item| item.get("generic").is_some()) {
        let field = |name: &str| item.get(name);
        let path = field("path").and_then(Value::as_str).unwrap_or("<unnamed>");
        let malformed = || format!("census item `{path}` has a malformed `generic` entry");
        let kind = field("kind").and_then(Value::as_str).ok_or_else(malformed)?;
        let selected = field("selected").and_then(Value::as_bool).ok_or_else(malformed)?;
        let instances = item["generic"]["instances"].as_array().ok_or_else(malformed)?;
        let downstream =
            item["generic"]["instantiable_downstream"].as_bool().ok_or_else(malformed)?;
        let is_path = |value: &Value| value.as_str().is_some_and(|path| !path.trim().is_empty());
        if !instances.iter().all(is_path)
            || field("has_body") != Some(&Value::Bool(true))
            || field("required") != Some(&Value::Bool(true))
        {
            return Err(malformed());
        }
        if selected != is_covered(kind, !instances.is_empty(), downstream) {
            return Err(format!(
                "census item `{path}` has `selected: {selected}`, which contradicts its `generic` \
                 entry"
            ));
        }
        if !selected {
            unverified.push(item);
        }
    }
    Ok(unverified)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn item(kind: &str, selected: bool, instances: &[&str], downstream: bool) -> Value {
        json!({
            "def_id": 1, "path": "f", "kind": kind, "has_body": true, "selected": selected,
            "required": true,
            "generic": {"instances": instances, "instantiable_downstream": downstream}
        })
    }

    #[test]
    fn unverified_lists_the_definitions_that_can_have_other_instances() {
        let constant = "AssocConst { is_type_const: false }";
        let census = [
            json!({"path": "plain", "kind": "Fn", "selected": false, "required": true}),
            item("Fn", true, &["f::<u8>"], false),
            item("Fn", false, &["f::<u8>"], true),
            item("AssocFn", false, &[], false),
            item(constant, true, &[], false),
            item(constant, false, &[], true),
        ];
        assert_eq!(unverified(&census), Ok(vec![&census[2], &census[3], &census[5]]));
    }

    #[test]
    fn unverified_rejects_entries_that_claim_too_much_or_are_malformed() {
        for contradiction in [
            item("Fn", true, &["f::<u8>"], true),
            item("Fn", true, &[], false),
            item("Const { is_type_const: false }", true, &[], true),
            item("Fn", false, &["f::<u8>"], false),
        ] {
            let error = unverified(std::slice::from_ref(&contradiction)).unwrap_err();
            assert!(error.contains("contradicts"), "{contradiction}: {error}");
        }
        for (field, value) in [
            ("generic", json!(null)),
            ("generic", json!({"instances": ["f::<u8>"]})),
            ("generic", json!({"instances": [" "], "instantiable_downstream": false})),
            ("generic", json!({"instances": "f::<u8>", "instantiable_downstream": false})),
            ("selected", json!("true")),
            ("required", json!(false)),
            ("has_body", json!(false)),
            ("kind", json!(1)),
        ] {
            let mut malformed = item("Fn", true, &["f::<u8>"], false);
            malformed[field] = value;
            let error = unverified(std::slice::from_ref(&malformed)).unwrap_err();
            assert!(error.contains("malformed"), "{malformed}: {error}");
        }
    }
}
