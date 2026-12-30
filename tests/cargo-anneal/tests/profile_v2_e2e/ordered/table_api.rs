// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Census the pinned table interfaces in both capture profiles. The
//! compiler lists associated functions, including private helpers,
//! without visibility. Keep the full list and review the classification
//! against the library when the pin changes. Inherited methods from
//! other crates have no definition in this census.

use std::collections::BTreeMap;

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{GUARD, METADATA, OWNED, READ_ONLY, READ_ONLY_METADATA, closure};

fn in_scope(path: &str) -> bool {
    let owner = path.strip_prefix('<').unwrap_or(path);
    owner.starts_with("table::")
        || owner.starts_with("multimap_table::")
        || owner.starts_with("tree_store::btree_base::AccessGuard")
        || owner.starts_with("db::TableHandle::")
        || owner.starts_with("db::MultimapTableHandle::")
        || owner.starts_with("db::UntypedTableHandle")
        || owner.starts_with("db::UntypedMultimapTableHandle")
        || owner.starts_with("db::TableDefinition")
        || owner.starts_with("db::MultimapTableDefinition")
        || owner.starts_with("key_range::")
        || path.contains(" as key_range::")
        || path.contains(" as table::")
        || path.contains(" as multimap_table::")
        || path.contains(" as db::TableHandle>")
        || path.contains(" as db::MultimapTableHandle>")
}

// Include trait declarations, defaults, implementations and helpers
// independently of selection and rustc's local numbering.
fn definitions(manifest: &Value) -> BTreeMap<&str, bool> {
    let mut methods = BTreeMap::new();
    for row in manifest["census"].as_array().unwrap() {
        if row["kind"] == "AssocFn" {
            let path = row["path"].as_str().unwrap();
            if in_scope(path) {
                let body = row["has_body"].as_bool().unwrap();
                assert!(methods.insert(path, body).is_none(), "duplicate method {path}");
            }
        }
    }
    methods
}

fn surface(owner: &str, name: &str, body: bool) -> &'static str {
    if !body {
        "trait declaration"
    } else if owner.trim_start_matches('<').starts_with("table::PanicGuard")
        || owner.starts_with("<transactions::SystemTableDefinition")
    {
        "internal"
    } else if owner.starts_with('<') {
        "trait implementation"
    } else if matches!(
        owner,
        METADATA | "table::ReadableTable" | "multimap_table::ReadableMultimapTable"
    ) {
        "trait default"
    } else if owner.starts_with("db::TableDefinition::")
        || owner.starts_with("db::MultimapTableDefinition::")
    {
        "inherent"
    } else if owner.starts_with("multimap_table::LeafKeyIter")
        || matches!(
            name,
            "new"
                | "new_subtree"
                | "new_subtree_free_on_drop"
                | "new_inline"
                | "from_collection"
                | "from_collection_free_on_drop"
                | "insert_inner"
                | "remove_inner"
                | "get_inner"
                | "range_in_bounds"
                | "extract_in_bounds"
                | "retain_in_bounds"
                | "check_usable"
                | "latch_error"
                | "finish"
                | "with_page"
                | "with_arc_page"
                | "with_owned_value"
                | "remove_on_drop"
                | "arc_view"
                | "entry_index"
        )
    {
        "internal"
    } else {
        "inherent"
    }
}

fn family(owner: &str, name: &str) -> &'static str {
    let ty = owner.strip_prefix('<').unwrap_or(owner);
    if ty.starts_with("multimap_table::")
        || ty.starts_with("db::Multimap")
        || ty.starts_with("db::UntypedMultimapTableHandle")
        || ty.contains(" as multimap_table::")
        || ty.ends_with(" as db::MultimapTableHandle>")
    {
        "multimap"
    } else if ty.starts_with("table::CursorMut")
        || matches!(name, "lower_bound_mut" | "upper_bound_mut")
    {
        "mutable cursor"
    } else if ty.starts_with("table::ExtractIf")
        || matches!(
            name,
            "extract_if" | "extract_in_bounds" | "retain" | "retain_in" | "retain_in_bounds"
        )
    {
        "predicate"
    } else if ty.starts_with("tree_store::btree_base::AccessGuardMut")
        || ty.starts_with("table::Entry")
        || ty.starts_with("table::OccupiedEntry")
        || ty.starts_with("table::VacantEntry")
        || matches!(name, "entry" | "get_mut" | "insert_reserve")
    {
        "entry or mutable guard"
    } else if matches!(name, "insert" | "remove") {
        "update"
    } else {
        "table"
    }
}

// An entry links a result predicate to the clause that supplies a finite
// run. In particular the default is_empty has evidence only for the
// listed ReadOnlyTable instances. ValueRead applies to guards returned
// under the read contract, while the client still holds the guard.
pub(super) fn report(
    manifest: &Value,
    instances: &BTreeMap<&str, BTreeMap<&str, usize>>,
) -> (BTreeMap<String, &'static str>, Value) {
    let methods = definitions(manifest);
    // Review the name and body-presence census whenever the API
    // changes, even if no selected caller invokes a new operation.
    let digest = Sha256::digest(serde_json::to_vec(&methods).unwrap());
    assert_eq!(
        format!("{digest:x}"),
        "9e6a26a5f15f44bae50c3e5bd65b32d6e842ea311c70c638cfc543098f785f08",
        "review changed table interfaces and coverage: {methods:?}",
    );
    describe(methods, instances)
}

fn describe(
    methods: BTreeMap<&str, bool>,
    instances: &BTreeMap<&str, BTreeMap<&str, usize>>,
) -> (BTreeMap<String, &'static str>, Value) {
    let mut entries = BTreeMap::new();
    for (path, body) in methods {
        let (owner, name) = path.rsplit_once("::").unwrap();
        entries.insert(
            path,
            json!({
                "surface": surface(owner, name, body),
                "family": family(owner, name),
                "projection": null,
            }),
        );
    }
    let mut claims = BTreeMap::new();
    for (method, result, progress) in [
        (format!("{READ_ONLY}::get"), "TableRead.Get", "TableRead.Law"),
        (format!("{READ_ONLY_METADATA}::len"), "TableRead.Length", "TableRead.Law"),
        (format!("{METADATA}::is_empty"), "TableRead.IsEmpty", "TableRead.Law"),
        (format!("{READ_ONLY}::first"), "TableRead.Edge.First", "TableRead.Edge.First"),
        (format!("{READ_ONLY}::last"), "TableRead.Edge.Last", "TableRead.Edge.Last"),
        (format!("{GUARD}::value"), "Point.ValueRead", "Point.Delivers"),
        (format!("{OWNED}::new"), "TableRead.Owned.Build", "TableRead.Owned.Law"),
        (format!("{OWNED}::value"), "TableRead.Owned.Read", "TableRead.Owned.Law"),
    ] {
        for claim in [result, progress] {
            assert!(closure::required(true).any(|(_, name)| name == claim), "missing {claim}");
        }
        let roots = &instances[method.as_str()];
        assert_eq!(roots.len(), 2, "missing instantiation for {method}");
        let entry = entries.get_mut(method.as_str()).unwrap();
        entry["projection"] = json!({
            "instances": roots,
            "result": result,
            "progress": progress,
        });
        assert!(claims.insert(method, result).is_none());
    }
    for &method in instances.keys().filter(|method| in_scope(method)) {
        assert!(claims.contains_key(method), "untracked table selection {method}");
    }
    let report = json!({
        "theorem": "Ordered.verify",
        "scope": "Local methods in this build, including helpers. Claims apply to \
            the listed instances under the read contracts, including live guard reads. \
            Null means no linked table claim.",
        "methods": entries,
    });
    (claims, report)
}

#[test]
fn census_includes_uncaptured_defaults_and_required_methods() {
    let manifest = json!({"census": [
        {"kind": "AssocFn", "path": "table::ReadableTable::get", "has_body": false},
        {"kind": "AssocFn", "path": "table::ReadableTable::iter", "has_body": true},
        {"kind": "AssocFn", "path": "db::Database::open", "has_body": true},
        {"kind": "AssocFn", "path": "<T as table::ReadableTableMetadata>::len", "has_body": true},
        {"kind": "Struct", "path": "table::Table"},
    ]});
    assert_eq!(
        definitions(&manifest),
        BTreeMap::from([
            ("table::ReadableTable::get", false),
            ("table::ReadableTable::iter", true),
            ("<T as table::ReadableTableMetadata>::len", true),
        ])
    );
    assert_eq!(surface("table::ReadableTable", "get", false), "trait declaration");
    assert_eq!(surface("table::ReadableTable", "iter", true), "trait default");
}

#[test]
fn distinguish_table_families_from_similarly_named_methods() {
    assert_eq!(family("table::Table", "insert"), "update");
    assert_eq!(family("table::OccupiedEntry", "insert"), "entry or mutable guard");
    assert_eq!(family("multimap_table::MultimapTable", "insert"), "multimap");
    assert_eq!(family("table::Table", "upper_bound_mut"), "mutable cursor");
    assert_eq!(family("table::ExtractIf", "close"), "predicate");
    assert_eq!(family("table::CursorMut", "close"), "mutable cursor");
}

#[test]
fn only_report_claims_for_the_selected_methods_and_receivers() {
    let names = [
        format!("{READ_ONLY}::get"),
        format!("{READ_ONLY_METADATA}::len"),
        format!("{METADATA}::is_empty"),
        format!("{READ_ONLY}::first"),
        format!("{READ_ONLY}::last"),
        format!("{GUARD}::value"),
        format!("{OWNED}::new"),
        format!("{OWNED}::value"),
    ];
    let mut methods: BTreeMap<_, _> = names.iter().map(|p| (p.as_str(), true)).collect();
    let owned = "table::ReadOnlyTable::<K, V>::get_owned";
    methods.insert(owned, true);
    let roots = BTreeMap::from([("word", 0), ("bytes", 1)]);
    let mut instances: BTreeMap<_, _> = names.iter().map(|p| (p.as_str(), roots.clone())).collect();
    let empty = names[2].as_str();
    let receivers =
        BTreeMap::from([("ReadOnlyTable<u64, u64>", 8), ("ReadOnlyTable<&[u8], &[u8]>", 9)]);
    instances.insert(empty, receivers);

    let (claims, report) = describe(methods.clone(), &instances);
    let entries = &report["methods"];
    assert_eq!(entries[owned]["surface"], "inherent");
    assert_eq!(entries[owned].get("projection"), Some(&Value::Null));
    assert!(!claims.contains_key(owned));
    assert_eq!(entries[empty]["surface"], "trait default");
    for (index, result, progress) in [
        (0, "TableRead.Get", "TableRead.Law"),
        (1, "TableRead.Length", "TableRead.Law"),
        (2, "TableRead.IsEmpty", "TableRead.Law"),
        (3, "TableRead.Edge.First", "TableRead.Edge.First"),
        (4, "TableRead.Edge.Last", "TableRead.Edge.Last"),
        (5, "Point.ValueRead", "Point.Delivers"),
        (6, "TableRead.Owned.Build", "TableRead.Owned.Law"),
        (7, "TableRead.Owned.Read", "TableRead.Owned.Law"),
    ] {
        let path = names[index].as_str();
        assert_eq!(claims[path], result);
        assert_eq!(
            entries[path]["projection"],
            json!({"instances": instances[path], "result": result, "progress": progress}),
        );
    }

    instances.insert(owned, roots);
    assert!(std::panic::catch_unwind(|| describe(methods.clone(), &instances)).is_err());
    instances.remove(owned);
    instances.get_mut(empty).unwrap().pop_first();
    assert!(std::panic::catch_unwind(|| describe(methods, &instances)).is_err());
}
