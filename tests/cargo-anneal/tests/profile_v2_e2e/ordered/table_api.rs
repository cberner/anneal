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

// Only the native capture's ReadOnlyTable instances justify its default
// is_empty. Attach the write-side instances separately after checking the
// supplementary table bodies. ValueRead requires a still-live guard.
pub(super) fn report(
    manifest: &Value,
    source: &str,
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
    let (claims, mut report) = describe(methods, instances);
    link(&mut report, source);
    (claims, report)
}

// This small index reads only the three leading fields of each instance in
// the digest-checked projection. The emitter rejects quotes and escapes in
// a symbol. Do not infer selection from a suffix such as `::next`: four
// iterators share that suffix, as do methods outside this contract.
type Instances<'a> = BTreeMap<&'a str, BTreeMap<&'a str, (&'a str, &'a str)>>;

fn index(source: &str) -> Instances<'_> {
    let mut entries = BTreeMap::<_, BTreeMap<_, _>>::new();
    let mut lines = source.lines();
    for kind in ["words", "slices"] {
        for i in 0..203 {
            let heading = format!("def {kind}{i} : Instance :=");
            let line = lines.find(|line| line.ends_with(" : Instance :="));
            assert_eq!(line, Some(heading.as_str()), "unexpected table instance");
            let fields = lines.next().unwrap().strip_prefix("  ⟨\"").unwrap();
            let (definition, fields) = fields.split_once("\", \"").unwrap();
            let (symbol, fields) = fields.split_once("\", .").unwrap();
            let (role, _) = fields.split_once(", ").unwrap();
            let pair = entries.entry(role).or_default();
            assert!(
                pair.insert(kind, (definition, symbol)).is_none(),
                "duplicate {kind} role {role}"
            );
        }
    }
    assert_eq!(entries.len(), 203, "unpaired table roles");
    assert!(!lines.any(|line| line.ends_with(" : Instance :=")));
    entries
}

// Whereas the native capture selects individual body ids, the supplementary
// dispatch selects a role in each instance list. Keep both for is_empty:
// ReadOnlyTable is in the native program; Table uses the projected call.
type Coverage = (&'static str, &'static [&'static str], &'static str, &'static str);
const METHODS: &[Coverage] = &[
    (
        "<table::OwnedRange<K, V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["ownedNextBack"],
        "TableApi.PublicSteps",
        "TableProgress.Ranges",
    ),
    (
        "<table::OwnedRange<K, V> as core::iter::traits::iterator::Iterator>::next",
        &["ownedNext"],
        "TableApi.PublicSteps",
        "TableProgress.Ranges",
    ),
    (
        "<table::Range<'_, K, V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["borrowedNextBack"],
        "TableApi.PublicSteps",
        "TableProgress.Ranges",
    ),
    (
        "<table::Range<'a, K, V> as core::iter::traits::iterator::Iterator>::next",
        &["borrowedNext"],
        "TableApi.PublicSteps",
        "TableProgress.Ranges",
    ),
    (
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::lower_bound",
        &["readLowerBound"],
        "TableApi.BoundLaw",
        "TableApi.BoundLaw",
    ),
    (
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::range",
        &["readRange", "readAll", "readPair"],
        "TableApi.OpenLaw",
        "TableApi.OpenLaw",
    ),
    (
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::upper_bound",
        &["readUpperBound"],
        "TableApi.BoundLaw",
        "TableApi.BoundLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::first",
        &["writeFirst"],
        "TableApi.Reads",
        "TableApi.ReadLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::get",
        &["writeGet"],
        "TableApi.Reads",
        "TableApi.ReadLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::last",
        &["writeLast"],
        "TableApi.Reads",
        "TableApi.ReadLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::lower_bound",
        &["writeLowerBound"],
        "TableApi.BoundLaw",
        "TableApi.BoundLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::range",
        &["writeRange", "writeAll", "writePair"],
        "TableApi.OpenLaw",
        "TableApi.OpenLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::upper_bound",
        &["writeUpperBound"],
        "TableApi.BoundLaw",
        "TableApi.BoundLaw",
    ),
    (
        "<table::Table<'_, K, V> as table::ReadableTableMetadata>::len",
        &["writeLen"],
        "TableApi.Reads",
        "TableApi.ReadLaw",
    ),
    (
        "table::Cursor::<'a, K, V>::next",
        &["cursorNext"],
        "TableApi.CursorLaw",
        "TableApi.CursorLaw",
    ),
    (
        "table::Cursor::<'a, K, V>::peek_next",
        &["cursorPeekNext"],
        "TableApi.CursorLaw",
        "TableApi.CursorLaw",
    ),
    (
        "table::Cursor::<'a, K, V>::peek_prev",
        &["cursorPeekPrev"],
        "TableApi.CursorLaw",
        "TableApi.CursorLaw",
    ),
    (
        "table::Cursor::<'a, K, V>::prev",
        &["cursorPrev"],
        "TableApi.CursorLaw",
        "TableApi.CursorLaw",
    ),
    (
        "table::ReadOnlyTable::<K, V>::get_owned",
        &["readGetOwned"],
        "TableApi.LookupAt",
        "TableApi.ReadLaw",
    ),
    (
        "table::ReadOnlyTable::<K, V>::range_owned",
        &["readRangeOwned", "readAllOwned", "readPairOwned"],
        "TableApi.OpenLaw",
        "TableApi.OpenLaw",
    ),
    ("table::ReadableTable::iter", &["readIter", "writeIter"], "TableApi.Full", "TableApi.OpenLaw"),
    (
        "table::ReadableTableMetadata::is_empty",
        &["writeEmpty"],
        "TableApi.Reads",
        "TableApi.ReadLaw",
    ),
    (
        "table::Table::<'txn, K, V>::insert",
        &["writeInsert"],
        "Update.Public.Insert",
        "TableProgress.Mutations",
    ),
    (
        "table::Table::<'txn, K, V>::pop_first",
        &["writePopFirst"],
        "TableApi.Pop.Law",
        "TableApi.Pop.Progress",
    ),
    (
        "table::Table::<'txn, K, V>::pop_last",
        &["writePopLast"],
        "TableApi.Pop.Law",
        "TableApi.Pop.Progress",
    ),
    (
        "table::Table::<'txn, K, V>::remove",
        &["writeRemove"],
        "Update.Public.Remove",
        "TableProgress.Mutations",
    ),
    (
        "<(core::ops::range::Bound<KR>, core::ops::range::Bound<KR>) as key_range::KeyRange<K>>::key_bounds",
        &["pairBounds"],
        "TableApi.PairOpen",
        "TableApi.OpenLaw",
    ),
    (
        "<core::ops::range::Range<KR> as key_range::KeyRange<K>>::key_bounds",
        &["halfBounds"],
        "TableApi.HalfOpen",
        "TableApi.OpenLaw",
    ),
    (
        "<core::ops::range::RangeFull as key_range::KeyRange<K>>::key_bounds",
        &["fullBounds"],
        "TableApi.Full",
        "TableApi.OpenLaw",
    ),
    // Additional progress contracts include helper methods called by
    // the public wrappers. A callee here can be part of the enclosing
    // result, not a second public root. For #266 to #269 a terminal value
    // and state do not yet imply the full functional contract.
    (
        "<multimap_table::MultimapRange<'_, K, V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["outerBack"],
        "TableProgress.Multi.Nested",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::MultimapRange<'a, K, V> as core::iter::traits::iterator::Iterator>::next",
        &["outerNext"],
        "TableProgress.Multi.Nested",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::MultimapValue<'_, V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["multiBack"],
        "TableProgress.Multi.Law",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::MultimapValue<'_, V> as core::ops::drop::Drop>::drop",
        &["multiDrop"],
        "TableProgress.Multi.Final",
        "TableProgress.Multi.FreeLaw",
    ),
    (
        "<multimap_table::MultimapValue<'a, V> as core::iter::traits::iterator::Iterator>::next",
        &["multiNext"],
        "TableProgress.Multi.Law",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["ownedOuterBack"],
        "TableProgress.Multi.Nested",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::traits::iterator::Iterator>::next",
        &["ownedOuterNext"],
        "TableProgress.Multi.Nested",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::OwnedMultimapValue<V> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["ownedMultiBack"],
        "TableProgress.Multi.Law",
        "TableProgress.Multi.Law",
    ),
    (
        "<multimap_table::OwnedMultimapValue<V> as core::iter::traits::iterator::Iterator>::next",
        &["ownedMultiNext"],
        "TableProgress.Multi.Law",
        "TableProgress.Multi.Law",
    ),
    (
        "<table::CursorMut<'_, K, V> as core::ops::drop::Drop>::drop",
        &["cursorDrop"],
        "TableProgress.Flush.Closed",
        "TableProgress.Flush.Law",
    ),
    (
        "<table::ExtractIf<'_, K, V, F> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back",
        &["publicBack"],
        "TableProgress.Filter.Advance",
        "TableProgress.Park.Extraction",
    ),
    (
        "<table::ExtractIf<'_, K, V, F> as core::ops::drop::Drop>::drop",
        &["publicDrop"],
        "TableProgress.Filter.Finalize",
        "TableProgress.Park.Released",
    ),
    (
        "<table::ExtractIf<'a, K, V, F> as core::iter::traits::iterator::Iterator>::next",
        &["publicNext"],
        "TableProgress.Filter.Advance",
        "TableProgress.Park.Extraction",
    ),
    (
        "multimap_table::LeafKeyIter::<'a, V>::new",
        &["newLeafKeys"],
        "TableProgress.Multi.Constructed",
        "TableProgress.Multi.Opening",
    ),
    (
        "multimap_table::MultimapValue::<'a, V>::from_collection",
        &["collection"],
        "TableProgress.Multi.Constructed",
        "TableProgress.Multi.Opening",
    ),
    (
        "multimap_table::MultimapValue::<'a, V>::new_inline",
        &["newInline"],
        "TableProgress.Multi.Constructed",
        "TableProgress.Multi.Opening",
    ),
    (
        "multimap_table::MultimapValue::<'a, V>::new_subtree",
        &["newSubtree"],
        "TableProgress.Multi.Constructed",
        "TableProgress.Multi.Opening",
    ),
    (
        "multimap_table::LeafKeyIter::<'a, V>::next_key",
        &["inlineNext"],
        "TableProgress.Multi.Inline",
        "TableProgress.Multi.InlineLaw",
    ),
    (
        "multimap_table::LeafKeyIter::<'a, V>::next_key_back",
        &["inlineBack"],
        "TableProgress.Multi.Inline",
        "TableProgress.Multi.InlineLaw",
    ),
    (
        "multimap_table::MultimapValue::<'a, V>::is_empty",
        &["multiEmpty"],
        "TableProgress.Multi.metadata",
        "TableProgress.Multi.Law",
    ),
    (
        "multimap_table::MultimapValue::<'a, V>::len",
        &["multiLen"],
        "TableProgress.Multi.metadata",
        "TableProgress.Multi.Law",
    ),
    (
        "multimap_table::OwnedMultimapValue::<V>::is_empty",
        &["ownedMultiEmpty"],
        "TableProgress.Multi.metadata",
        "TableProgress.Multi.Law",
    ),
    (
        "multimap_table::OwnedMultimapValue::<V>::len",
        &["ownedMultiLen"],
        "TableProgress.Multi.metadata",
        "TableProgress.Multi.Law",
    ),
    (
        "multimap_table::OwnedMultimapValue::<V>::new",
        &["makeOwnedMulti"],
        "TableProgress.Multi.Nested",
        "TableProgress.Multi.Law",
    ),
    ("table::Cursor::<'_, K, V>::new", &["makeCursor"], "TableApi.BoundLaw", "TableApi.BoundLaw"),
    (
        "table::CursorMut::<'a, K, V>::close",
        &["cursorClose"],
        "TableProgress.Flush.Closed",
        "TableProgress.Flush.Law",
    ),
    (
        "table::CursorMut::<'a, K, V>::finish",
        &["cursorFinish"],
        "TableProgress.Flush.Closed",
        "TableProgress.Flush.Law",
    ),
    (
        "table::ExtractIf::<'a, K, V, F>::close",
        &["publicClose"],
        "TableProgress.Filter.Finalize",
        "TableProgress.Park.Released",
    ),
    (
        "table::ExtractIf::<'a, K, V, F>::new",
        &["wrapExtract"],
        "TableProgress.Filter.Open",
        "TableProgress.Park.Extraction",
    ),
    ("table::OwnedRange::<K, V>::new", &["makeOwnedRange"], "TableApi.OpenLaw", "TableApi.OpenLaw"),
    ("table::Range::<'_, K, V>::new", &["makeRange"], "TableApi.OpenLaw", "TableApi.OpenLaw"),
    (
        "table::ReadOnlyTable::<K, V>::range_in_bounds",
        &["readRangeInBounds"],
        "TableApi.OpenLaw",
        "TableApi.OpenLaw",
    ),
    (
        "table::Table::<'txn, K, V>::extract_if",
        &["extract"],
        "TableProgress.Filter.Open",
        "TableProgress.Park.Extraction",
    ),
    (
        "table::Table::<'txn, K, V>::extract_in_bounds",
        &["extractBounds"],
        "TableProgress.Filter.Open",
        "TableProgress.Park.Extraction",
    ),
    (
        "table::Table::<'txn, K, V>::range_in_bounds",
        &["writeRangeInBounds"],
        "TableApi.OpenLaw",
        "TableApi.OpenLaw",
    ),
    (
        "table::Table::<'txn, K, V>::retain",
        &["retain"],
        "TableProgress.Keep.Forward",
        "TableProgress.Keep.Law",
    ),
    (
        "table::Table::<'txn, K, V>::retain_in",
        &["retainIn"],
        "TableProgress.Keep.Forward",
        "TableProgress.Keep.Law",
    ),
    (
        "table::Table::<'txn, K, V>::retain_in_bounds",
        &["retainBounds"],
        "TableProgress.Keep.Forward",
        "TableProgress.Keep.Law",
    ),
];

fn definition(path: &str) -> String {
    // The supplementary capture prints the re-export. The main census
    // includes the private module in each trait's definition path.
    path.replace("core::iter::traits::iterator::Iterator>", "core::iter::Iterator>")
        .replace(
            "core::iter::traits::double_ended::DoubleEndedIterator>",
            "core::iter::DoubleEndedIterator>",
        )
        .replace("core::ops::drop::Drop>", "core::ops::Drop>")
        .replace("core::ops::range::", "core::ops::")
}

// The retained contract summary is rebuilt from this reviewed index, not
// copied from a previous report. The live verifier also checks the pinned
// definition of every indexed call, even without a separate API scan.
pub(super) fn progress_claims() -> BTreeMap<&'static str, Value> {
    let mut claims = BTreeMap::new();
    for &(path, roles, result, progress) in METHODS {
        for name in [result, progress] {
            assert!(closure::required(true).any(|(_, n)| n == name), "missing {name}");
        }
        for &role in roles {
            let call = json!({"definition": path, "result": result, "progress": progress});
            assert!(claims.insert(role, call).is_none(), "reused table role {role}");
        }
    }
    for required in [
        "Ordered.Calls",
        "TableProgress.Law",
        "TableProgress.Validation",
        "WalkProgress.Law",
        "TreeFlow.SpliceRun.Progress.Law",
        "Reloc.Law",
    ] {
        assert!(closure::required(true).any(|(_, n)| n == required), "missing {required}");
    }
    assert_eq!(claims.len(), 74);
    claims
}

pub(super) fn check_projection(source: &str) {
    checked(source);
}

fn checked(source: &str) -> Instances<'_> {
    let entries = index(source);
    let used = progress_claims();
    for (role, call) in &used {
        let expected = definition(call["definition"].as_str().unwrap());
        for &(name, _) in entries[role].values() {
            assert_eq!(name, expected, "wrong table definition for {role}");
        }
    }
    // Check coverage in both directions. The only selected local table
    // methods accounted for by the native program instead are the
    // three shared bodies. Closures have no independent census row.
    for (role, layouts) in &entries {
        for &(path, _) in layouts.values() {
            if *role == "packBound" {
                // This free function is not an associated method.
                assert_eq!(path, "table::bound_to_bytes");
            } else if in_scope(path) && !path.contains("::{closure#") {
                assert!(
                    used.contains_key(role)
                        || matches!(*role, "readLen" | "readEmpty" | "makeOwnedAccessGuard"),
                    "untracked projected method {role}: {path}",
                );
            }
        }
    }
    entries
}

fn link(report: &mut Value, source: &str) {
    let entries = checked(source);
    for &(path, roles, result, progress) in METHODS {
        let record = &mut report["methods"][path];
        assert!(record.is_object(), "missing table definition {path}");
        assert_ne!(record["surface"], "trait declaration");
        let mut instances = BTreeMap::new();
        for &role in roles {
            for (key, &(_, symbol)) in &entries[role] {
                let instance = json!({"key": key, "role": role});
                assert!(instances.insert(symbol, instance).is_none(), "duplicate {symbol}");
            }
        }
        assert_eq!(instances.len(), 2 * roles.len());
        let mut claim = json!({
            "module": super::TABLE_MODULE, "instances": instances,
            "result": result, "progress": progress,
        });
        let previous = record["projection"].take();
        if !previous.is_null() {
            assert_eq!(path, "table::ReadableTableMetadata::is_empty");
            claim["read_only"] = previous;
        }
        record["projection"] = claim;
    }
    report["supplementary"] = json!({
        "redb_revision": super::REVISION,
        "api_reference": "9203dbccaaf0021baab2898820f32888c4120197",
        "extractor": "ordered/table_mir.rs",
        "lean_sha256": super::TABLE_MIR,
        "instances_per_layout": entries.len(),
        "subjects": "TableApi.Subjects",
        "correspondence": "TableApi.Overlap.Linked",
        "theorem": "TableApi.Law",
        "chained_calls": "TableApi.SessionLaw",
        "progress": "Ordered.Calls",
        "validation": "TableProgress.Validation",
        "cursor_steps": "WalkProgress.Law",
        "split_propagation": "TreeFlow.SpliceRun.Progress.Law",
        "relocation": "Reloc.Law",
    });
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
            the listed instances under the page, transaction, projection and resource \
            contracts of Ordered.verify. Null means no linked table claim. A progress \
            claim covers a finite call, not exhaustion under cursor reversal. For \
            mutable cursors, predicates and multimaps the linked results describe \
            projected returns and finalization, not full map semantics. See #266 \
            (entry), #267 (mutable cursor), #268 (predicates) and #269 (multimap).",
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

// Updating this pin requires reviewing the complete mapping, not just
// membership of each declaration in the retained closure. In particular
// exchanging two valid result or progress names must change the digest.
#[test]
fn table_contracts_match_reviewed_roles() {
    let digest = Sha256::digest(serde_json::to_vec(METHODS).unwrap());
    assert_eq!(
        format!("{digest:x}"),
        "a5b81b3f0d3c8850e4a12432386ab1fb338449fefaef379f32347407d387f2fb",
        "review the definition, roles, result and progress of every changed entry",
    );
}

#[test]
fn extraction_claims_distinguish_opening_from_advancing() {
    let claims = progress_claims();
    for (role, result) in [
        ("extract", "TableProgress.Filter.Open"),
        ("extractBounds", "TableProgress.Filter.Open"),
        ("wrapExtract", "TableProgress.Filter.Open"),
        ("publicNext", "TableProgress.Filter.Advance"),
        ("publicBack", "TableProgress.Filter.Advance"),
    ] {
        let call = &claims[role];
        assert_eq!(call["result"], result, "wrong result for {role}");
        assert_eq!(call["progress"], "TableProgress.Park.Extraction", "wrong progress for {role}");
    }
}

#[test]
fn progress_roots_name_their_own_retained_contracts() {
    let mut roots = BTreeMap::new();
    for &(path, roles, result, progress) in METHODS {
        for decl in [result, progress] {
            assert!(closure::required(true).any(|(_, n)| n == decl), "missing {decl}");
        }
        for &role in roles {
            assert!(roots.insert(role, (path, progress)).is_none(), "duplicate {role}");
        }
    }
    for (roles, contract) in [
        (&["writeInsert", "writeRemove"][..], "TableProgress.Mutations"),
        (&["writePopFirst", "writePopLast"], "TableApi.Pop.Progress"),
        (&["ownedNextBack", "borrowedNext"], "TableProgress.Ranges"),
        (&["retain", "retainIn", "retainBounds"], "TableProgress.Keep.Law"),
        (
            &["publicNext", "publicBack", "extract", "extractBounds", "wrapExtract"],
            "TableProgress.Park.Extraction",
        ),
        (&["publicDrop", "publicClose"], "TableProgress.Park.Released"),
        (&["cursorDrop", "cursorClose"], "TableProgress.Flush.Law"),
        (
            &["multiNext", "ownedMultiBack", "outerBack", "ownedOuterNext"],
            "TableProgress.Multi.Law",
        ),
        (&["multiDrop"], "TableProgress.Multi.FreeLaw"),
        (&["collection", "newLeafKeys", "newInline", "newSubtree"], "TableProgress.Multi.Opening"),
    ] {
        for role in roles {
            assert_eq!(
                roots.get(role).map(|x| x.1),
                Some(contract),
                "wrong progress theorem: {role}"
            );
        }
    }
    assert_eq!(roots.len(), 74);
}

// Positioned and CursorStep start with a live inner cursor. The public
// contracts also cover the empty slot, and bounds return a transaction.
#[test]
fn bound_results_include_empty_and_live_cursors() {
    for role in
        ["readLowerBound", "readUpperBound", "writeLowerBound", "writeUpperBound", "makeCursor"]
    {
        let (_, _, result, progress) =
            METHODS.iter().find(|(_, roles, ..)| roles.contains(&role)).unwrap();
        assert_eq!((*result, *progress), ("TableApi.BoundLaw", "TableApi.BoundLaw"), "{role}");
    }
}

#[test]
fn cursor_results_include_the_empty_slot() {
    for role in ["cursorNext", "cursorPrev", "cursorPeekNext", "cursorPeekPrev"] {
        let (_, _, result, progress) =
            METHODS.iter().find(|(_, roles, ..)| roles.contains(&role)).unwrap();
        assert_eq!((*result, *progress), ("TableApi.CursorLaw", "TableApi.CursorLaw"), "{role}");
    }
}

// On a nonempty writer, acquiring the read snapshot can fail before
// the individual Count, LookupAt or Edge execution even starts.
#[test]
fn writer_read_results_include_open_errors() {
    for role in ["writeGet", "writeLen", "writeEmpty", "writeFirst", "writeLast"] {
        let (_, _, result, progress) =
            METHODS.iter().find(|(_, roles, ..)| roles.contains(&role)).unwrap();
        assert_eq!((*result, *progress), ("TableApi.Reads", "TableApi.ReadLaw"), "{role}");
    }
}

// Opens alone lets the caller pick the methods and endpoint encoding.
// The law binds the actual full, half-open and pair implementations.
#[test]
fn range_results_bind_the_concrete_wrappers() {
    for role in [
        "readRange",
        "readAll",
        "readPair",
        "writeRange",
        "writeAll",
        "writePair",
        "readRangeOwned",
        "readAllOwned",
        "readPairOwned",
        "makeOwnedRange",
        "makeRange",
        "readRangeInBounds",
        "writeRangeInBounds",
    ] {
        let (_, _, result, progress) =
            METHODS.iter().find(|(_, roles, ..)| roles.contains(&role)).unwrap();
        assert_eq!((*result, *progress), ("TableApi.OpenLaw", "TableApi.OpenLaw"), "{role}");
    }
}

#[test]
fn member_results_cover_both_storage_kinds_and_standalone_metadata() {
    let claims = progress_claims();
    for role in ["multiNext", "multiBack", "ownedMultiNext", "ownedMultiBack"] {
        assert_eq!(claims[role]["result"], "TableProgress.Multi.Law", "{role}");
    }
    for role in ["multiLen", "multiEmpty", "ownedMultiLen", "ownedMultiEmpty"] {
        assert_eq!(claims[role]["result"], "TableProgress.Multi.metadata", "{role}");
    }
}

#[test]
fn public_finalization_includes_the_implicit_drop() {
    let claims = progress_claims();
    for role in ["publicClose", "publicDrop"] {
        assert_eq!(claims[role]["result"], "TableProgress.Filter.Finalize", "{role}");
        assert_eq!(claims[role]["progress"], "TableProgress.Park.Released", "{role}");
    }
}

// Both claims include the empty-root case. Popped and FromStore alone
// require a located row and cannot cover a missing root.
#[test]
fn both_pop_roots_include_the_empty_case() {
    for role in ["writePopFirst", "writePopLast"] {
        let (_, _, result, progress) =
            METHODS.iter().find(|(_, roles, ..)| roles.contains(&role)).unwrap();
        assert_eq!((*result, *progress), ("TableApi.Pop.Law", "TableApi.Pop.Progress"));
    }
}

// A complete dispatch can still label the two endpoints backwards.
// Check the link against the generic definition, not just the role count.
#[test]
#[ignore = "requires the pinned redb checkout and compiler"]
fn table_projection_tracks_definitions() {
    let (dir, _) = super::stage_redb();
    let source = super::projection(&dir, include_str!("table_mir.rs"), super::TABLE_MIR);
    let mut report = json!({ "methods": {} });
    for &(path, ..) in METHODS {
        report["methods"][path] = json!({ "surface": "inherent" });
    }
    let check = |text: &str| link(&mut report.clone(), text);
    check(&source);
    let entries = index(&source);
    for role in [
        "collection",
        "newInline",
        "newSubtree",
        "newLeafKeys",
        "multiNext",
        "multiBack",
        "multiDrop",
        "outerNext",
        "outerBack",
        "retainScan",
        "extractStep",
        "extractBack",
        "rangeClose",
        "cursorFinish",
    ] {
        assert_eq!(entries.get(role).map(BTreeMap::len), Some(2), "missing {role}");
    }
    let swapped = source
        .replace("\", .writeFirst, ", "\", .temporary, ")
        .replace("\", .writeLast, ", "\", .writeFirst, ")
        .replace("\", .temporary, ", "\", .writeLast, ");
    assert_ne!(source, swapped);
    assert!(std::panic::catch_unwind(|| check(&swapped)).is_err());
}
