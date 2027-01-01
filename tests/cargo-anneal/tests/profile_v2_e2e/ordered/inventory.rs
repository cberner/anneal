// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Record every supplementary program in an ordered-map verification.
//! The primary selection and its contracts are in the verifier receipt.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

#[derive(Default)]
pub(crate) struct Inventory {
    programs: BTreeMap<String, Value>,
    sources: BTreeMap<String, String>,
}

/// Do not copy the host paths or environment in capture.json. The resolved
/// roots include the concrete generic arguments, even in a mixed program.
/// Keep CLI and attribute declarations separate from reachable callees.
/// An adapter can declare unused stubs or instantiate one stub repeatedly.
pub(super) fn describe(manifest: &Value) -> Value {
    let config = &manifest["configuration"];
    let tb = config["experimental_tree_borrows"] == true;
    let program = &manifest["program"];
    assert_eq!(program["mir_profile_version"], if tb { 3 } else { 2 });
    let bodies = program["bodies"].as_array().unwrap();
    let name = |body: &Value| {
        body["identity"].as_str().unwrap().strip_prefix("rust-path-v1::").unwrap().to_owned()
    };
    let external: BTreeMap<_, _> = bodies
        .iter()
        .enumerate()
        .filter(|(_, b)| b["is_external"] == true)
        .map(|(i, b)| (i, name(b)))
        .collect();
    let roots: BTreeSet<_> = manifest["selected"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["path"].as_str().unwrap())
        .collect();
    assert_eq!(roots.len(), manifest["selected"].as_array().unwrap().len());
    assert!(!roots.is_empty());
    let stubs = config.get("assumed_stubs").cloned().unwrap_or_else(|| json!([]));
    assert!(external.is_empty() || !stubs.as_array().unwrap().is_empty());
    json!({
        "origin": config["crate_name"],
        "rustc": manifest["compiler"]["commit"],
        "target": config["target"],
        "profile": if tb { "experimental-tree-borrows" } else { "v2" },
        "selected": roots,
        "bodies": bodies.len(),
        "external_bodies": external,
        "stub_declarations": stubs,
    })
}

impl Inventory {
    pub(crate) fn capture(&mut self, module: &str, dir: &Path) {
        let raw = fs::read(dir.join("capture.json")).unwrap();
        let item = describe(&serde_json::from_slice(&raw).unwrap());
        let tb = module.ends_with("Mir");
        assert_eq!(item["profile"], if tb { "experimental-tree-borrows" } else { "v2" });
        if matches!(module, "FlowMir" | "FillMir") {
            assert!(!item["stub_declarations"].as_array().unwrap().is_empty());
        }
        // WordProgram and ByteProgram have multiple source files. The
        // mutator emitter records the digest of every renamed part.
        if !matches!(module, "WordProgram" | "ByteProgram") {
            self.source(module, &super::super::supplemental_mir(dir, module));
        }
        if let Some(previous) = self.programs.insert(module.to_owned(), item) {
            assert_eq!(previous, self.programs[module], "inconsistent {module} captures");
        }
    }

    pub(crate) fn source(&mut self, module: &str, text: &str) {
        let digest = format!("{:x}", Sha256::digest(text.as_bytes()));
        if let Some(previous) = self.sources.insert(module.to_owned(), digest) {
            assert_eq!(previous, self.sources[module], "conflicting {module} sources");
        }
    }

    /// Join generated inputs to the independent replay inventory. The scan,
    /// table and relocation drivers read redb directly. Their Lean specs
    /// compare overlapping projections with two native captures each.
    /// Mutable cursors use a separate projection with checked method slots.
    pub(super) fn bind(mut self, audit: &Value) -> BTreeMap<String, Value> {
        let mut bound = BTreeMap::new();
        for source in audit["sources"].as_array().unwrap() {
            let module = source["module"].as_str().unwrap();
            if source["role"] != "specification" {
                continue;
            }
            let part = module.starts_with("WordPart") || module.starts_with("BytePart");
            if part {
                let expected = self.sources.remove(module).expect("unlisted program shard");
                assert_eq!(
                    source["sourceSha256"], expected,
                    "replayed source differs for {module}"
                );
                continue;
            }
            let mut item = match module {
                "ScanMir" => json!({
                    "extractor": "cursor/scan_mir.rs",
                    "driver": "cursor/project.rs",
                    "redb_revision": super::REVISION,
                    "checked_against": ["RangeMir", "RangeSeq"],
                    "correspondence": "Scan.NativeView.Both",
                }),
                super::TABLE_MODULE => json!({
                    "extractor": "ordered/table_mir.rs",
                    "redb_revision": super::REVISION,
                    "checked_against": ["PublicMir", "PublicSeq"],
                    "correspondence": "TableApi.Overlap.Linked",
                    "subjects": "TableApi.Subjects",
                    "progress": "Ordered.Calls",
                    "progress_claims": super::table_api::progress_claims(),
                    "progress_extractor": "ordered/progress_mir.rs",
                    "api_reference": "9203dbccaaf0021baab2898820f32888c4120197",
                    "scope": "Read-only len, is_empty and OwnedAccessGuard::new overlap. \
                        Other methods use the supplementary value projection.",
                }),
                "MultiMir" => json!({
                    "extractor": "ordered/multi_mir.rs",
                    "driver": "redb_transactions/projection.rs",
                    "redb_revision": super::REVISION,
                    "projection": "Ordered.Multimap.Law",
                    "scope": "Generic PostCleanup control and value origins on successful paths. \
                        No typed capture, alias, drop-glue or memory-safety claim for these bodies.",
                }),
                "MutMir" => json!({
                    "extractor": "cursor/edit_mir.rs",
                    "driver": "cursor/project.rs",
                    "redb_revision": super::REVISION,
                    "specializations": {"words": "u64", "slices": "&[u8]"},
                    "instances_per_specialization": 96,
                    "projection": "MutCursor.Both",
                    "methods": super::table_api::cursor_claims(),
                }),
                "RelocInput" => json!({
                    "extractor": "relocate/reloc_mir.rs",
                    "redb_revision": super::REVISION,
                    "checked_against": ["MoveMir", "MoveSeq"],
                    "correspondence": "Reloc.NativeView.Both",
                    "external_implementations": {
                        "getPage": {"index": 12, "path": super::GET_PAGE},
                        "getMut": {"index": 13, "path": super::GET_MUT},
                        "freePage": {"index": 19, "path": super::FREE_IF_UNCOMMITTED},
                    },
                }),
                "EntryMir" => json!({"projection_of": ["WordProgram", "ByteProgram"]}),
                name if name.ends_with("Mir")
                    || name.ends_with("Seq")
                    || matches!(name, "WordProgram" | "ByteProgram") =>
                {
                    self.programs.remove(name).unwrap_or_else(|| panic!("unlisted capture {name}"))
                }
                _ => continue,
            };
            let sha = source["sourceSha256"].as_str().unwrap();
            let expected = self.sources.remove(module).expect("unlisted generated input");
            assert_eq!(sha, expected, "replayed source differs for {module}");
            item["lean_sha256"] = json!(sha);
            assert!(bound.insert(module.to_owned(), item).is_none());
        }
        assert!(self.sources.is_empty(), "generated input missing from replay");
        assert!(self.programs.is_empty(), "capture missing from replay");
        for program in bound.values() {
            for key in ["projection_of", "checked_against"] {
                for name in program[key].as_array().into_iter().flatten() {
                    let name = name.as_str().unwrap();
                    let native =
                        bound.get(name).unwrap_or_else(|| panic!("missing generated input {name}"));
                    if let Some(services) = program["external_implementations"].as_object() {
                        for (method, service) in services {
                            let index = service["index"].as_u64().unwrap().to_string();
                            assert_eq!(
                                native["external_bodies"][index], service["path"],
                                "{name} must declare {method} as an external service"
                            );
                        }
                    }
                }
            }
        }
        bound
    }
}

// Resolve just the generic forms in the native capture selections.
// rustc prints the definition's path for a non-generic selection. For
// an instantiation it erases lifetimes and qualifies the range type.
impl super::Selection for BTreeSet<String> {
    fn root(&mut self, owner: &str, method: &str, args: &[&str]) {
        let pair = |k: &str, v: &str| {
            assert!(owner.contains("<K, V>"));
            owner.replace("<K, V>", &format!("<{k}, {v}>"))
        };
        let range = |ty: &str| ty.replace("core::ops::Range", "core::ops::range::Range");
        let name = match args {
            [] => format!("{owner}::{method}"),
            [v] if owner == super::GUARD => {
                let guard = owner.replace("<'a, V>", &format!("<'_, {v}>"));
                format!("{guard}::{method}")
            }
            [v] if owner == super::OWNED => {
                let guard = owner.replace("<V>", &format!("<{v}>"));
                format!("{guard}::{method}")
            }
            [table] if owner == super::METADATA => format!("<{table} as {owner}>::{method}"),
            [k] => format!("{owner}::{method}::<{k}>"),
            [k, v] => format!("{}::{method}", pair(k, v)),
            [k, v, q] if owner == super::READ_ONLY && method == "get" => {
                format!("{}::{method}::<'_, {q}>", pair(k, v))
            }
            [k, v, r] if method == "encode_bounds" => {
                format!("{owner}::{method}::<'_, {k}, {v}, {}>", range(r))
            }
            [k, v, r, t] if method == "new" => {
                format!("{}::{method}::<'_, {}, {t}>", pair(k, v), range(r))
            }
            _ => panic!("unknown redb capture root {owner}::{method} {args:?}"),
        };
        assert!(self.insert(name), "duplicate redb selection {owner}::{method}");
    }
}

pub(super) fn selected(capture: &super::Capture) -> BTreeSet<String> {
    let mut roots = BTreeSet::new();
    for key in ["u64", "&[u8]"] {
        (capture.select)(&mut roots, key);
    }
    assert_eq!(roots.len(), capture.roots);
    roots
}

// The receipt and its companion report can agree yet both lack a
// module. Use the live capture list and the extractor pins as
// independent requirements. The common controller modules are checked
// by controller_fields against the other invocation.
pub(super) fn check_generated(audit: &Value, inputs: &BTreeMap<String, Value>, ordered: bool) {
    if ordered {
        for (module, digest) in super::PROJECTIONS {
            let item =
                inputs.get(module).unwrap_or_else(|| panic!("missing generated input {module}"));
            assert_eq!(item["lean_sha256"], digest, "changed projection {module}");
        }
        for capture in super::ORDERED_CAPTURES {
            let calls: BTreeMap<_, _> =
                capture.calls.iter().map(|&(i, name)| (i.to_string(), name)).collect();
            let mut stubs: Vec<_> =
                calls.values().copied().chain(capture.types.iter().copied()).collect();
            stubs.sort_unstable();
            for (module, profile) in
                capture.modules.into_iter().zip(["experimental-tree-borrows", "v2"])
            {
                let item = inputs
                    .get(module)
                    .unwrap_or_else(|| panic!("missing generated input {module}"));
                assert_eq!(item["origin"], "redb");
                assert_eq!(item["profile"], profile, "changed profile for {module}");
                assert_eq!(item["bodies"], capture.bodies, "changed body count for {module}");
                assert_eq!(item["external_bodies"], json!(calls), "changed services for {module}");
                assert_eq!(item["stub_declarations"], json!(stubs), "changed stubs for {module}");
                for field in ["rustc", "target"] {
                    assert_eq!(
                        item[field], inputs["WordProgram"][field],
                        "changed {field} for {module}"
                    );
                }
            }
            let [tb, seq] = capture.modules;
            assert_eq!(inputs[tb]["selected"], inputs[seq]["selected"], "different roots for {tb}");
            assert_eq!(
                inputs[tb]["selected"],
                json!(selected(capture)),
                "unexpected selected roots for {tb}"
            );
        }
    }
    let sources = audit["sources"].as_array().unwrap();
    for (name, item) in inputs {
        let mut matches = sources.iter().filter(|s| s["module"] == *name);
        let entry = matches.next().unwrap_or_else(|| panic!("missing generated source {name}"));
        assert!(matches.next().is_none(), "duplicate generated input {name}");
        assert_eq!(entry["role"], "specification", "changed role for {name}");
        let digest = item["lean_sha256"].as_str().unwrap();
        assert!(digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()));
        assert_eq!(
            audit["moduleIdentities"][name]["sourceSha256"], digest,
            "changed module identity for {name}"
        );
    }
}

// Match the saved Lean module digests against the actual replay.
// Rebuild derived entries such as EntryMir rather than trusting them.
pub(super) fn retained(audit: &Value, inputs: &Value) -> BTreeMap<String, Value> {
    let mut listed = Inventory::default();
    for (module, item) in inputs.as_object().unwrap() {
        listed.sources.insert(module.clone(), item["lean_sha256"].as_str().unwrap().to_owned());
        if module != "EntryMir" && !super::PROJECTIONS.iter().any(|(name, _)| name == module) {
            listed.programs.insert(module.clone(), item.clone());
        }
    }
    // Shards are listed only in the receipt. The controller digest
    // in the summary covers each one separately.
    for source in audit["sources"].as_array().unwrap() {
        let name = source["module"].as_str().unwrap();
        if name.starts_with("WordPart") || name.starts_with("BytePart") {
            let hash = source["sourceSha256"].as_str().unwrap();
            assert!(listed.sources.insert(name.to_owned(), hash.to_owned()).is_none());
        }
    }
    listed.bind(audit)
}

#[test]
fn relocation_extractor_reads_allocator_implementations_independently() {
    let sources = ["RelocInput", "MoveMir", "MoveSeq"].map(
        |module| json!({"module": module, "role": "specification", "sourceSha256": "0".repeat(64)}),
    );
    let audit = json!({"sources": sources});
    let native = json!({"external_bodies": {
        "12": super::GET_PAGE, "13": super::GET_MUT, "19": super::FREE_IF_UNCOMMITTED,
    }});
    let inputs =
        BTreeMap::from([("MoveMir".to_owned(), native.clone()), ("MoveSeq".to_owned(), native)]);
    let inventory = |programs| Inventory {
        programs,
        sources: ["RelocInput", "MoveMir", "MoveSeq"]
            .map(|m| (m.to_owned(), "0".repeat(64)))
            .into(),
    };
    let report = inventory(inputs.clone()).bind(&audit);
    let extracted = &report["RelocInput"];
    assert!(extracted.get("projection_of").is_none());
    assert_eq!(extracted["redb_revision"], super::REVISION);
    assert_eq!(extracted["external_implementations"].as_object().unwrap().len(), 3);
    for module in inputs.keys() {
        for index in ["12", "13", "19"] {
            let mut changed = inputs.clone();
            changed.get_mut(module).unwrap()["external_bodies"][index] = json!("substituted");
            assert!(std::panic::catch_unwind(|| inventory(changed).bind(&audit)).is_err());
        }
    }
}

#[test]
fn replay_checks_each_generated_program_and_its_parts() {
    let check = |names: &[&str], changed: Option<&str>| {
        let mut inputs = Inventory::default();
        inputs.programs.insert("WordProgram".to_owned(), json!({}));
        for name in ["WordProgram", "WordPart000", "WordPart001"] {
            inputs.source(name, name);
        }
        let sources: Vec<_> = names
            .iter()
            .map(|&module| {
                let text = if Some(module) == changed { "replacement" } else { module };
                json!({
                    "module": module, "role": "specification",
                    "sourceSha256": format!("{:x}", Sha256::digest(text.as_bytes())),
                })
            })
            .collect();
        inputs.bind(&json!({"sources": sources}))
    };
    let names = ["WordPart001", "WordProgram", "WordPart000"];
    assert_eq!(check(&names, None).len(), 1);
    for name in names {
        assert!(std::panic::catch_unwind(|| check(&names, Some(name))).is_err());
    }
    assert!(std::panic::catch_unwind(|| check(&names[..2], None)).is_err());
}

/// Pin the association, including generic arguments, independently of
/// compiler numbering. Swapping two definition IDs must be detectable
/// even for two methods that have no type parameters.
pub(super) fn definition_digest(instances: &BTreeMap<&str, BTreeMap<&str, usize>>) -> String {
    let resolved: BTreeMap<_, Vec<_>> =
        instances.iter().map(|(name, paths)| (name, paths.keys().collect())).collect();
    let digest = Sha256::digest(serde_json::to_vec(&resolved).unwrap());
    format!("{digest:x}")
}

/// The scanner attributes even a failure to represent a page handle
/// to the selected function using that type. Account for every site
/// in the scan without service contracts, including repeated sites.
/// Ignore presentation order and unstable compiler IDs in the prose.
/// The complete reasons remain in the report.
pub(super) fn refusal_sites(
    instances: &BTreeMap<&str, BTreeMap<&str, usize>>,
    report: &Value,
) -> Value {
    let mut owner = BTreeMap::new();
    for (&definition, paths) in instances {
        for &path in paths.keys() {
            assert!(owner.insert(path, definition).is_none());
        }
    }
    let items = report["report"]["by_item"].as_object().unwrap();
    let mut definitions = BTreeSet::new();
    let mut sites = Vec::new();
    for (path, diagnostics) in items {
        let definition = owner
            .get(path.as_str())
            .unwrap_or_else(|| panic!("refusal outside the selected instances: {path}"));
        definitions.insert(definition);
        for diagnostic in diagnostics.as_array().unwrap() {
            let location = diagnostic["location"].as_str().unwrap();
            let site = diagnostic["site"].as_str().unwrap();
            sites.push((definition, path, location, site));
        }
    }
    sites.sort_unstable();
    let digest = Sha256::digest(serde_json::to_vec(&sites).unwrap());
    json!({
        "definitions": definitions.len(),
        "instances": items.len(),
        "sites": sites.len(),
        "sites_sha256": format!("{digest:x}"),
    })
}

#[test]
fn refusal_sites_distinguish_keys_locations_and_multiplicity() {
    let paths = BTreeMap::from([("get<u64>", 0), ("get<bytes>", 1)]);
    let instances = BTreeMap::from([("get<K>", paths)]);
    let site = json!({"location": "src/get.rs:1:2", "site": "local _1"});
    let next = json!({"location": "src/get.rs:1:3", "site": "local _1"});
    let digest = |key: &str, sites: Value| {
        let report = json!({"report": {"by_item": {key: sites}}});
        refusal_sites(&instances, &report)
    };
    let expected = digest("get<u64>", json!([site, next]));
    assert_eq!(digest("get<u64>", json!([next, site])), expected);
    assert_ne!(digest("get<bytes>", json!([site, next])), expected);
    assert_ne!(digest("get<u64>", json!([site, site])), expected);
    assert_ne!(digest("get<u64>", json!([site, next, next])), expected);
}

#[test]
#[should_panic(expected = "refusal outside the selected instances")]
fn refusal_in_an_unselected_function_fails() {
    let report = json!({"report": {"by_item": {"other": []}}});
    refusal_sites(&BTreeMap::new(), &report);
}

#[test]
fn swapping_definition_ids_changes_the_digest() {
    let mut manifest = json!({
        "census": [
            {"def_id": 7, "path": "len", "has_body": true},
            {"def_id": 8, "path": "new", "has_body": true}
        ],
        "selected": [
            {"def_id": 7, "body_index": 0, "path": "len"},
            {"def_id": 8, "body_index": 1, "path": "new"}
        ],
        "program": {"bodies": [
            {"identity": "rust-path-v1::len"},
            {"identity": "rust-path-v1::new"}
        ]},
    });
    let expected = definition_digest(&instances(&manifest));
    manifest["selected"].as_array_mut().unwrap().reverse();
    assert_eq!(definition_digest(&instances(&manifest)), expected);
    manifest["selected"][0]["def_id"] = json!(7);
    manifest["selected"][1]["def_id"] = json!(8);
    assert_ne!(definition_digest(&instances(&manifest)), expected);
}

/// Connect each selected specialization to one concrete body and its
/// original definition. Keep the method names visible even for a mixed
/// selection in which two instances share the same definition ID.
pub(super) fn instances(manifest: &Value) -> BTreeMap<&str, BTreeMap<&str, usize>> {
    let census = manifest["census"].as_array().unwrap();
    let mut indices = BTreeSet::new();
    let mut by_name = BTreeMap::new();
    for item in manifest["selected"].as_array().unwrap() {
        let path = item["path"].as_str().unwrap();
        let id = item["def_id"].as_u64().unwrap();
        let index = usize::try_from(item["body_index"].as_u64().unwrap()).unwrap();
        assert!(indices.insert(index));
        let body = &manifest["program"]["bodies"][index];
        assert_eq!(body["identity"], format!("rust-path-v1::{path}"));
        assert_ne!(body["is_external"], true);
        let mut matches = census.iter().filter(|row| row["def_id"] == id);
        let row = matches.next().unwrap();
        assert!(matches.next().is_none());
        assert_eq!(row["has_body"], true);
        let name = row["path"].as_str().unwrap();
        let group = by_name.entry(name).or_insert_with(BTreeMap::new);
        assert!(group.insert(path, index).is_none());
    }
    for (name, group) in &by_name {
        let wrappers = matches!(
            *name,
            "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::new"
                | "tree_store::btree_iters::encode_bounds"
        );
        if !wrappers && group.len() == 1 {
            continue;
        }
        assert_eq!(group.len(), if wrappers { 4 } else { 2 }, "{name}");
        let paired: BTreeSet<_> = group
            .keys()
            .filter(|p| p.contains("&[u8]"))
            .map(|p| p.replace("&[u8]", "u64"))
            .collect();
        assert_eq!(paired.len() * 2, group.len(), "{name}");
        for key in paired {
            assert!(group.contains_key(key.as_str()), "missing {key} for {name}");
        }
    }
    by_name
}

#[test]
#[should_panic(expected = "missing")]
fn mismatched_root_body_fails() {
    instances(&json!({
        "census": [{"def_id": 7, "path": "seek", "has_body": true}],
        "selected": [{"def_id": 7, "body_index": 0, "path": "seek::<u64>"}],
        "program":{"bodies":[{"identity":"rust-path-v1::missing"}]},
    }));
}

/// Cross-check the external identities declared in the harness against
/// the actual set of service bodies in the complete native programs.
/// The packing adapters use a distinct interface in routes.rs.
pub(super) fn check_services(programs: &BTreeMap<String, Value>, services: &BTreeSet<&str>) {
    let mut reached = BTreeSet::new();
    for (module, program) in programs {
        if program["origin"] == "redb" {
            for name in program["external_bodies"].as_object().unwrap().values() {
                let name = name.as_str().unwrap();
                assert!(services.contains(name), "unlisted service {module}::{name}");
                reached.insert(name);
            }
        }
    }
    assert_eq!(&reached, services);
}

#[test]
#[should_panic(expected = "unlisted capture FlowMir")]
fn omitted_controller_adapter_fails() {
    Inventory::default().bind(&json!({
        "sources": [{"module":"FlowMir", "role":"specification"}],
    }));
}

#[test]
#[should_panic(expected = "unlisted service GetMir::read")]
fn omitted_service_fails() {
    let program = json!({"origin": "redb", "external_bodies": {"7": "read"}});
    check_services(&BTreeMap::from([("GetMir".to_owned(), program)]), &BTreeSet::new());
}
