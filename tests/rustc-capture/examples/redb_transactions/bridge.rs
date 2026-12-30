// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generate one correspondence obligation per controller, including both
//! promotions. Only the typed inputs come from capture. The projections
//! and all proof terms are untrusted and checked separately in Lean.

use std::{fmt::Write, fs, path::Path};

use anneal_rustc_capture::observations::{self, Item};
use rustc_middle::ty::TyCtxt;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{CONTROLLERS, Methods, Result};

pub fn items(names: Methods) -> Vec<Item> {
    let mut items = Vec::new();
    for &(label, path) in names {
        // Bind each specialization to a direct call. In
        // particular createFlush takes the allocator repair closure as
        // its third argument. Checking only the generic body would leave
        // the callback type unconstrained.
        let caller = match label {
            "btree" => Some("tree_store::table_tree::TableTree::new"),
            "createFlush" => Some("transactions::WriteTransaction::durable_commit"),
            "adopt" => Some("transactions::WriteTransaction::commit_inner_helper"),
            "invalidate" if path.ends_with("::invalidate_savepoints") => {
                Some("transactions::SavepointTransactionState::apply_on_commit")
            }
            "invalidated" => Some("transactions::WriteTransaction::restore_savepoint_inner"),
            "openFlush" => Some("transactions::WriteTransaction::store_system_freed_pages"),
            "insertReserve" => {
                Some("transactions::WriteTransaction::store_system_freed_pages::{closure#0}")
            }
            "track" if path.ends_with("::record_allocations") => {
                Some("transactions::WriteTransaction::non_durable_commit")
            }
            "trackPages" => Some("transactions::WriteTransaction::non_durable_commit"),
            "process" | "keep" => {
                Some("transactions::WriteTransaction::process_freed_pages_nondurable")
            }
            "post" | "markWork" | "extract" => {
                Some("transactions::WriteTransaction::process_data_freed_pages_after_commit")
            }
            _ => None,
        }
        .map(str::to_owned);
        let item = Item {
            path: path.to_owned(),
            label: label.to_owned(),
            caller,
            via: path.ends_with("::record_allocations").then(|| {
                "tree_store::page_store::page_manager::TransactionalMemory::record_unpersisted_allocations".to_owned()
            }),
            call_block: None,
            promoted: None,
        };
        items.push(item.clone());
        // The two durable tables use the same instance at blocks 7 and
        // 14. Select one and check both calls in AllocatorCalls. The
        // deferred loop marks one id at a time with an array, whereas
        // the other two callers pass a vector.
        if label == "extract" {
            items.push(Item {
                label: "extractBoth".to_owned(),
                caller: Some("transactions::WriteTransaction::process_freed_pages".to_owned()),
                call_block: Some(7),
                ..item.clone()
            });
        } else if label == "markWork" {
            items.push(Item {
                label: "markEach".to_owned(),
                caller: Some(
                    "transactions::WriteTransaction::process_freed_pages_nondurable".to_owned(),
                ),
                ..item.clone()
            });
        }
        if matches!(label, "helper" | "durableCommit") {
            items.push(Item { label: format!("{label}Mode"), promoted: Some(0), ..item });
        }
    }
    items
}

#[derive(Default)]
pub struct Inputs {
    pub sources: String,
    pub checks: Vec<Value>,
    pub modules: Vec<(String, String)>,
}

impl Inputs {
    pub fn inventory(unit: &Path, files: &[String]) -> Result<String> {
        let mut entries = Vec::new();
        for file in files {
            let hash = format!("{:x}", Sha256::digest(fs::read(unit.join(file))?));
            entries.push((file.as_str(), hash));
        }
        entries.sort_unstable();
        let mut h = Sha256::new();
        for (path, digest) in entries {
            h.update(path.as_bytes());
            h.update([0]);
            h.update(digest.as_bytes());
        }
        Ok(format!("{:x}", h.finalize()))
    }

    pub fn capture(&mut self, tcx: TyCtxt<'_>) -> Result<(String, String)> {
        let mut spec = String::from("prelude\nimport NativeRun\n");
        for &(controller, _) in CONTROLLERS {
            writeln!(spec, "import {controller}\nimport MirEvidence{controller}")?;
        }
        spec.push_str("\nnamespace Links\n\n");
        let mut proof =
            String::from("prelude\nimport NativeLinks\nimport NativeProof\n\nnamespace Links\n\n");
        let pin = match self.sources.as_str() {
            "2e51f0d023b1299b5c7c2729c61218878f10606087a6f28594d6f75583ab6abd" => "MirView.sources",
            "68abd670f45909e280a5183fc39e93c0d447c02508a805d610735511b8639a84" => {
                "MirView.orderedSources"
            }
            _ => return Err("unrecognized controller source inventory".into()),
        };
        writeln!(spec, "def revision := {pin}\n")?;
        let mut law = String::from("structure Law : Prop where\n");
        let mut joined = Vec::new();
        let catalog = observations::Catalog::new(tcx)?;
        for &(controller, names) in CONTROLLERS {
            let module = format!("MirEvidence{controller}");
            let items = items(names);
            let text = catalog.render(&self.sources, &module, &items)?;
            let sha256 = format!("{:x}", Sha256::digest(text.as_bytes()));
            self.checks.push(json!({"module": module, "items": items, "sources": self.sources, "sha256": sha256}));
            self.modules.push((module.clone(), text));

            writeln!(spec, "structure {controller}Bound : Prop where")?;
            writeln!(spec, "  pin : {module}.sources = revision")?;
            let mut witnesses = vec!["rfl".to_owned()];
            for item in items {
                let label = &item.label;
                let path = match item.promoted {
                    None => item.path,
                    Some(i) => format!("{}::promoted[{i}]", item.path),
                };
                let body = match label.as_str() {
                    "extractBoth" => "extract",
                    "markEach" => "markWork",
                    _ => label,
                };
                let relation =
                    format!("MirView.Matches {module}.body_{label} {path:?} {controller}.{body}");
                writeln!(spec, "  link_{label} : {relation}")?;
                let name = format!("check_{controller}_{label}");
                writeln!(proof, "theorem {name} : {relation} :=\n  MirView.matchBody rfl rfl\n")?;
                witnesses.push(name);
            }
            writeln!(spec)?;
            writeln!(law, "  all{controller} : {controller}Bound")?;
            writeln!(
                proof,
                "theorem bind{controller} : {controller}Bound :=\n  ⟨{}⟩\n",
                witnesses.join(",\n   ")
            )?;
            joined.push(format!("bind{controller}"));
        }
        writeln!(spec, "{law}\nend Links")?;
        writeln!(proof, "theorem law : Law :=\n  ⟨{}⟩\n\nend Links", joined.join(",\n   "))?;
        Ok((spec, proof))
    }
}

// Keep the native side fixed. Each variant of the projected module
// must elaborate before the *same* witness fails on its body equation.
#[cfg(test)]
mod tests {
    use std::process::Command;

    use super::*;

    #[test]
    fn binds_deferred_reclamation_to_the_callers_callback() {
        let input = items(crate::methods::UNPERSISTED_PATHS);
        let find = |label: &str| input.iter().find(|item| item.label == label).unwrap();
        let helper = find("process");
        let predicate = find("keep");
        let caller = "transactions::WriteTransaction::process_freed_pages_nondurable";
        assert_eq!(helper.caller.as_deref(), Some(caller));
        assert_eq!(predicate.caller, helper.caller);
        assert_eq!(predicate.path, format!("{}::{{closure#0}}", helper.path));
        assert_eq!(find("track").via.as_ref(), Some(&find("trackPages").path));
    }

    #[test]
    #[ignore = "requires ANNEAL_TEST_REDB at the transaction pin and pinned Lean and rustc"]
    fn rejects_stale_projection_and_changed_control_flow() -> Result<()> {
        let redb = std::env::var_os("ANNEAL_TEST_REDB").ok_or("set ANNEAL_TEST_REDB")?;
        let sysroot = anneal_testkit::default_rust_sysroot().unwrap();
        let lean = anneal_testkit::default_lean_path().unwrap();
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("unit");
        let files = crate::sources(Path::new(&redb), &dir)?;
        let capture = crate::generate(&dir, &sysroot, &files)?;
        let compile = |name: &str, source: &str, expect_error: bool| -> Result<()> {
            let file = format!("{name}.lean");
            fs::write(dir.join(&file), source)?;
            let output = Command::new(&lean)
                .current_dir(&dir)
                .env("LEAN_PATH", &dir)
                .args(["-DElab.async=false", "-o", &format!("{name}.olean"), &file])
                .output()?;
            let diagnostic = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            if expect_error {
                assert_eq!(output.status.code(), Some(1), "{name}: {diagnostic}");
                assert!(
                    diagnostic.contains("rfl") && diagnostic.contains("type mismatch"),
                    "{name}: {diagnostic}"
                );
            } else {
                assert!(output.status.success(), "{name}: {diagnostic}");
            }
            Ok(())
        };
        for module in ["Controller", "MirView", "NativeRun", "NativeClient", "NativeProof"] {
            let path = Path::new(crate::LEAN).join(format!("{module}.lean"));
            compile(module, &fs::read_to_string(path)?, false)?;
        }
        let (module, text) =
            capture.bridge.modules.iter().find(|(name, _)| name == "MirEvidenceTxReadMir").unwrap();
        compile(module, text, false)?;
        let original = &capture.modules["TxReadMir"];
        let witness = capture.modules["NativeWitness"]
            .split("\n\n")
            .find(|part| part.starts_with("theorem check_TxReadMir_registerRead "))
            .unwrap();
        let goal = format!(
            "prelude\nimport NativeProof\nimport TxReadMir\nimport {module}\n\n{witness}\n"
        );
        compile("TxReadMir", original, false)?;
        compile("Check", &goal, false)?;
        let start = original.find("def registerRead : Body").unwrap();
        let (before, after) = original.split_at(start);
        for (was, now) in [
            ("::register_read_transaction\"", "::old_register_read_transaction\""),
            ("[(0, 4), (1, 5)]", "[(0, 5), (1, 4)]"),
            (".read ⟨42, []⟩, .read ⟨43, []⟩", ".read ⟨43, []⟩, .read ⟨42, []⟩"),
            (".drop ⟨12, []⟩ 24", ".drop ⟨3, []⟩ 24"),
        ] {
            let mutant = format!("{before}{}", after.replacen(was, now, 1));
            assert_ne!(original, &mutant, "mutation missed {was}");
            compile("TxReadMir", &mutant, false)?;
            compile("Check", &goal, true)?;
        }
        Ok(())
    }
}
