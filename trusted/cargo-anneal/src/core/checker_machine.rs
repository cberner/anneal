// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The machine that the automatic checkers of the bundled library support.
//!
//! Their theorems are about the default byte order and data layout of
//! `Trusted.MirSemantics.Boundary`. Lean cannot apply them to a program for
//! another machine, but it says so only with a type mismatch, after it has run
//! the checker. This module finds such a proof before Lean starts.

use std::collections::BTreeSet;

use super::identifiers::ImportEdge;

/// The root modules of the automatic checkers.
const CHECKERS: &[&str] = &["Anneal.AutoV2", "Anneal.EquivV2"];

/// How a captured module declares a part of the machine that is not the
/// default one.
const INSTANCE: &str = "attribute [instance] ";

/// The byte order and the data layout that captured modules declare, which are
/// none for the default machine.
pub fn declared_machine<'a>(captured: impl IntoIterator<Item = &'a str>) -> BTreeSet<String> {
    let lines = captured.into_iter().flat_map(str::lines);
    lines.filter_map(|line| line.strip_prefix(INSTANCE)).map(str::to_owned).collect()
}

/// Reject `imports` of an authored `module` that contain an automatic checker,
/// where `machine` is what [`declared_machine`] found.
pub fn check_checker_machine(
    module: &str,
    imports: &[ImportEdge],
    machine: &BTreeSet<String>,
) -> Result<(), String> {
    let checker = imports.iter().map(|edge| edge.module.as_str()).find(|import| {
        CHECKERS.iter().any(|root| {
            import.strip_prefix(root).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        })
    });
    match checker {
        Some(import) if !machine.is_empty() => Err(format!(
            "{module} imports {import}, which supports only little-endian targets with the data \
             layout of x86_64. The captured program is for another machine ({}). Remove the \
             import and prove each body by hand",
            Vec::from_iter(machine.iter().map(String::as_str)).join(", ")
        )),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ARMV7: &str = "import Trusted.MirSemantics\n\nattribute [instance] \
                         Trusted.MirAst.arm32Layout\nnamespace Captured\n";

    fn imports(modules: &[&str]) -> Vec<ImportEdge> {
        let edge = |module: &&str| ImportEdge {
            module: (*module).to_owned(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        };
        modules.iter().map(edge).collect()
    }

    #[test]
    fn rejects_a_checker_for_another_machine() {
        let machine = declared_machine([ARMV7, ARMV7]);
        assert_eq!(Vec::from_iter(&machine), ["Trusted.MirAst.arm32Layout"]);
        for import in ["Anneal.AutoV2", "Anneal.AutoV2.Program", "Anneal.EquivV2"] {
            let imports = imports(&["Expected", import]);
            let error = check_checker_machine("Proof", &imports, &machine).unwrap_err();
            for part in [&format!("Proof imports {import},"), "(Trusted.MirAst.arm32Layout)"] {
                assert!(error.contains(part), "{part}: {error}");
            }
            assert_eq!(check_checker_machine("Proof", &imports, &BTreeSet::new()), Ok(()));
        }
        let others = imports(&["Expected", "Anneal.MirWp", "Anneal.AutoV2x"]);
        assert_eq!(check_checker_machine("Proof", &others, &machine), Ok(()));
    }

    #[test]
    fn the_default_machine_declares_nothing() {
        assert!(declared_machine(["namespace Captured\ndef program := 0\n"]).is_empty());
    }
}
