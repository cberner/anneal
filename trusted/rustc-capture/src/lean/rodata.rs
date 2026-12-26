// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Named definitions for the large constant tables of a rendered module.

use std::{cell::RefCell, fmt::Write as _};

use super::{join_balanced_slice, list_chunk_lines};
use crate::ir::RodataByte;

/// A constant of at least this many bytes is named. Shorter ones, such as most
/// string literals, stay in the statement that uses them. So does the 192-byte
/// secret of xxh3, which the recorded captures of
/// `tests/itree_diff/examples/xxh3.rs` have there.
const MIN_NAMED_LEN: usize = 256;

/// The most bytes in one definition.
const MAX_PART_LEN: usize = 1024;

/// The large byte tables of one rendered module, each emitted once as a
/// `def rodata_<k> : _root_.List Trusted.MirAst.RodataByte` that the module's
/// constants name.
///
/// A proof can state a fact about a table once, such as that no entry of a
/// logarithm table exceeds 254, and apply it wherever the program reads the
/// table, because every use names the same definition. While the bytes were
/// part of each constant, every such step repeated the whole table.
///
/// A longer table is the balanced `_root_.List.append` tree of its parts
/// `rodata_<k>_p<j>`, of at most [`MAX_PART_LEN`] bytes each. Lean 4.35.0
/// refuses a definition that holds a 65,536-byte table: "maximum recursion
/// depth reached in the code generator".
///
/// Unfolding these definitions recovers the inline list exactly.
#[derive(Default)]
pub(super) struct RodataDefs {
    /// The bytes of each named table, in definition order.
    tables: RefCell<Vec<Vec<RodataByte>>>,
}

impl RodataDefs {
    /// The term for the constant data `bytes`: the name of its definition,
    /// which is added if there is none yet, or a list literal if it is short.
    pub(super) fn bytes_at(&self, bytes: &[RodataByte], indent: usize) -> String {
        if bytes.len() < MIN_NAMED_LEN {
            return literal(bytes, indent);
        }
        let mut tables = self.tables.borrow_mut();
        let index = tables.iter().position(|table| table == bytes).unwrap_or_else(|| {
            tables.push(bytes.to_vec());
            tables.len() - 1
        });
        format!("rodata_{index}")
    }

    pub(super) fn render_defs(&self) -> String {
        let mut out = String::new();
        for (index, table) in self.tables.borrow().iter().enumerate() {
            let mut def = |name: &str, value: &str| {
                let _ = writeln!(
                    out,
                    "def {name} : _root_.List Trusted.MirAst.RodataByte :=\n  {value}\n"
                );
            };
            let name = format!("rodata_{index}");
            let parts: Vec<&[RodataByte]> = table.chunks(MAX_PART_LEN).collect();
            if let [table] = parts[..] {
                def(&name, &literal(table, 2));
                continue;
            }
            let names: Vec<String> = (0..parts.len()).map(|j| format!("{name}_p{j}")).collect();
            for (part_name, part) in names.iter().zip(&parts) {
                def(part_name, &literal(part, 2));
            }
            def(&name, &join_balanced_slice(&names, Some(2), &|part, _| part.clone()));
        }
        out
    }
}

fn literal(bytes: &[RodataByte], indent: usize) -> String {
    list_chunk_lines(bytes, indent, |b| match b {
        RodataByte::Uninit => "Trusted.MirAst.RodataByte.uninit".into(),
        RodataByte::Init { byte } => format!("(Trusted.MirAst.RodataByte.init {byte})"),
    })
}

#[cfg(test)]
mod tests {
    use super::{MAX_PART_LEN, MIN_NAMED_LEN, RodataDefs, literal};
    use crate::ir::RodataByte;

    fn table(len: usize, first: u8) -> Vec<RodataByte> {
        (0..len).map(|i| RodataByte::Init { byte: first.wrapping_add(i as u8) }).collect()
    }

    /// The bytes that `text` lists, in order.
    fn listed(text: &str) -> Vec<RodataByte> {
        text.split("RodataByte.init ")
            .skip(1)
            .map(|rest| RodataByte::Init { byte: rest[..rest.find(')').unwrap()].parse().unwrap() })
            .collect()
    }

    /// Each table is defined once, however many constants use it, and a short
    /// constant stays in place.
    #[test]
    fn equal_large_tables_share_one_definition() {
        let defs = RodataDefs::default();
        let (a, b) = (table(MIN_NAMED_LEN, 0), table(MIN_NAMED_LEN, 1));
        let short = table(MIN_NAMED_LEN - 1, 0);
        assert_eq!(defs.bytes_at(&a, 4), "rodata_0");
        assert_eq!(defs.bytes_at(&b, 4), "rodata_1");
        assert_eq!(defs.bytes_at(&a, 8), "rodata_0");
        assert_eq!(defs.bytes_at(&short, 4), literal(&short, 4));
        let text = defs.render_defs();
        assert_eq!(text.matches("def ").count(), 2, "{text}");
        let (first, second) = text.split_at(text.find("def rodata_1 ").unwrap());
        assert_eq!(listed(first), a);
        assert_eq!(listed(second), b);
    }

    /// A table that is too long for one definition is the concatenation of its
    /// parts, which come before it.
    #[test]
    fn a_long_table_is_split_into_parts_in_order() {
        let defs = RodataDefs::default();
        let bytes = table(2 * MAX_PART_LEN + 1, 0);
        assert_eq!(defs.bytes_at(&bytes, 4), "rodata_0");
        let text = defs.render_defs();
        assert_eq!(listed(&text), bytes);
        let at = |needle: &str| text.find(needle).unwrap_or_else(|| panic!("{needle}\n{text}"));
        let whole = &text[at("def rodata_0 ")..];
        assert_eq!(text.matches("def ").count(), 4);
        assert!(at("def rodata_0_p0 ") < at("def rodata_0_p1 "));
        assert!(at("def rodata_0_p2 ") < at("def rodata_0 "));
        let parts: Vec<&str> = whole
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .filter(|w| w.contains("_p"))
            .collect();
        assert_eq!(parts, ["rodata_0_p0", "rodata_0_p1", "rodata_0_p2"]);
    }
}
