// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The ranges of struct ids (`super::struct_ids`), which the model makes up, so
//! there is no source to quote.

use super::*;
use crate::ir::struct_ids::StructIdRange;

/// The id of a type is its number, counted from the first id of its owner.
/// `ci/test_struct_id_ranges.py` checks the table of these first ids.
#[test]
fn an_id_counts_from_the_first_one_of_its_owner() {
    for (range, first) in [(StructIdRange::Plain, 0), (StructIdRange::Enumerate, 21474836480)] {
        assert_eq!(range.id(0), first);
        assert_eq!(range.id(u32::MAX), first + 4294967295);
    }
}

/// Capture tells the owner of a type by the key that it was made with.
#[test]
fn a_struct_has_an_id_of_its_owner() {
    let enumerate = format!("{}test", Ty::ENUMERATE_KEY);
    for (key, id) in [
        (None, StructIdRange::Plain.id(7)),
        (Some("anneal:adt:v1:test"), StructIdRange::Plain.id(7)),
        (Some("anneal:field-view:v1:bounds:test"), StructIdRange::Plain.id(7)),
        (Some("anneal:iterator:test"), StructIdRange::IteratorState.id(7)),
        (Some(Ty::STRING_KEY), StructIdRange::OwnedBytes.id(0)),
        (Some(Ty::BYTE_ARC_KEY), StructIdRange::OwnedBytes.id(1)),
        (Some("anneal:unread:v1:test"), StructIdRange::UnreadStorage.id(7)),
        (Some("anneal:field-view:v1:vector:test"), StructIdRange::VectorView.id(7)),
        (Some(&enumerate), StructIdRange::Enumerate.id(7)),
    ] {
        let Ty::Struct(sty) = raw_struct(7, 0, vec![], vec![]) else { unreachable!() };
        let sty = StructTy { synthetic: key.map(Into::into), ..sty };
        assert_eq!(sty.lean_data_id(), id, "{key:?}");
    }
}
