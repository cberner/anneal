// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations that handle a value part by part.

use super::{targets::on_each_target, *};

#[test]
fn clone_copies_plain_data() {
    let mem = [alloc(1, SHARED, &[7, 8])];
    let ty = array(U8, 2);
    let args = [(reference(SHARED, ty.clone()), ptr(1, 0))];
    let op = json!({ "kind": "structural", "op": { "kind": "clone", "ty": ty, "copies": true } });
    on_each_target(|on| {
        assert_eq!(call_for(on.name, &mem, &op, &args, &ty).0, Returned(u8s(&[7, 8])));
    });
}
