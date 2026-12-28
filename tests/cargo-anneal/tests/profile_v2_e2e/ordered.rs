// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ordered-map receipts on the pinned library. Capture each call graph
//! in full before adding it to a specification. Check every external
//! body by identity and index, including drops and snapshot operations.

use std::{collections::BTreeSet, process::Command};

use serde_json::json;

use super::{
    byte_separator_mir, check_capture_with_services, page_capture, stage_redb, supplemental_mir,
    verify_layout,
};

const TREE: &str = "tree_store::btree::Btree::<K, V>";
const GUARD: &str = "tree_store::btree_base::AccessGuard::<'a, V>";

const CLONE_PAGE: &str = "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone";
const READ_PAGE: &str =
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory";
const READ_MUT: &str =
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory";
const DROP_PAGE: &str = "drop-glue::<tree_store::page_store::base::PageImpl>";
const DROP_RESOLVER: &str = "drop-glue::<tree_store::page_store::page_manager::PageResolver>";
const DROP_TX: &str = "shared::<db::TransactionGuard>::drop";
const READ_SNAPSHOT: &str = "snapshot::<alloc::sync::Arc<[u8]>>::bytes";
const TO_ARC: &str = "tree_store::page_store::base::PageImpl::to_arc";
const WRITE_MUT: &str = "tree_store::page_store::base::PageMut::<'_>::memory_mut";
const RESOLVE: &str = "tree_store::page_store::page_manager::PageResolver::get_page";

fn select(cmd: &mut Command, owner: &str, methods: &[&str], args: &[&str]) {
    for method in methods {
        let path = format!("{owner}::{method}");
        if args.is_empty() {
            cmd.args(["--select", &path]);
        } else {
            let item = json!({ "path": path, "args": args });
            cmd.arg("--instantiate").arg(item.to_string());
        }
    }
}

struct Capture {
    roots: usize,
    bodies: usize,
    select: fn(&mut Command, &str),
    calls: &'static [(usize, &'static str)],
    // Some service types require a declaration even when unreachable
    // in the selected graph. Such methods cannot appear as bodies.
    types: &'static [&'static str],
}

impl Capture {
    fn command(&self, dir: &tempfile::TempDir, request: &serde_json::Value, tb: bool) -> Command {
        let mut cmd = page_capture(dir, request);
        // A single module keeps body numbers stable in the call traces.
        cmd.args(["--shard-min-bodies", "512"]);
        if tb {
            cmd.arg("--experimental-tree-borrows");
        }
        for name in self.calls.iter().map(|&(_, name)| name).chain(self.types.iter().copied()) {
            cmd.args(["--assume-stub", name]);
        }
        for key in ["u64", "&[u8]"] {
            (self.select)(&mut cmd, key);
        }
        cmd
    }

    fn program(&self, module: &str, tb: bool) -> String {
        let (dir, request) = stage_redb();
        let cmd = self.command(&dir, &request, tb);
        check_capture_with_services(&dir, cmd, self.roots, self.bodies, self.calls, self.types);
        supplemental_mir(&dir.path().join("capture"), module)
    }
}

// The byte snapshot must refer to the same lease as the byte reader.
// The projected guard can contain either a shared or an exclusive page.
const LOOKUP: Capture = Capture {
    roots: 10,
    bodies: 54,
    select: |cmd, key| {
        select(cmd, TREE, &["new", "get", "get_helper"], &[key, key]);
        select(cmd, GUARD, &["with_page", "value"], &[key]);
    },
    calls: &[
        (12, READ_PAGE),
        (15, RESOLVE),
        (16, DROP_PAGE),
        (18, DROP_RESOLVER),
        (22, READ_MUT),
        (26, CLONE_PAGE),
        (52, READ_SNAPSHOT),
        (53, DROP_TX),
    ],
    types: &[TO_ARC, WRITE_MUT],
};

macro_rules! modules {
    ($add:ident, $role:literal, $dir:literal, $($module:ident),+ $(,)?) => {
        $($add($role, stringify!($module),
            include_str!(concat!($dir, "/", stringify!($module), ".lean"))));+
    };
}

// Only leading comments of the selected specification enter the CLI
// receipt. Collect every component it uses and the exact service names
// checked at capture. A controller extension inherits the M2 assumptions.
pub(crate) fn disclose(root: &str, source: &str, notes: &mut BTreeSet<String>) -> String {
    let mut include = |text: &str, count: usize, capture: Option<&Capture>| {
        let (head, _) = text.split_once("\nprelude\n").unwrap();
        let lines: Vec<_> =
            head.lines().filter_map(|s| s.strip_prefix("-- anneal-assumes ")).collect();
        assert_eq!(lines.len(), count);
        for line in lines {
            assert!(notes.insert(line.to_owned()), "duplicate {line}");
        }
        if let Some(capture) = capture {
            for &(_, path) in capture.calls {
                notes.insert(format!("the page-store contract for {path}"));
            }
            for path in capture.types {
                notes.insert(format!("the type declaration for {path}"));
            }
        }
    };
    match root {
        "PointSpec" => {
            include(source, 12, Some(&LOOKUP));
        }
        _ => panic!("unexpected ordered specification {root}"),
    }
    let (head, rest) = source.split_once("\nprelude\n").unwrap();
    let (license, _) = head.split_once("-- anneal-assumes ").unwrap();
    let mut text = license.to_owned();
    for line in &*notes {
        text.push_str("-- anneal-assumes ");
        text.push_str(line);
        text.push('\n');
    }
    format!("{text}\nprelude\n{rest}")
}

fn point_inputs(add: &mut dyn FnMut(&str, &str, &str)) {
    add("specification", "GetMir", &LOOKUP.program("GetMir", true));
    add("specification", "GetSeq", &LOOKUP.program("GetSeq", false));
    for &(name, body) in crate::core_contracts::layout_modules!(
        FieldsSpec,
        DispatchDataSpec,
        DispatchBlockSpec,
        DispatchSpec
    ) {
        add("specification", name, body);
    }
    for &(name, body) in crate::core_contracts::layout_modules!(FieldBounds) {
        add("proof", name, body);
    }
    modules!(
        add,
        "specification",
        "point",
        CallSpec,
        FlowSpec,
        GuardSpec,
        LookupFieldsSpec,
        LookupSpec,
        OffsetSpec,
        PointSpec,
        ProbeSpec,
        ProfileSpec,
    );
    modules!(
        add,
        "proof",
        "point",
        CallDescent,
        CallVerify,
        FlowVerify,
        GuardRead,
        LookupCases,
        LookupClient,
        LookupEntry,
        LookupFields,
        LookupHeight,
        LookupLoop,
        LookupObserve,
        LookupVerify,
        OffsetBounds,
        OffsetBranch,
        OffsetLeaf,
        OffsetValue,
        PointExamples,
        PointLaws,
        PointVerify,
        ProbeBounds,
        ProbeBranch,
        ProbeLeaf,
        ProfileTransfer,
    );
}

pub(crate) fn point() {
    let (dir, request, bytes) = byte_separator_mir();
    verify_layout(
        &dir,
        request,
        "Point",
        ("Point.specs", "Point.verify"),
        &[
            ("GetMir", "GetMir.program"),
            ("GetSeq", "GetSeq.program"),
            ("ProbeSpec", "Point.Code"),
            ("ProbeSpec", "Point.KeyCalls"),
            ("ProbeSpec", "Point.Comparators"),
            ("GuardSpec", "Point.Backing"),
            ("LookupSpec", "Point.Lookup"),
            ("FlowSpec", "Point.Flow"),
            ("FlowSpec", "Point.Turn"),
            ("FlowSpec", "Point.Full"),
            ("CallSpec", "Point.primitive"),
            ("CallSpec", "Point.Execution"),
            ("LookupSpec", "Point.UniqueReply"),
            ("LookupSpec", "Point.inspect"),
            ("PointSpec", "Point.Production"),
            ("PointSpec", "Point.SharedBodies"),
            ("OffsetSpec", "Point.Offsets"),
            ("LookupFieldsSpec", "Point.ChildDecoder"),
            ("GuardSpec", "Point.PinStep"),
            ("LookupSpec", "Point.PinHistory"),
            ("LookupSpec", "Point.Survives"),
            ("LookupSpec", "Point.Outcome"),
            ("OffsetSpec", "Point.LeafOffsets"),
            ("OffsetSpec", "Point.BranchOffsets"),
            ("ByteMir", "ByteMir.program"),
            ("ByteMir", "ByteMir.tbProgramMeta"),
        ],
        |add| {
            super::add_separator(&bytes, add);
            point_inputs(add);
        },
    );
}
