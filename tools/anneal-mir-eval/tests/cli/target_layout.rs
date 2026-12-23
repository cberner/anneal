// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The command line reads arguments and prints values with the pointer width of
//! the target that the capture names.

use serde_json::{Value, json};

use super::*;

/// One target for each pointer width, with the width in bits.
const TARGETS: &[(&str, u32)] = &[
    ("x86_64-unknown-linux-gnu", 64),
    ("armv7-unknown-linux-gnueabihf", 32),
    ("msp430-none-elf", 16),
];

fn body(name: &str, local_tys: Value, blocks: Value) -> Value {
    json!({
        "arg_count": 1,
        "is_unsafe": false,
        "identity": format!("rust-path-v1::demo::{name}"),
        "local_tys": local_tys,
        "blocks": blocks,
    })
}

fn assign(local: u32, value: Value) -> Value {
    json!({ "kind": "assign", "local": local, "projection": [], "value": value })
}

/// A function that returns the part of its argument that `projection` names.
fn read(name: &str, arg: &Value, ret: &Value, projection: Value) -> Value {
    let part = json!({ "kind": "copy", "local": 1, "projection": projection });
    let value = json!({ "kind": "use", "operand": part });
    let blocks = json!([{ "statements": [assign(0, value)], "terminator": { "kind": "ret" } }]);
    body(name, json!([ret, arg]), blocks)
}

/// `-x` for an `isize`, with the overflow check of the compiler.
fn negate(isize_ty: &Value, bits: u32) -> Value {
    let x = json!({ "kind": "copy", "local": 1, "projection": [] });
    let lit = json!({ "kind": "scalar", "bits": (1u128 << (bits - 1)).to_string() });
    let min = json!({ "kind": "constant", "ty": isize_ty, "lit": lit });
    let is_min = json!({ "kind": "binary", "op": "eq", "left": x, "right": min });
    let check = json!({
        "kind": "assert",
        "cond": { "kind": "copy", "local": 2, "projection": [] },
        "expected": false,
        "msg": { "kind": "overflow_neg" },
        "target": 1,
        "unwind": "continue",
    });
    let neg = json!({ "kind": "unary", "op": "neg", "operand": x });
    let blocks = json!([
        { "statements": [assign(2, is_min)], "terminator": check },
        { "statements": [assign(0, neg)], "terminator": { "kind": "ret" } },
    ]);
    body("negate", json!([isize_ty, isize_ty, { "kind": "bool" }]), blocks)
}

struct CaptureFile(std::path::PathBuf);

impl CaptureFile {
    /// Functions of pointer-sized integers, as captured for `target`.
    fn new(test: &str, target: &str, bits: u32) -> Self {
        let int = |signed: bool| json!({ "kind": "int", "width": "isize", "signed": signed });
        let (usize_ty, isize_ty) = (int(false), int(true));
        let shared =
            |pointee: Value| json!({ "kind": "ref", "mutability": "shared", "pointee": pointee });
        let slice = shared(json!({ "kind": "slice", "elem": usize_ty }));
        let array = shared(json!({ "kind": "array", "elem": isize_ty, "len": 2 }));
        let second = json!([
            { "kind": "deref" },
            { "kind": "constant_index", "offset": 1, "min_length": 2, "from_end": false },
        ]);
        let same = |name: &str, ty: &Value| read(name, ty, ty, json!([]));
        let range = |kind: &str| same(kind, &json!({ "kind": kind, "elem": usize_ty }));
        // `#[repr(isize)] enum { MinusOne = -1, Zero = 0 }`
        let enum_ty = json!({
            "kind": "enum",
            "id": 0,
            "discr_width": "isize",
            "discr_signed": true,
            "tag_repr": { "kind": "scalar", "width": "isize", "signed": true },
            "discriminants": [(u128::MAX >> (128 - bits)).to_string(), "0"],
        });
        let program = json!({
            "scope": { "kind": "crate" },
            "target": target,
            "pointer_width_bits": bits,
            "mir_profile_version": 2,
            "overflow_checks": true,
            "has_local_panic_handler": false,
            "bodies": [
                same("usize", &usize_ty),
                same("isize", &isize_ty),
                read("second_of_slice", &slice, &usize_ty, second.clone()),
                read("second_of_array", &array, &isize_ty, second),
                range("range"),
                range("range_to"),
                range("range_from"),
                same("enum", &enum_ty),
                negate(&isize_ty, bits),
            ],
        });
        let name = format!("anneal-mir-eval-{test}-{target}-{}.json", std::process::id());
        let path = std::env::temp_dir().join(name);
        fs::write(&path, program.to_string()).unwrap();
        Self(path)
    }

    /// Run a command on one function. The text holds both output streams.
    fn run(&self, command: &str, body: &str, args: &[&str]) -> (Option<i32>, String) {
        let out = Command::new(bin_path())
            .arg(command)
            .arg(&self.0)
            .args(["--body", &format!("demo::{body}")])
            .args(args)
            .output()
            .unwrap();
        let text = [out.stdout, out.stderr].concat();
        (out.status.code(), String::from_utf8(text).unwrap())
    }
}

impl Drop for CaptureFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

#[test]
fn cli_reads_arguments_with_the_pointer_width_of_the_target() {
    for &(target, bits) in TARGETS {
        let file = CaptureFile::new("arguments", target, bits);
        let max = u128::MAX >> (128 - bits);
        let min = i128::MIN >> (128 - bits);
        for (body, arg, ret) in [
            ("usize", max.to_string(), format!("{max}usize")),
            ("isize", min.to_string(), format!("{min}isize")),
            ("isize", "-1".into(), "-1isize".into()),
            ("isize", format!("{max:#x}"), "-1isize".into()),
            ("second_of_slice", "[1,2]".into(), "2usize".into()),
            ("second_of_array", "[1,-2]".into(), "-2isize".into()),
            ("range", format!("1..{max}"), format!("1..{max}")),
            ("enum", "-1".into(), format!("enum#0::v0(discr={max})")),
        ] {
            let (code, out) = file.run("eval", body, &["--arg", &arg]);
            assert_eq!(code, Some(0), "{target}: {body}({arg}): {out}");
            assert!(out.ends_with(&format!("RETURNED {ret}\n")), "{target}: {body}({arg}): {out}");
        }

        // A value that the target cannot hold is an error in the argument.
        let above = max + 1;
        for (body, arg) in [
            ("usize", above.to_string()),
            ("isize", (min - 1).to_string()),
            ("isize", (-min).to_string()),
            ("second_of_slice", format!("[1,{above}]")),
            ("range", format!("1..{above}")),
            ("range_to", format!("..{above}")),
            ("range_from", format!("{above}..")),
        ] {
            let (code, out) = file.run("eval", body, &["--arg", &arg]);
            assert_eq!(code, Some(1), "{target}: {body}({arg}): {out}");
            assert!(out.contains("out of range for"), "{target}: {body}({arg}): {out}");
        }

        // The elements of a slice lie in memory with their size and alignment
        // on the target.
        let (_, out) = file.run("eval", "second_of_slice", &["--arg", "[1,2]", "--json"]);
        let trace: Value = serde_json::from_str(&out).unwrap();
        let slice = &trace["outcome"]["value"]["caller_mem"]["allocations"][0];
        let word = bits / 8;
        assert_eq!(slice["bytes"].as_array().unwrap().len(), 2 * word as usize, "{target}");
        assert_eq!(slice["align_log2"], word.ilog2(), "{target}");
    }
}

/// The only `isize` that has no negation on the target is its smallest one.
#[test]
fn cli_prints_the_input_of_a_panic_with_the_pointer_width_of_the_target() {
    for &(target, bits) in TARGETS {
        let file = CaptureFile::new("panic", target, bits);
        let args = format!("args=({}isize)", i128::MIN >> (128 - bits));
        let (code, out) = file.run("probe", "negate", &[]);
        assert_eq!(code, Some(0), "{target}: {out}");
        assert!(out.contains(&format!("UNWOUND {args}")), "{target}: {out}");

        let (code, out) = file.run("--find-panic", "negate", &["--panic", "abort"]);
        assert_eq!(code, Some(4), "{target}: {out}");
        assert!(out.contains(&format!("ABORTED {args}")), "{target}: {out}");
        let found = format!("PANIC_COUNTEREXAMPLE (minimized) {args}");
        assert!(out.contains(&found), "{target}: {out}");
    }
}
