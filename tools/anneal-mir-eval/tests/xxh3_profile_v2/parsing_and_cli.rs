// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The capture as a document: the packed fixture, the parsed program, and the
//! `list`, `eval` and `probe` commands on a manifest that contains it.

use std::process::{Command, Output};

use super::*;

/// The checked-in text is what [`regenerate_the_packed_fixtures`] writes, so
/// packing and unpacking lose nothing.
#[test]
fn fixture_is_the_packed_form_of_the_program() {
    assert!(render_fixture(program_json(), &["std"], None) == PACKED, "the fixture is stale");
}

#[test]
fn packing_restores_every_kind_of_json_value() {
    let document = json!({
        "kind": 7,
        "empty": [{}, [], "", null, true, -1],
        "nested": [{ "kind": "a", "x": [1, 2, 3, 4] }, { "kind": "a", "x": [1, 2, 3, 4] }],
        "shared": { "kind": "b", "x": [1, 2, 3, 4], "y": { "kind": "a", "x": [1, 2, 3, 4] } },
    });
    let packed = packed_json::pack(&document);
    assert_eq!(packed_json::unpack(&packed), document);
    assert_eq!(packed["shared"].as_array().unwrap().len(), 2, "[1, 2, 3, 4] and its owner");
}

#[test]
fn program_parses_and_serializes_without_loss() {
    let program = program();
    assert_eq!((program.bodies.len(), program.mir_profile_version), (52, 2));
    let requires = |detected| {
        let features = Some(features(detected).collect());
        program.bodies.iter().filter(|b| b.target_feature == features).count()
    };
    assert_eq!((requires(AVX2), requires(AVX512)), (9, 9));

    let text = serde_json::to_string(program).unwrap();
    assert!(!text.contains("unsupported"), "a construct without a parsed form");
    let again = CaptureInput::from_json_str(&text).unwrap().into_program();
    assert!(again == *program, "the program changes when it is written and read");
}

/// `program` inside a manifest, as the capture tool writes it.
pub fn manifest(program: &Value) -> Value {
    let digest = "0".repeat(64);
    let mut program = program.clone();
    let fields = program.as_object_mut().unwrap();
    let pointer_bits = fields.remove("pointer_width_bits").unwrap();
    let target = fields.remove("target").unwrap_or(json!("x86_64-unknown-linux-gnu"));
    let big = target == "aarch64_be-unknown-linux-gnu";
    let mut manifest = json!({
        "schema_version": 5,
        "compiler": {
            "commit": "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1",
            "version": "1.98.0-nightly",
            "sysroot": "/sysroot",
            "rustc_sha256": digest,
            "driver": {
                "linkage": "dynamic_dso",
                "driver_sha256": digest,
                "dso_digests": {},
            },
        },
        "configuration": {
            "crate_root": "src/lib.rs",
            "crate_name": "xxh3",
            "crate_type": "lib",
            "panic": program["panic"],
            "edition": "2024",
            "target": target,
            "cfg": [],
            "env": {},
            "opt_level": 0,
            "debug_assertions": false,
            "overflow_checks": program["overflow_checks"],
            "mir_preserve_ub": true,
            "pointer_bits": pointer_bits,
            "endian": if big { "big" } else { "little" },
            "declared_source_files": ["src/lib.rs"],
        },
        "source_files": [],
        "census": [],
        "selected": [],
        "unsupported": [],
        "program": program,
    });
    if let Some(feature) = program.get("target_feature") {
        manifest["configuration"]["target_feature"] = feature.clone();
    }
    manifest
}

struct CaptureFile(PathBuf);

impl CaptureFile {
    fn new(test: &str) -> Self {
        Self::of(test, program_json())
    }

    fn of(test: &str, program: &Value) -> Self {
        let name = format!("anneal-mir-eval-xxh3-{test}-{}.json", std::process::id());
        let path = env::temp_dir().join(name);
        fs::write(&path, manifest(program).to_string()).unwrap();
        Self(path)
    }

    fn command(&self, command: &str, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval"))
            .arg(command)
            .arg(&self.0)
            .args(args)
            .output()
            .unwrap()
    }

    /// Run `eval --json` and return the exit code and the printed outcome.
    fn eval(&self, body: &str, args: &[&str], flags: &[&str]) -> (i32, Value) {
        let mut all = vec!["--body", body, "--json"];
        all.extend(args.iter().flat_map(|arg| ["--arg", arg]));
        all.extend(flags);
        let out = self.command("eval", &all);
        let trace: Value = serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|err| panic!("{err}: {}", String::from_utf8_lossy(&out.stderr)));
        (out.status.code().unwrap(), trace["outcome"].clone())
    }
}

impl Drop for CaptureFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn success(out: Output) -> String {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{:?}: {stderr}", out.status.code());
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn list_names_every_body_with_its_signature() {
    let file = CaptureFile::new("list");
    let listed = success(file.command("list", &[]));
    assert_eq!(listed.lines().filter(|line| line.contains("xxh3::")).count(), 52);
    for signature in [
        "xxh3::hash128_with_seed(&[u8], u64) -> u128",
        "xxh3::secret_window(&[u8], usize) -> &[u8; 64]",
        "xxh3::store_u64s_avx512(&mut [u64; 8], Simd<i64, 8>) -> ()",
    ] {
        assert!(listed.contains(signature), "{signature} not in\n{listed}");
    }
}

/// No body of a build with AVX2 has to say that it needs the feature, so the
/// first line does. It also names the target.
#[test]
fn list_names_the_build() {
    let header =
        |file: &CaptureFile| success(file.command("list", &[])).lines().next().unwrap().to_owned();
    let default = header(&CaptureFile::new("default-build"));
    assert!(
        default.ends_with(", target=x86_64-unknown-linux-gnu, target_feature=none)"),
        "{default}"
    );
    let avx2 = header(&CaptureFile::of("avx2-build", variants::NO_STD_AVX2.json()));
    assert!(avx2.ends_with(", target_feature=avx2)"), "{avx2}");
    let aarch64 = header(&CaptureFile::of("aarch64-build", variants::AARCH64.json()));
    assert!(aarch64.contains(", target=aarch64-unknown-linux-gnu, "), "{aarch64}");
}

/// Neither an unmodeled construct nor undefined behavior is reachable from
/// the generated arguments, whichever features the machine reports.
#[test]
fn probe_covers_every_body() {
    let file = CaptureFile::new("probe");
    for features in [&[][..], &["--x86-feature", "avx2"], &["--x86-feature", "avx512f"]] {
        let mut args = vec!["--all", "--cases", "8", "--json"];
        args.extend(features);
        let reports: Value = serde_json::from_str(&success(file.command("probe", &args))).unwrap();
        let reports = reports.as_array().unwrap();
        assert_eq!(reports.len(), 52);
        for report in reports {
            let name = &report["identity"];
            assert_eq!(report["cases_run"], 8, "{name}");
            assert_eq!(report["unsupported_param_shape"], false, "{name}");
            for count in ["undefined_count", "unsupported_count", "out_of_fuel_count"] {
                assert_eq!(report[count], 0, "{name}: {count}");
            }
        }
    }
}

#[test]
fn eval_takes_slices_arrays_and_detector_answers() {
    let file = CaptureFile::new("eval");
    let bits = |(code, outcome): (i32, Value)| {
        assert_eq!(code, 0, "{outcome}");
        outcome["value"]["ret"]["value"]["bits"].as_str().unwrap().to_owned()
    };
    assert_eq!(bits(file.eval("xxh3::mul128_and_xor", &["1", "7"], &[])), "7");
    let word = 0x0807_0605_0403_0201_u64.to_string();
    let get = file.eval("xxh3::get_u64", &["[1,2,3,4,5,6,7,8]", "0"], &["--overflow-checks"]);
    assert_eq!(bits(get), word);

    // The published digest of no bytes, for a seed of zero.
    let digest = 0x99aa_06d3_0147_98d8_6001_c324_468d_497f_u128.to_string();
    for flags in [&[][..], &["--x86-feature", "avx2", "--x86-feature", "avx512f"]] {
        assert_eq!(bits(file.eval("xxh3::hash128_with_seed", &["[]", "0"], flags)), digest);
    }

    // An array argument lives in caller memory, which the outcome shows.
    let zeros = format!("[{}]", ["0"; 64].join(","));
    let args = ["[1,2,3,4,5,6,7,8]", &zeros, &zeros];
    let (code, outcome) = file.eval("xxh3::accumulate_stripe_generic", &args, &[]);
    assert_eq!((code, &outcome["value"]["ret"]["kind"]), (0, &json!("unit")));
}

/// Exit codes tell a panic (0), undefined behavior (2), an unmodeled run (3)
/// and a usage error (1) apart.
#[test]
fn eval_separates_panics_undefined_and_unsupported() {
    let file = CaptureFile::new("exit");
    let (code, outcome) = file.eval("xxh3::get_u64", &["[1,2,3]", "0"], &[]);
    assert_eq!((code, &outcome["value"]["kind"]), (0, &json!("unwound")));

    let query = json!({
        "args": [{
            "kind": "ptr",
            "value": { "alloc_id": 1, "offset_bytes": 0, "width": "isize" },
        }],
        "caller_mem": { "allocations": [{
            "alloc_id": 1,
            "align_log2": 0,
            "mutability": "shared",
            "bytes": vec![json!({ "kind": "init", "byte": 0, "prov": null }); 31],
            "live": true,
        }] },
    });
    let path = file.0.with_extension("query");
    fs::write(&path, query.to_string()).unwrap();
    let flags = ["--query", path.to_str().unwrap()];
    let (code, outcome) = file.eval("xxh3::load_bytes_avx2", &[], &flags);
    fs::remove_file(&path).unwrap();
    assert_eq!((code, &outcome["value"]["kind"]), (2, &json!("undefined")), "{outcome}");

    let (code, outcome) = file.eval("xxh3::mul128_and_xor", &["1", "7"], &["--strict-v1"]);
    assert_eq!((code, &outcome["value"]["kind"]), (3, &json!("unsupported")));

    for args in [
        &["--body", "xxh3::mul128_and_xor", "--x86-feature", "sse9"][..],
        &["--body", "xxh3::load_bytes_avx2", "--arg", "[1,2,3]"],
    ] {
        assert_eq!(file.command("eval", args).status.code(), Some(1), "{args:?}");
    }
}
