// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Binding of the request's crate root, standard-library crate, and
//! instantiation scope to the capture.
//!
//! This module holds the instantiation scope test. `crate_root` and
//! `stdlib_crate` hold the other tests.

use super::*;

#[path = "capture_request_binding/crate_root.rs"]
mod crate_root;
#[path = "capture_request_binding/stdlib_crate.rs"]
mod stdlib_crate;

#[test]
fn verify_passes_instantiate_flags_and_rejects_mismatched_capture_scope() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn id<T>(x: T) -> T { x }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(project.path().join("Proof.lean"), b"-- proof\n").unwrap();

    // Malformed `--instantiate` JSON and `--request` + `--instantiate` conflict
    // must fail CLI validation with exit 2 and empty stdout.
    for bad in [
        &["verify", "--request", "r.json", "--instantiate", r#"{"path":"id","args":["usize"]}"#][..],
        &[
            "verify",
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--instantiate",
            "not-json",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ][..],
    ] {
        let output = command(Route::Direct, project.path()).args(bad).output().unwrap();
        assert_result(&output, 2, "", "error:");
        assert!(output.stdout.is_empty(), "{bad:?}: {output:?}");
    }

    let sysroot = project.path().join("sysroot");
    fs::create_dir(&sysroot).unwrap();
    let fake_lean = project.path().join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let recorded_args = project.path().join("capture.args");
    let fake_capture = project.path().join("fake-capture");
    // Emit a capture manifest whose scope omits the requested instantiation so
    // cargo-anneal rejects the mismatched scope before invoking Lean.
    let script = format!(
        "#!/bin/sh\n\
         set -eu\n\
         printf '%s\\n' \"$@\" > {args_file:?}\n\
         out_dir=''\n\
         while [ \"$#\" -gt 0 ]; do\n\
           if [ \"$1\" = '--out-dir' ]; then\n\
             shift\n\
             out_dir=\"$1\"\n\
           fi\n\
           shift\n\
         done\n\
         mkdir -p \"$out_dir\"\n\
         cat > \"$out_dir/capture.json\" <<'JSON'\n\
         {{\n\
           \"schema_version\": 5,\n\
           \"compiler\": {{\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\n\
           \"configuration\": {{\n\
             \"crate_root\": \"lib.rs\",\n\
             \"crate_name\": \"demo\",\n\
             \"target\": \"x86_64-unknown-linux-gnu\",\n\
             \"edition\": \"2024\",\n\
             \"cfg\": [],\n\
             \"env\": {{}}\n\
           }},\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": []}}, \"bodies\": []}}\n\
         }}\n\
         JSON\n\
         printf '{{\"status\":\"captured\"}}\\n'\n",
        args_file = recorded_args.display(),
    );
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let output = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--instantiate",
            r#"{"path":"id","args":["usize"]}"#,
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "capture", "{receipt}");
    assert!(
        receipt["detail"]
            .as_str()
            .unwrap_or("")
            .contains("capture differs from the requested compilation or scope"),
        "{receipt}"
    );
    let args_text = fs::read_to_string(&recorded_args).unwrap();
    assert!(
        args_text.lines().any(|line| line == r#"{"path":"id","args":["usize"]}"#),
        "expected serialized --instantiate JSON in capture args:\n{args_text}"
    );
}

#[test]
fn instantiate_cli_validation_conflicts_and_cargo_forwarding() {
    let d = tempfile::tempdir().unwrap();
    let (p, rt) = (d.path(), Route::Cargo);
    let base = "verify rustc lib.rs --crate-name c --spec-file S=S.lean --proof-file P=P.lean";
    let ex = "verify --manifest-path Cargo.toml --proof-dir p --exclude-trait core::fmt::Debug";
    let inst = r#"{"path":"f","args":[]}"#;
    for (cmd, v, msg) in [
        (base, r#"{"args":["u8"]}"#, "missing field `path`"),
        (base, r#"{"path":"f"}"#, "missing field `args`"),
        (base, r#"{"path":"f","args":"u8"}"#, "sequence"),
        (base, r#"{"path":"f","args":[1]}"#, "string"),
        (base, r#"{"path":"f","args":[],"extra":1}"#, "unknown field `extra`"),
        (ex, inst, "--exclude-trait"),
        ("verify --request r.json", inst, "--request"),
    ] {
        let a = ["--instantiate", v];
        let o = command(rt, p).args(cmd.split_whitespace()).args(a).output().unwrap();
        assert!(o.stdout.is_empty(), "{v}: {o:?}");
        let pfx = if cmd == base { "invalid `--instantiate` JSON" } else { "cannot be used with" };
        [pfx, "--instantiate", msg].into_iter().for_each(|s| assert_result(&o, 2, "", s));
    }
}

#[cfg(unix)]
struct Cap(tempfile::TempDir);
#[cfg(unix)]
impl Cap {
    fn new() -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};
        let d = tempfile::tempdir().unwrap();
        let p = d.path();
        fs::create_dir(p.join("sys")).unwrap();
        fs::write(p.join("lib.rs"), "pub fn id<T>(x: T) -> T { x }\n").unwrap();
        for f in ["Spec.lean", "Proof.lean"] {
            fs::write(p.join(f), "").unwrap();
        }
        let sh = format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > {0}/args\nout=\"\"\nwhile [ \"$#\" -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && out=\"$1\"; shift; done\nmkdir -p \"$out\"\n[ -s {0}/b ] && cp {0}/b \"$out/capture.json\"\ncat {0}/o; cat {0}/e >&2\nexit $(cat {0}/r)\n",
            p.display()
        );
        let ln = format!("#!/bin/sh\n: > {}/lean.ran\n", p.display());
        for (n, s) in [("cap", &sh), ("lean", &ln)] {
            fs::write(p.join(n), s).unwrap();
            fs::set_permissions(p.join(n), fs::Permissions::from_mode(0o755)).unwrap();
        }
        Self(d)
    }
    fn chk(&self, rt: Route, x: &[&str], b: &str, c: (i32, &str, &str), e: (i32, &str, &str)) {
        let p = self.0.path();
        for (k, v) in [("b", b), ("r", &c.0.to_string()), ("o", c.1), ("e", c.2)] {
            std::fs::write(p.join(k), v).unwrap();
        }
        let pre = format!(
            "verify --format json --capture {0}/cap --sysroot {0}/sys --lean {0}/lean rustc lib.rs --crate-name demo --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean",
            p.display()
        );
        let o = command(rt, p).args(pre.split_whitespace()).args(x).output().unwrap();
        assert_eq!(o.status.code(), Some(e.0), "{o:?}");
        let r: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
        assert_eq!(r["status"].as_str(), Some(e.1), "{r}");
        assert_eq!(r["phase"].as_str(), Some("capture"), "{r}");
        assert!(r["detail"].as_str().unwrap_or("").contains(e.2), "expected {}: {r}", e.2);
    }
    fn json(s: u32, ok_c: bool, m: u32, cfg: &str, sc: &str, src: &str) -> String {
        let com = if ok_c { "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1" } else { "0000" };
        format!(
            r#"{{"schema_version":{s},"compiler":{{"commit":"{com}"}},"configuration":{{"crate_root":"lib.rs","crate_name":"demo","crate_type":"lib","panic":"unwind","overflow_checks":false,"target":"x86_64-unknown-linux-gnu","edition":"2024","cfg":[],"env":{{}}{cfg}}},"source_files":[{src}],"census":[],"selected":[],"program":{{"mir_profile_version":{m},"scope":{sc},"bodies":[]}}}}"#
        )
    }
}

#[cfg(unix)]
#[test]
fn capture_multiple_instantiations_and_exit_status_envelopes() {
    let e = Cap::new();
    let (ia, ib) = (r#"{"path":"a","args":["u8"]}"#, r#"{"path":"b","args":["u16"]}"#);
    let sc = format!(r#"{{"kind":"selected_unit","roots":[],"instantiations":[{ia}]}}"#);
    let (j, ok) = (Cap::json(5, true, 1, "", &sc, ""), r#"{"status":"captured"}"#);
    let fl = ["--instantiate", ib, "--instantiate", ia, "--instantiate", ia];
    let diff = "capture differs from the requested compilation or scope";
    e.chk(Route::Cargo, &fl, &j, (0, ok, ""), (2, "tool_failed", diff));
    let raw = std::fs::read_to_string(e.0.path().join("args")).unwrap();
    let a: Vec<_> = raw.lines().collect();
    assert!(a.windows(2).filter(|w| w[0] == "--instantiate").map(|w| w[1]).eq([ia, ib]));
    let u = r#"{"status":"unsupported","unsupported":[{"path":"p","reason":"r"}]}"#;
    let c = r#"{"status":"compiler_failed","diagnostics":["bad"]}"#;
    for (code, msg, err, rc, st, sub) in [
        (1, "", "cap-boom", 2, "tool_failed", "cap-boom"),
        (1, r#"{"status":"weird"}"#, "", 2, "tool_failed", "weird"),
        (1, u, "", 1, "unsupported", "unsupported"),
        (1, c, "", 2, "compiler_failed", "compiler_failed"),
        (0, ok, "", 2, "tool_failed", "No such file or directory"),
    ] {
        e.chk(Route::Direct, &["--select", "id"], "", (code, msg, err), (rc, st, sub));
    }
    assert!(!e.0.path().join("lean.ran").exists());
}

#[cfg(unix)]
#[test]
fn capture_manifest_schema_config_and_source_binding_rejections() {
    use serde_json::{Value, json};

    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let (sel, ok) = (&["--select", "id"], (0, r#"{"status":"captured"}"#, ""));
    let bad = |b: &str, m: &str| e.chk(Route::Direct, sel, b, ok, (2, "tool_failed", m));
    let (su, sd) = (r#"{"path":"other.rs","sha256":"00"}"#, r#"{"path":"lib.rs","sha256":"00"}"#);
    for (s, ok_c, m, sc_i, src, msg) in [
        (4, true, 1, sc, "", "unexpected capture schema or compiler"),
        (5, false, 1, sc, "", "unexpected capture schema or compiler"),
        (5, true, 0, sc, "", "unsupported captured MIR profile version 0"),
        (5, true, 3, sc, "", "unsupported captured MIR profile version 3"),
        (5, true, 4, sc, "", "unsupported captured MIR profile version 4"),
        (5, true, 1, r#"{"kind":"selected_unit","roots":["other"]}"#, "", diff),
        (5, true, 1, sc, su, "compiler read an undeclared source"),
        (5, true, 1, sc, sd, "compiler read different source bytes"),
    ] {
        bad(&Cap::json(s, ok_c, m, "", sc_i, src), msg);
    }
    // Change a single value, leaving malformed JSON to the separate
    // duplicate-key tests. Reach the configuration comparison every time.
    let valid: Value = serde_json::from_str(&Cap::json(5, true, 1, "", sc, "")).unwrap();
    for (field, value) in [
        ("crate_name", json!("wrong")),
        ("crate_type", json!("bin")),
        ("panic", json!("abort")),
        ("overflow_checks", json!(true)),
        ("target", json!("aarch64-unknown-linux-gnu")),
        ("edition", json!("2021")),
        ("cfg", json!(["x"])),
        ("env", json!({"K": "V"})),
        ("experimental_tree_borrows", json!(true)),
    ] {
        let mut actual = valid.clone();
        actual["configuration"][field] = value;
        bad(&actual.to_string(), diff);
    }
    // Neither capability was requested.
    let digest = "a".repeat(64);
    for cfg in [
        format!(r#""externs":{{"dep":"{digest}"}}"#),
        r#""pruned_native_libraries":true"#.to_owned(),
    ] {
        bad(&Cap::json(5, true, 1, &format!(",{cfg}"), sc, ""), diff);
    }
    assert!(!e.0.path().join("lean.ran").exists());
}

#[cfg(unix)]
#[test]
fn selected_externs_require_the_exact_requested_digests() {
    use sha2::{Digest, Sha256};

    let e = Cap::new();
    let path = e.0.path().join("dep=1.rmeta");
    std::fs::write(&path, b"metadata").unwrap();
    let digest = format!("{:x}", Sha256::digest(b"metadata"));
    let pins = format!(r#","externs":{{"dep":"{digest}"}}"#);
    let diff = "capture differs from the requested compilation or scope";
    for (cfg, detail) in [
        (String::new(), diff),
        (r#","externs":{}"#.to_owned(), diff),
        (pins.replace(&digest, &"0".repeat(64)), diff),
        (pins.replace("dep", "other"), diff),
        (format!("{pins}{pins}"), "duplicate JSON object key `externs`"),
        (
            pins.replace(r#""dep":"#, &format!(r#""dep":"{}","dep":"#, "0".repeat(64))),
            "duplicate JSON object key `dep`",
        ),
        (format!(r#"{pins},"pruned_native_libraries":true"#), diff),
        (format!(r#"{pins},"allow_foreign_exports":true"#), "cannot be enabled with externs"),
        // Only a matching manifest can proceed to reading Captured.lean,
        // which the fake capture does not emit.
        (pins, "No such file or directory"),
    ] {
        e.chk(
            Route::Direct,
            &["--select", "id", "--extern", "dep=dep=1.rmeta"],
            &Cap::json(5, true, 1, &cfg, r#"{"kind":"selected_unit","roots":["id"]}"#, ""),
            (0, r#"{"status":"captured"}"#, ""),
            (2, "tool_failed", detail),
        );
    }
    let argv = std::fs::read_to_string(e.0.path().join("args")).unwrap();
    assert!(argv.lines().any(|arg| arg == format!("--extern=dep={}", path.display())));
    assert!(!argv.contains("--allow-foreign-exports"));
}

#[test]
fn extern_cli_requires_distinct_library_bindings_and_protects_inputs() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    let input = dir.join("dep.rlib");
    std::fs::write(&input, b"artifact").unwrap();
    let verify = "verify --capture cap --sysroot sys --lean lean \
                  rustc lib.rs --crate-name demo --spec-file Spec=S --proof-file Proof=P";
    for (args, message) in [
        ("--extern dep=dep.rlib", "selected library unit"),
        ("--select f --crate-type bin --extern dep=dep.rlib", "selected library unit"),
        ("--select f --extern dep=dep.rlib --extern dep=d.rmeta", "duplicate --extern"),
        ("--select f --extern core=dep.rlib", "reserved --extern"),
        ("--select f --extern dep=d.so", ".rlib or .rmeta"),
        ("--select f --extern dep", "expected NAME=PATH"),
    ] {
        let out = command(Route::Direct, dir)
            .args(verify.split_whitespace())
            .args(args.split_whitespace())
            .output()
            .unwrap();
        assert_result(&out, 2, "", message);
    }
    for output in ["--receipt-out", "--timing-sidecar-out"] {
        let out = command(Route::Direct, dir)
            .args(verify.split_whitespace())
            .args(["--select", "f", "--extern", "dep=dep.rlib", output, "dep.rlib"])
            .output()
            .unwrap();
        assert_result(&out, 2, "aliases verification input", "");
        assert_eq!(std::fs::read(&input).unwrap(), b"artifact");
    }
}

#[cfg(unix)]
#[test]
fn capture_experimental_tree_borrows_opt_in_forwards_flag_and_authenticates_v3() {
    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let ok = (0, r#"{"status":"captured"}"#, "");
    let tb_flags = &["--select", "id", "--experimental-tree-borrows"];

    // When opted into `--experimental-tree-borrows`, Profile v1/v2 captures
    // fail closed as unsupported MIR profile versions.
    for v in [0, 1, 2, 4] {
        e.chk(
            Route::Direct,
            tb_flags,
            &Cap::json(5, true, v, r#","experimental_tree_borrows":true"#, sc, ""),
            ok,
            (2, "tool_failed", &format!("unsupported captured MIR profile version {v}")),
        );
    }
    let forwarded = std::fs::read_to_string(e.0.path().join("args")).unwrap();
    assert!(
        forwarded.lines().any(|arg| arg == "--experimental-tree-borrows"),
        "expected --experimental-tree-borrows in capture argv:\n{forwarded}"
    );

    // Profile v3 without `configuration.experimental_tree_borrows = true`
    // (either omitted or false) fails closed.
    for cfg in ["", r#","experimental_tree_borrows":false"#] {
        e.chk(
            Route::Direct,
            tb_flags,
            &Cap::json(5, true, 3, cfg, sc, ""),
            ok,
            (2, "tool_failed", diff),
        );
    }

    // Profile v3 with matching `configuration.experimental_tree_borrows = true`
    // crosses the capture authentication gate (then fails downstream on missing
    // `Captured.lean` because the stub capture does not emit Lean files).
    e.chk(
        Route::Direct,
        tb_flags,
        &Cap::json(5, true, 3, r#","experimental_tree_borrows":true"#, sc, ""),
        ok,
        (2, "tool_failed", "No such file or directory"),
    );
    assert!(!e.0.path().join("lean.ran").exists());
}

#[cfg(unix)]
#[test]
fn capture_concurrent_opt_in_forwards_flag_and_authenticates_configuration() {
    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let ok = (0, r#"{"status":"captured"}"#, "");
    let conc_flags = &["--select", "id", "--concurrent"];

    // When opted into `--concurrent`, every capture other than Profile v2
    // fails closed as an unsupported MIR profile version.
    for v in [0, 1, 3, 4] {
        e.chk(
            Route::Direct,
            conc_flags,
            &Cap::json(5, true, v, r#","concurrent":true"#, sc, ""),
            ok,
            (2, "tool_failed", &format!("unsupported captured MIR profile version {v}")),
        );
    }
    let forwarded = std::fs::read_to_string(e.0.path().join("args")).unwrap();
    assert!(
        forwarded.lines().any(|arg| arg == "--concurrent"),
        "expected --concurrent in capture argv:\n{forwarded}"
    );

    // Profile v2 without `configuration.concurrent = true` (either omitted or
    // false) fails closed.
    for cfg in ["", r#","concurrent":false"#] {
        e.chk(
            Route::Direct,
            conc_flags,
            &Cap::json(5, true, 2, cfg, sc, ""),
            ok,
            (2, "tool_failed", diff),
        );
    }

    // A request that did not opt in never accepts a concurrent capture.
    e.chk(
        Route::Direct,
        &["--select", "id"],
        &Cap::json(5, true, 2, r#","concurrent":true"#, sc, ""),
        ok,
        (2, "tool_failed", diff),
    );

    // Profile v2 with matching `configuration.concurrent = true` crosses the
    // capture authentication gate (then fails downstream on missing
    // `Captured.lean` because the stub capture does not emit Lean files).
    e.chk(
        Route::Direct,
        conc_flags,
        &Cap::json(5, true, 2, r#","concurrent":true"#, sc, ""),
        ok,
        (2, "tool_failed", "No such file or directory"),
    );
    assert!(!e.0.path().join("lean.ran").exists());
}

#[cfg(unix)]
#[test]
fn capture_target_feature_forwards_flag_and_authenticates_both_records() {
    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let ok = (0, r#"{"status":"captured"}"#, "");
    // `configuration` and `program` members of a stub manifest.
    let manifest = |profile: u32, cfg: &str, program: &str| {
        Cap::json(5, true, profile, cfg, sc, "")
            .replace(r#""mir_profile_version""#, &format!(r#"{program}"mir_profile_version""#))
    };
    for (feature, other) in [("avx2", "avx512f"), ("avx512f", "avx2")] {
        let flags = &["--select", "id", "--target-feature", feature];
        let in_cfg = |value: &str| format!(r#","target_feature":{value}"#);
        let in_program = |value: &str| format!(r#""target_feature":{value},"#);
        let (this, that) = (format!("\"{feature}\""), format!("\"{other}\""));

        // The feature leaves the profile of the request. Profile v1, which
        // does not check the feature, is not one of them.
        let tb_flags = &[flags, &["--experimental-tree-borrows"][..]].concat();
        let tb_cfg = format!(r#","experimental_tree_borrows":true{}"#, in_cfg(&this));
        for (flags, cfg, profile) in [(&flags[..], in_cfg(&this), 2), (&tb_flags[..], tb_cfg, 3)] {
            for v in [0, 1, 2, 3, 4] {
                let version = format!("unsupported captured MIR profile version {v}");
                // Matching records pass this check. The stub then has no Lean
                // file.
                let detail = if v == profile { "No such file or directory" } else { &version };
                e.chk(
                    Route::Direct,
                    flags,
                    &manifest(v, &cfg, &in_program(&this)),
                    ok,
                    (2, "tool_failed", detail),
                );
            }
            let forwarded = std::fs::read_to_string(e.0.path().join("args")).unwrap();
            let args: Vec<_> = forwarded.lines().collect();
            assert!(args.windows(2).any(|w| w == ["--target-feature", feature]), "{forwarded}");
        }

        // Each record must name the requested feature.
        for (cfg, program) in [
            (String::new(), String::new()),
            (in_cfg(&this), String::new()),
            (String::new(), in_program(&this)),
            (in_cfg(&that), in_program(&that)),
            (in_cfg(&that), in_program(&this)),
            (in_cfg(&this), in_program(&that)),
            (in_cfg("null"), in_program(&this)),
            (in_cfg(&format!("\"+{feature}\"")), in_program(&this)),
        ] {
            e.chk(Route::Direct, flags, &manifest(2, &cfg, &program), ok, (2, "tool_failed", diff));
            let cfg = format!(r#","experimental_tree_borrows":true{cfg}"#);
            let tb = manifest(3, &cfg, &program);
            e.chk(Route::Direct, tb_flags, &tb, ok, (2, "tool_failed", diff));
        }

        // A baseline request never accepts a capture for more hardware.
        for (cfg, program) in [
            (in_cfg(&this), in_program(&this)),
            (in_cfg(&this), String::new()),
            (String::new(), in_program(&this)),
        ] {
            e.chk(
                Route::Direct,
                &["--select", "id"],
                &manifest(2, &cfg, &program),
                ok,
                (2, "tool_failed", diff),
            );
        }
        let forwarded = std::fs::read_to_string(e.0.path().join("args")).unwrap();
        assert!(!forwarded.contains("--target-feature"), "{forwarded}");
    }

    // No other value, sign or list, and no concurrent request, gets as far as
    // running capture.
    std::fs::remove_file(e.0.path().join("args")).unwrap();
    for flags in [
        &["--target-feature", "+avx2"][..],
        &["--target-feature", "avx2,avx512f"],
        &["--target-feature", "avx"],
        &["--target-feature", "baseline"],
        &["--target-feature", "avx2", "--concurrent"],
    ] {
        let output = command(Route::Direct, e.0.path())
            .args([
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "demo",
                "--select",
                "id",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ])
            .args(flags)
            .output()
            .unwrap();
        assert_result(&output, 2, "", "error:");
    }
    assert!(!e.0.path().join("args").exists());
    assert!(!e.0.path().join("lean.ran").exists());
}

/// Runs `verify` to a success receipt with a stub capture tool and stub Lean
/// tools. The stub capture records the `--target-feature` that it is given.
#[cfg(unix)]
#[test]
fn success_receipt_discloses_the_build_target_feature() {
    use std::{fs, os::unix::fs::PermissionsExt};

    use anneal_testkit::SyntheticNdjsonSysroot;
    use cargo_anneal::ndjson_comparator::{
        PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS, STANDARD_PERMITTED_AXIOMS,
    };
    use serde_json::{Value, json};

    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::write(root.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(root.join("Spec.lean"), b"prelude\n").unwrap();
    fs::write(root.join("Proof.lean"), b"prelude\n").unwrap();
    let sysroot = root.join("rust-sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let harness = SyntheticNdjsonSysroot::new(
        root,
        &PINNED_INIT_PRIMITIVES,
        &STANDARD_PERMITTED_AXIOMS,
        &PINNED_SYSTEM_PLATFORM_DECLS,
    )
    .and_then(SyntheticNdjsonSysroot::with_profile_v2_roots)
    .unwrap();

    let recorded = r#","opt_level":0,"debug_assertions":false,"mir_preserve_ub":true,"pointer_bits":64,"endian":"little","declared_source_files":["lib.rs"]@CFG@"#;
    let scope = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let manifest = Cap::json(5, true, 2, recorded, scope, "")
        .replace(r#""mir_profile_version""#, r#"@PROGRAM@"mir_profile_version""#);
    let capture = root.join("fake-capture");
    fs::write(
        &capture,
        format!(
            r#"#!/bin/sh
set -eu
out='' cfg='' program=''
while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir) shift; out="$1" ;;
    --target-feature)
      shift
      cfg=",\"target_feature\":\"$1\""
      program="\"target_feature\":\"$1\"," ;;
  esac
  shift
done
mkdir -p "$out"
sed -e "s/@CFG@/$cfg/" -e "s/@PROGRAM@/$program/" > "$out/capture.json" <<'JSON'
{manifest}
JSON
printf 'prelude\n' > "$out/Captured.lean"
printf '{{"status":"captured"}}\n'
"#
        ),
    )
    .unwrap();
    fs::set_permissions(&capture, fs::Permissions::from_mode(0o755)).unwrap();

    let disclosed = |receipt: &Value| -> Vec<String> {
        let assumptions = receipt["assumptions"].as_array().unwrap();
        assumptions
            .iter()
            .map(|a| a.as_str().unwrap().to_owned())
            .filter(|a| a.contains("target-feature") || a.contains("CPU support"))
            .collect()
    };
    for feature in [None, Some("avx2")] {
        let artifacts = root.join(format!("artifacts-{}", feature.unwrap_or("baseline")));
        let mut verify = command(Route::Direct, root);
        verify
            .args(["verify", "--format", "json", "--no-cache", "--allow-unpinned-lean"])
            .arg("--allow-unsandboxed-elaboration")
            .arg("--artifacts")
            .arg(&artifacts)
            .arg("--capture")
            .arg(&capture)
            .arg("--sysroot")
            .arg(&sysroot)
            .arg("--lean")
            .arg(harness.lean_bin())
            .args(["rustc", "lib.rs", "--crate-name", "demo", "--select", "id"])
            .args(["--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean"]);
        if let Some(feature) = feature {
            verify.args(["--target-feature", feature]);
        }
        let output = verify.output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{feature:?}: {output:?}");
        let receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "tainted_selected_unit_verified", "{receipt}");
        assert_eq!(receipt["audit"]["canonicalRoot"], "Trusted.MirSemantics.UnitTheoremV2");
        assert_eq!(
            receipt["configuration"].as_object().unwrap().get("target_feature"),
            feature.map(Value::from).as_ref()
        );
        let expected: Vec<_> = feature
            .map(|f| {
                format!(
                    "the crate was captured with -Ctarget-feature=+{f}; running any of its code \
                     requires CPU support for {f} and its implied features"
                )
            })
            .into_iter()
            .collect();
        assert_eq!(disclosed(&receipt), expected);

        // The retained capture still names the feature when a receipt drops
        // both the member and its assumption, or when it adds them.
        let inspect = |receipt: &Value| {
            let path = root.join("receipt.json");
            fs::write(&path, serde_json::to_vec(receipt).unwrap()).unwrap();
            command(Route::Direct, root)
                .args(["inspect", "receipt.json", "--passive", "--verify-artifacts"])
                .arg(&artifacts)
                .output()
                .unwrap()
        };
        let output = inspect(&receipt);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let mut forged = receipt.clone();
        let assumptions = forged["assumptions"].as_array_mut().unwrap();
        if feature.is_some() {
            assumptions.retain(|a| !expected.iter().any(|e| a == e));
            forged["configuration"].as_object_mut().unwrap().remove("target_feature");
        } else {
            assumptions.push(json!(
                "the crate was captured with -Ctarget-feature=+avx2; running any of its code \
                 requires CPU support for avx2 and its implied features"
            ));
            forged["configuration"]["target_feature"] = json!("avx2");
        }
        let output = inspect(&forged);
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        assert_ne!(output.status.code(), Some(0), "{text}");
        assert!(text.contains("`configuration.target_feature` ("), "{text}");
    }
}

/// A capture answers a request only for the target the request names. The
/// refusal of an AArch64 capture for an x86-64 request is one of the cases of
/// `capture_manifest_schema_config_and_source_binding_rejections`.
#[cfg(unix)]
#[test]
fn capture_target_is_forwarded_and_never_substituted() {
    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let ok = (0, r#"{"status":"captured"}"#, "");
    let (x86, aarch64) = ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu");
    let forwarded = || -> Vec<String> {
        let argv = std::fs::read_to_string(e.0.path().join("args")).unwrap();
        let argv: Vec<_> = argv.lines().map(str::to_owned).collect();
        argv.windows(2).filter(|w| w[0] == "--target").map(|w| w[1].clone()).collect()
    };
    let default = Cap::json(5, true, 1, "", sc, "");
    let arm = default.replace(x86, aarch64);
    assert_ne!(default, arm);

    // A request that names no target means x86-64.
    e.chk(Route::Direct, &["--select", "id"], &arm, ok, (2, "tool_failed", diff));
    assert_eq!(forwarded(), [x86]);

    // An x86-64 capture does not answer an AArch64 request.
    let flags = &["--select", "id", "--target", aarch64];
    e.chk(Route::Cargo, flags, &default, ok, (2, "tool_failed", diff));
    assert_eq!(forwarded(), [aarch64]);

    // The matching capture passes this gate. It then fails on the missing
    // `Captured.lean`, because the stub capture emits no Lean files.
    let absent = "No such file or directory";
    e.chk(Route::Direct, flags, &arm, ok, (2, "tool_failed", absent));
    assert!(!e.0.path().join("lean.ran").exists());
}
