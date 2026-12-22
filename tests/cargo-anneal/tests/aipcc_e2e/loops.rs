// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled `Anneal.AiPcc` regression on `while` loops, whose MIR has locals of
//! type `!` without storage markers.

use super::*;

/// `gf256_mul_11b` is a copy of `octets_gfni::gf256_mul_11b` of `raptorq`
/// 2.0.2, made public and without its `cfg` attribute. It is licensed under the
/// Apache License, Version 2.0 only (see `THIRD_PARTY_NOTICES.md`).
const LOOP_CRATE_LIB: &str = r#"#![no_std]

pub const fn gf256_mul_11b(a: u8, b: u8) -> u8 {
    let mut r: u16 = 0;
    let mut i = 0;
    while i < 8 {
        if b & (1 << i) != 0 {
            r ^= (a as u16) << i;
        }
        i += 1;
    }
    i = 15;
    while i >= 8 {
        if r & (1 << i) != 0 {
            r ^= 0x11B << (i - 8);
        }
        if i == 0 {
            break;
        }
        i -= 1;
    }
    r as u8
}
"#;

/// The proof supplies the invariants of the two loop headers, `bb1` and `bb7`.
/// They differ in which of the two loop results, `_5` and `_22`, is live.
const LOOP_PROOF: &str = r#"module
prelude
public import Expected
import Anneal.AiPcc.MirPcc

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc

private theorem entry_env :
    (AutoProve.buildEntryEnv? Captured.body_0).isSome = true := rfl

private def u8Top : MirAbsSlot := .uint .i8 (AbsVal.topInit 8)

private def header (first second : MirAbsSlot) : MirAbsEnv :=
  [.uint .i8 (AbsVal.uninit 8), u8Top, u8Top, .uint .i16 (AbsVal.topInit 16),
   .sint .i32 (AbsVal.topInit 32), first, .unit,
   .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
   .dead, .never, .dead, .never, second,
   .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
   .dead, .dead, .dead, .never, .never, .dead, .never, .dead]

private def cutpoints : List (BasicBlockId × MirAbsEnv) :=
  [(1, header .unit .dead), (7, header .dead .unit)]

set_option maxRecDepth 1024 in
private theorem body0_verified :
    BodyVerified Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) :=
  AutoProve.bodyVerified_of_autoVerifyCutpoints
    (retInv := u8Top) (cutpoints := cutpoints)
    (rpoOrder := AutoProve.defaultRpoOrder Captured.body_0 cutpoints)
    rfl rfl rfl

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  have hAll : BodiesVerified Captured.program Spec.specs 0 Captured.program.bodies :=
    ⟨body0_verified, True.intro⟩
  intro defId body found
  have hSub := bodiesVerified_getElem hAll defId body found
  rw [Nat.zero_add] at hSub
  exact hSub

end Proof
"#;

/// Proves a captured body with two `while` loops from its loop-header
/// invariants, and rejects one that the loop does not preserve.
#[test]
fn verifies_while_loops_from_header_invariants() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let (rust_dir, lean_dir) = (dir.path().join("rust"), dir.path().join("lean"));
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), LOOP_CRATE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "loop_aipcc_demo",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    fs::write(lean_dir.join("Proof.lean"), LOOP_PROOF).unwrap();
    let (value, output) = run_request(&tools, dir.path(), "loops-ok", &request);
    assert_untainted_receipt("loops-ok", &value, &output, "crate_verified");

    // `i` is 0 only when the first loop starts.
    let sint = ".sint .i32 (AbsVal.topInit 32)";
    assert_eq!(LOOP_PROOF.matches(sint).count(), 1);
    let not_preserved = LOOP_PROOF.replace(sint, ".sint .i32 (AbsVal.const 32 0)");
    fs::write(lean_dir.join("Proof.lean"), not_preserved).unwrap();
    let (value, output) = run_request(&tools, dir.path(), "loops-bad", &request);
    assert_eq!(output.status.code(), Some(1), "{value}");
    assert_eq!(value["status"], "proof_failed", "{value}");
}
