// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which `Trusted.MirSemantics.ReplacesV2` claims of a specification the target
//! audit reports as proved.

use serde_json::json;

use super::*;

/// Only the shape of `ReplacesV2` matters here, so this model gives it a
/// trivial meaning. Its first two arguments are the machine, as in `Trusted`.
const MODEL: &str = "prelude
import Init.Data.BitVec.Basic
namespace Trusted.MirAst
structure Program where
  bodies : List Nat
  name : String
class TargetLayoutProfile where
  ptrBits : Nat
end Trusted.MirAst
namespace Trusted.MirSemantics
open Trusted.MirAst
class ByteOrder where
  isLittle : Bool
instance : ByteOrder := ⟨true⟩
instance : TargetLayoutProfile := ⟨64⟩
structure Query where
  args : List Nat
  callerMem : Nat
structure SpecsV2 where
  safety : String → Query → Prop
  property : Program → Prop
structure CrateV2 where
  program : Program
  specs : SpecsV2
def ReplacesV2 [ByteOrder] [TargetLayoutProfile] (old : Program) (_ : String)
    (new : Program) (_ : String) : Prop :=
  old.bodies = old.bodies ∧ new.bodies = new.bodies
def UnitTheoremV2 (c : CrateV2) : Prop := c.specs.property c.program
end Trusted.MirSemantics
";

fn fixture(property: &str, proof: &str) -> Fixture {
    fixture_with("", property, "", proof)
}

/// `fixture` with more declarations in the specification and in the proof.
fn fixture_with(defs: &str, property: &str, proofs: &str, proof: &str) -> Fixture {
    let mut f = Fixture::new(&format!(
        "prelude\nimport Expected\n{proofs}theorem Proof.verify : Expected.claim := {proof}\n"
    ));
    f.request.canonical_root = "Trusted.MirSemantics.UnitTheoremV2".into();
    f.set("Model", TargetRole::Model, MODEL);
    f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         def Captured.program : Trusted.MirAst.Program := ⟨[1, 2], \"crate\"⟩\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        &format!(
            "prelude\nimport Model\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             def Spec.swapped (p : Program) : Prop := ReplacesV2 p \"g\" p \"f\"\n{defs}\
             def Spec.specs : SpecsV2 := ⟨fun _ _ => True, fun p => {property}⟩\n"
        ),
    );
    f.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheoremV2\n  \
           (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n",
    );
    f
}

#[test]
fn reports_only_unconditional_claims_about_captured_functions() {
    let report = fixture(
        "ReplacesV2 p \"f\" p \"g\" ∧ Spec.swapped p ∧ \
         (let name := \"h\"; have old := p; ReplacesV2 old name p \"g\") ∧ \
         (let name := \"i\"; fun old : Program => ReplacesV2 old name p \"g\") p ∧ \
         (p.bodies = [] → ReplacesV2 p \"conditional\" p \"g\") ∧ \
         ReplacesV2 { p with name := \"edited\" } \"f\" p \"g\"",
        "⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩",
    )
    .run()
    .unwrap();
    let side = |function: &str| json!({"program": "captured", "function": function});
    assert_eq!(
        report["replacements"],
        json!([
            {"original": side("f"), "replacement": side("g")},
            {"original": side("g"), "replacement": side("f")},
            {"original": side("h"), "replacement": side("g")},
            {"original": side("i"), "replacement": side("g")},
        ])
    );

    // A specification without such claims leaves the report unchanged.
    let report = fixture("p.bodies = p.bodies", "rfl").run().unwrap();
    assert!(report.get("replacements").is_none(), "{report}");
}

#[test]
fn reports_no_claim_of_a_proof_with_sorry() {
    let mut f = fixture("ReplacesV2 p \"f\" p \"g\"", "sorry");
    f.request.allow_sorry_in_proof = true;
    let report = f.run().unwrap();
    assert_eq!(report["sorryDeclarations"], json!(["Proof.verify"]));
    assert!(report.get("replacements").is_none(), "{report}");
}

#[test]
fn rejects_a_claim_without_a_literal_function_name() {
    for property in ["ReplacesV2 p p.name p \"g\"", "let f := p.name; ReplacesV2 p f p \"g\""] {
        fixture(property, "⟨rfl, rfl⟩")
            .reject_audit("non-literal String in a function name of ReplacesV2");
    }
}

#[test]
fn rejects_a_property_with_too_many_parts() {
    // `Spec.many{n}` is a conjunction of 2^n conjuncts, which has 2^(n+1) - 1
    // parts. The property adds the claim and the `∧` before it.
    let run = |n: usize| {
        let mut defs = String::from("def Spec.many0 : Prop := True\n");
        let mut proofs = String::from("theorem Proof.many0 : Spec.many0 := trivial\n");
        for i in 1..=n {
            let j = i - 1;
            defs += &format!("def Spec.many{i} : Prop := Spec.many{j} ∧ Spec.many{j}\n");
            proofs += &format!(
                "theorem Proof.many{i} : Spec.many{i} := ⟨Proof.many{j}, Proof.many{j}⟩\n"
            );
        }
        fixture_with(
            &defs,
            &format!("Spec.many{n} ∧ ReplacesV2 p \"f\" p \"g\""),
            &proofs,
            &format!("⟨Proof.many{n}, rfl, rfl⟩"),
        )
    };
    let report = run(11).run().unwrap();
    assert_eq!(report["replacements"].as_array().unwrap().len(), 1, "{report}");
    run(12).reject_audit("specification property has more than 8192 parts");
}
