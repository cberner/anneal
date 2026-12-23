// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `verifySpecMachine` in `TrustedBoundary/SpecLint.lean`: a specification must
//! describe the machine on which the claim runs the program.

use anneal_audit::{Failure, TargetAuditRequest, TargetBindings, TargetModule, TargetRole};
use anneal_testkit::{LeanAuditFixture, OleanCachePolicy};

use super::*;

/// A model of a program, its target, the machine of the semantics, and a claim
/// that runs the program on the machine of its target.
const MODEL: &str = "\
prelude
import Init.Data.BitVec.Basic
namespace Trusted.MirAst
inductive TargetEndian where
  | little
  | big
inductive CaptureTarget where
  | x86_64UnknownLinuxGnu
  | aarch64BeUnknownLinuxGnu
  | armv7UnknownLinuxGnueabihf
structure Program where
  id : BitVec 8
  target : CaptureTarget
class TargetLayoutProfile where
  ptrBytes : Nat
def lp64Layout : TargetLayoutProfile := ⟨8⟩
def arm32Layout : TargetLayoutProfile := ⟨4⟩
def CaptureTarget.layoutProfile : CaptureTarget → TargetLayoutProfile
  | .x86_64UnknownLinuxGnu => lp64Layout
  | .aarch64BeUnknownLinuxGnu => lp64Layout
  | .armv7UnknownLinuxGnueabihf => arm32Layout
end Trusted.MirAst
namespace Trusted.MirSemantics
open Trusted.MirAst
class ByteOrder where
  endian : TargetEndian
def littleEndian : ByteOrder := ⟨.little⟩
def bigEndian : ByteOrder := ⟨.big⟩
def targetByteOrder : CaptureTarget → ByteOrder
  | .x86_64UnknownLinuxGnu => littleEndian
  | .aarch64BeUnknownLinuxGnu => bigEndian
  | .armv7UnknownLinuxGnueabihf => littleEndian
def loads [order : ByteOrder] (p q : BitVec 8) : Prop :=
  match order.endian with
  | .little => p = q
  | .big => q = p
def fits [tp : TargetLayoutProfile] (x : BitVec 8) : Prop :=
  match tp with
  | ⟨bytes⟩ => Nat.ble x.toNat (8 * bytes) = true
structure SpecsV2 where
  property : Program → Prop
structure CrateV2 where
  program : Program
  specs : SpecsV2
def UnitTheoremV2 (c : CrateV2) : Prop :=
  c.program.id.toNat = 7 ∧
    @loads (targetByteOrder c.program.target) c.program.id c.program.id ∧
    @fits c.program.target.layoutProfile c.program.id ∧
    c.specs.property c.program
attribute [instance] littleEndian
attribute [instance] lp64Layout
def loadsOnDefaultMachine (p : Program) : Prop := loads p.id p.id
end Trusted.MirSemantics
";

/// Audit a proof of the claim about a program for `target` with the
/// specification `spec`.
fn audit(target: &str, spec: &str) -> Result<Json, Failure> {
    let fix = LeanAuditFixture::with_cache_policy(
        &repo_root(),
        "anneal-boundary-spec-machine-",
        None,
        true,
        OleanCachePolicy::Shared,
    )
    .unwrap();
    let captured = format!(
        "prelude\nimport Model\n\
         def Captured.program : Trusted.MirAst.Program := ⟨7#8, .{target}⟩\n"
    );
    let spec = format!("prelude\nimport Model\n{spec}");
    let modules = [
        ("Model", TargetRole::Model, MODEL),
        ("Captured", TargetRole::Capture, &captured),
        ("Spec", TargetRole::Specification, &spec),
        (
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop := Trusted.MirSemantics.UnitTheoremV2 \
             (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n",
        ),
        (
            "Proof",
            TargetRole::Proof,
            "prelude\nimport Expected\n\
             theorem Proof.verify : Expected.claim :=\n  \
             And.intro rfl (And.intro rfl (And.intro rfl rfl))\n",
        ),
    ]
    .map(|(name, role, source)| {
        let (source, expected_sha256) = fix.write_input_lean(name, source).unwrap();
        TargetModule { module: name.into(), source, expected_sha256, role }
    });
    let h = sha256_bytes(b"boundary-specification-machine");
    let request = TargetAuditRequest {
        modules: modules.into(),
        theorem_module: "Proof".into(),
        theorem_name: "Proof.verify".into(),
        expected_module: "Expected".into(),
        expected_declaration: "Expected.claim".into(),
        canonical_root: "Trusted.MirSemantics.UnitTheoremV2".into(),
        subject_declaration: "Captured.program".into(),
        specification_declaration: "Spec.specs".into(),
        allow_sorry_in_proof: false,
        bindings: TargetBindings {
            request_sha256: h.clone(),
            capture_sha256: h.clone(),
            model_manifest_sha256: h.clone(),
            specification_manifest_sha256: h,
        },
    };
    let mut checker = Checker::new_with_env(fix.root(), None, fix.checker_env().unwrap()).unwrap();
    checker.set_use_olean_cache(true);
    if let Some(prebuilt) = anneal_testkit::default_prebuilt_dir() {
        checker.set_prebuilt_olean_dir(Some(prebuilt));
    }
    // Without the pinned toolchain, `run_target` may use the comparator alone,
    // which has no specification lints.
    checker.run_target(&request)?;
    checker.inspect(InspectorRequest::TargetAudit { request })
}

/// Lean inserts the machine in scope wherever a specification uses the
/// semantics. One for a big-endian target that does not declare it first would
/// describe the default little-endian machine, although the claim runs the
/// program on the other one. In the same way, one for `armv7` would describe
/// 64-bit pointers.
#[test]
fn rejects_a_specification_of_another_machine() {
    let helper = "def Spec.helper (p : Trusted.MirAst.Program) : Prop :=\n  \
                  Trusted.MirSemantics.loads p.id p.id\n";
    let for_any_machine = helper.replace("helper (p", "helper [Trusted.MirSemantics.ByteOrder] (p");
    let declare = "attribute [instance] Trusted.MirSemantics.bigEndian\n";
    let specs = "def Spec.specs : Trusted.MirSemantics.SpecsV2 := { property := Spec.helper }\n";
    // One definition of the model names the machine of the program's target.
    // The other is fixed to the default machine.
    let of_target = specs.replace(
        "Spec.helper",
        "fun p => @Trusted.MirSemantics.loads \
         (Trusted.MirSemantics.targetByteOrder p.target) p.id p.id",
    );
    let of_default = specs.replace("Spec.helper", "Trusted.MirSemantics.loadsOnDefaultMachine");

    let narrow = "attribute [instance] Trusted.MirAst.arm32Layout\n";
    let fits = "def Spec.specs : Trusted.MirSemantics.SpecsV2 :=\n  \
                { property := fun p => Trusted.MirSemantics.fits p.id }\n";

    let (x86, be) = ("x86_64UnknownLinuxGnu", "aarch64BeUnknownLinuxGnu");
    let armv7 = "armv7UnknownLinuxGnueabihf";
    for (target, spec) in [
        (x86, format!("{helper}{specs}")),
        (be, format!("{declare}{helper}{specs}")),
        (be, format!("{for_any_machine}{declare}{specs}")),
        (be, of_target),
        (x86, of_default.clone()),
        (x86, fits.to_owned()),
        (armv7, format!("{narrow}{fits}")),
    ] {
        let report = audit(target, &spec).unwrap();
        assert_eq!(report["replay"], true, "{target}: {spec}: {report}");
    }

    let order = "Trusted.MirSemantics.ByteOrder";
    let little = "Trusted.MirSemantics.littleEndian";
    let big = "Trusted.MirSemantics.bigEndian";
    let layout = "Trusted.MirAst.TargetLayoutProfile";
    let lp64 = "Trusted.MirAst.lp64Layout";
    let arm32 = "Trusted.MirAst.arm32Layout";
    let (in_helper, in_specs) = ("declaration Spec.helper", "declaration Spec.specs");
    let in_model = "dependency Trusted.MirSemantics.loadsOnDefaultMachine";
    for (target, spec, place, instance, class) in [
        (be, format!("{helper}{specs}"), in_helper, little, order),
        (be, format!("{helper}{declare}{specs}"), in_helper, little, order),
        (be, format!("{for_any_machine}{specs}"), in_specs, little, order),
        (x86, format!("{declare}{helper}{specs}"), in_helper, big, order),
        (be, format!("{declare}{of_default}"), in_model, little, order),
        (armv7, fits.to_owned(), in_specs, lp64, layout),
        (x86, format!("{narrow}{fits}"), in_specs, arm32, layout),
    ] {
        let err = audit(target, &spec).unwrap_err();
        assert_eq!(err.code, 1, "{spec}: {err}");
        assert_eq!(err.phase, "target-audit", "{spec}: {err}");
        let expected = format!(
            "specification {place} describes another machine than the target of \
             Captured.program: {instance} is not its {class}"
        );
        assert!(err.message.contains(&expected), "{spec}: {err}");
    }
}
