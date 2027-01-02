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
structure Body where
  arity : Nat
structure Program where
  id : BitVec 8
  target : CaptureTarget
  hasRawPtr : Bool
  main : Body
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
class RunWatch where
  watched : Bool
def unwatchedRuns : RunWatch := ⟨false⟩
def watchedRuns : RunWatch := ⟨true⟩
def kept [runs : RunWatch] (p : Program) : Prop :=
  match runs with
  | ⟨true⟩ => p.id = p.id
  | ⟨false⟩ => p.target = p.target
attribute [instance] unwatchedRuns
def keptByDefault (p : Program) : Prop := kept p
def keptOf [RunWatch] (c : CrateV2) : Prop := kept c.program
def keptBody [runs : RunWatch] (b : Body) : Prop :=
  match runs.watched with
  | true => b = b
  | false => True
structure Model where
  kept : Program → Prop
def model [RunWatch] : Model := ⟨kept⟩
def mayBreakRefsTb [tp : TargetLayoutProfile] (p : Program) : Bool :=
  p.hasRawPtr && Nat.ble 1 tp.ptrBytes
def runsOfTb [TargetLayoutProfile] (p : Program) : RunWatch :=
  match mayBreakRefsTb p with
  | false => unwatchedRuns
  | true => watchedRuns
end Trusted.MirSemantics
namespace Trusted.Framework
open Trusted.MirAst Trusted.MirSemantics
def ofRunsTb (p : Program) (claim : RunWatch → Prop) : Prop :=
  match mayBreakRefsTb p with
  | false => claim unwatchedRuns
  | true => claim watchedRuns
def wellFormedRunsTb (p : Program) (claim : RunWatch → Prop) : Prop :=
  match mayBreakRefsTb p with
  | false => claim unwatchedRuns
  | true => claim watchedRuns ∧ claim watchedRuns
def claims (p : Program) : Prop :=
  ofRunsTb p (fun runs => @kept runs p) ∧
    wellFormedRunsTb p (fun runs => @kept runs p)
end Trusted.Framework
";

/// Audit a proof of the claim about a program for `target` with the
/// specification `spec`.
fn audit(target: &str, spec: &str) -> Result<Json, Failure> {
    audit_with_proof(target, spec, "rfl")
}

/// [`audit`] with `property` as the proof of the specification's property.
fn audit_with_proof(target: &str, spec: &str, property: &str) -> Result<Json, Failure> {
    audit_program(&format!("⟨7#8, .{target}, false, ⟨0⟩⟩"), spec, property)
}

/// [`audit_with_proof`] of a claim about `program`.
fn audit_program(program: &str, spec: &str, property: &str) -> Result<Json, Failure> {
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
         def Captured.program : Trusted.MirAst.Program := {program}\n"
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
        // The property is the last part of the claim.
        let source = match source.rsplit_once("rfl") {
            Some((other_parts, end)) if role == TargetRole::Proof => {
                format!("{other_parts}{property}{end}")
            }
            _ => source.to_owned(),
        };
        let (source, expected_sha256) = fix.write_input_lean(name, &source).unwrap();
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

/// Check that the auditor rejects `spec` because of an instance that the
/// declaration `place` uses, for the reason `reason`. Since `proof` proves the
/// property of `spec`, nothing else rejects it.
fn assert_rejected(target: &str, spec: &str, proof: &str, place: &str, reason: &str) {
    let spec = format!("open Trusted.MirAst Trusted.MirSemantics\n{spec}");
    let err = audit_with_proof(target, &spec, proof).unwrap_err();
    assert_eq!(err.code, 1, "{spec}: {err}");
    assert_eq!(err.phase, "target-audit", "{spec}: {err}");
    let expected = format!(
        "specification declaration {place} describes another machine than the target of \
         Captured.program: {reason}"
    );
    assert!(err.message.contains(&expected), "{spec}: {err}");
}

/// A specification can also build an instance itself, or leave open which one
/// it means. Each of these is provable although it describes a little-endian
/// machine, or does not say which one it describes.
#[test]
fn rejects_an_instance_that_can_be_of_another_machine() {
    let specs = |property: &str| {
        format!("def Spec.specs : SpecsV2 :=\n  {{ property := fun p => {property} }}\n")
    };
    let on = |parameter: &str, body: &str, property: &str| {
        let head = format!("def Spec.on {parameter} (p : Program) : Prop :=\n  ");
        format!("{head}{body}\n{}", specs(property))
    };
    let built = "Trusted.MirSemantics.ByteOrder.mk e is not its";
    let given = "Trusted.MirSemantics.ByteOrder.mk Trusted.MirAst.TargetEndian.little is not its";
    let bound = "order is not its";
    let some_machine = "⟨Trusted.MirSemantics.littleEndian, rfl⟩";
    for (spec, proof, place, reason) in [
        // `let` or a function application gives the value.
        (
            specs("let e : TargetEndian := .little; @loads ⟨e⟩ p.id p.id"),
            "rfl",
            "Spec.specs",
            given,
        ),
        (specs("(fun e => @loads ⟨e⟩ p.id p.id) TargetEndian.little"), "rfl", "Spec.specs", given),
        // A parameter gives it, so the declaration does not know the value.
        (
            on("(e : TargetEndian)", "@loads ⟨e⟩ p.id p.id", "Spec.on .little p"),
            "rfl",
            "Spec.on",
            built,
        ),
        (
            on(
                "(t : CaptureTarget)",
                "@loads (targetByteOrder t) p.id p.id",
                "Spec.on .x86_64UnknownLinuxGnu p",
            ),
            "rfl",
            "Spec.on",
            "Trusted.MirSemantics.targetByteOrder t is not its",
        ),
        (
            format!(
                "structure Spec.Machine where\n  order : ByteOrder\n{}",
                on("(m : Spec.Machine)", "@loads m.order p.id p.id", "Spec.on ⟨littleEndian⟩ p"),
            ),
            "rfl",
            "Spec.on",
            "Spec.Machine.order m is not its",
        ),
        // The type of a parameter uses it.
        (
            format!(
                "def Spec.on (e : TargetEndian) (_ : @loads ⟨e⟩ 7#8 7#8) : Prop := True\n{}",
                specs("p.id = p.id ∧ Spec.on .little rfl"),
            ),
            "⟨rfl, trivial⟩",
            "Spec.on",
            built,
        ),
        // A quantifier binds it, or a field of an inductive predicate holds it.
        (specs("∃ order : ByteOrder, @loads order p.id p.id"), some_machine, "Spec.specs", bound),
        (
            format!(
                "inductive Spec.Some (p : Program) : Prop where\n  \
                 | mk (order : ByteOrder) (h : @loads order p.id p.id) : Spec.Some p\n{}",
                specs("Spec.Some p"),
            ),
            some_machine,
            "Spec.Some.mk",
            bound,
        ),
        // Another function passes it.
        (
            on(
                "(f : ByteOrder → BitVec 8 → BitVec 8 → Prop)",
                "∃ order, f order p.id p.id",
                "Spec.on @loads p",
            ),
            some_machine,
            "Spec.specs",
            "Trusted.MirSemantics.loads is not applied to its",
        ),
        // Lean generates no such function for a proposition, so its name does
        // not exempt this one (`noConfusionsOf`).
        (
            format!(
                "inductive Spec.P : Prop where\n  | intro : Spec.P\n\
                 def Spec.P.noConfusion (p : Program) : Prop :=\n  \
                 let e : TargetEndian := .little; @loads ⟨e⟩ p.id p.id\n{}",
                specs("Spec.P.noConfusion p"),
            ),
            "rfl",
            "Spec.P.noConfusion",
            given,
        ),
        // Lean cannot compute which one it is.
        (
            specs("@loads (Classical.choice ⟨bigEndian⟩) p.id p.id → p.id = p.id"),
            "fun _ => rfl",
            "Spec.specs",
            "Classical.choice.{1} Trusted.MirSemantics.ByteOrder",
        ),
    ] {
        assert_rejected("aarch64BeUnknownLinuxGnu", &spec, proof, place, reason);
    }
    // The layout of a target is an instance, too.
    let fits = on("(n : Nat)", "@fits ⟨n⟩ p.id", "Spec.on 8 p");
    let reason = "Trusted.MirAst.TargetLayoutProfile.mk n is not its";
    assert_rejected("armv7UnknownLinuxGnueabihf", &fits, "rfl", "Spec.on", reason);
}

/// A specification may use the machine of the target in any form, and it may
/// have definitions, structures and theorems about every machine.
#[test]
fn accepts_the_machine_of_the_target_in_every_form() {
    let spec = "\
open Trusted.MirAst Trusted.MirSemantics
structure Spec.Pair [ByteOrder] where
  first : BitVec 8
  second : BitVec 8
def Spec.Pair.equal [ByteOrder] (pair : Spec.Pair) : Prop :=
  loads pair.first pair.second
def Spec.all [ByteOrder] (x : BitVec 8) : Nat → Prop
  | 0 => loads x x
  | n + 1 => loads x x ∧ Spec.all x n
theorem Spec.loads_self (order : ByteOrder) (x : BitVec 8) : @loads order x x :=
  match order with
  | ⟨.little⟩ => rfl
  | ⟨.big⟩ => rfl
def Spec.small [tp : TargetLayoutProfile] (x : BitVec 8) : Prop :=
  match tp with
  | ⟨bytes⟩ => Nat.ble x.toNat (8 * bytes) = true
structure Spec.Rule [ByteOrder] (x : BitVec 8) : Prop where
  holds : loads x x
structure Spec.Machine where
  order : ByteOrder
def Spec.ofCrate (c : CrateV2) : Prop :=
  @loads (targetByteOrder c.program.target) c.program.id c.program.id ∧
    @fits c.program.target.layoutProfile c.program.id
def Spec.specs : SpecsV2 where
  property p :=
    @loads (targetByteOrder p.target) p.id p.id ∧
    Spec.ofCrate ⟨p, ⟨fun _ => True⟩⟩ ∧
    (letI := bigEndian; loads p.id p.id ∧ Spec.all p.id 0 ∧ Spec.Rule p.id) ∧
    (fun order => @loads order p.id p.id) bigEndian ∧
    @loads (Spec.Machine.mk bigEndian).order p.id p.id ∧
    Spec.small p.id ∧ @Spec.small ⟨8⟩ p.id
";
    let rule = "@Spec.Rule.mk Trusted.MirSemantics.bigEndian _ rfl";
    let proof = format!("⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, {rule}⟩, rfl, rfl, rfl, rfl⟩");
    let report = audit_with_proof("aarch64BeUnknownLinuxGnu", spec, &proof).unwrap();
    assert_eq!(report["replay"], true, "{report}");
}

/// The claims about a program with raw pointers are about runs that are checked
/// at their end, but Lean inserts the default, which does not check them. So a
/// specification of such a program has to name the instance that checks.
#[test]
fn a_specification_is_about_the_runs_of_the_claims() {
    let specs = |property: &str| {
        format!(
            "open Trusted.MirAst Trusted.MirSemantics Trusted.Framework\n\
             def Spec.specs : SpecsV2 :=\n  {{ property := fun p => {property} }}\n"
        )
    };
    let program = |raw: bool| format!("⟨7#8, .x86_64UnknownLinuxGnu, {raw}, ⟨0⟩⟩");
    let helper = |spec: String| {
        let helper = "def Spec.helper [RunWatch] (p : Program) : Prop := kept p\n";
        spec.replace("def Spec.specs", &format!("{helper}def Spec.specs"))
    };
    let declare = |runs: &str, spec: String| {
        spec.replace("def Spec", &format!("attribute [instance] {runs}\ndef Spec"))
    };
    let define = |definition: &str, spec: String| {
        spec.replacen("def Spec", &format!("{definition}\ndef Spec"), 1)
    };
    // The auditor looks at each of these once, and not at 2^32 uses of the
    // first.
    let mut doubled = String::from(
        "def Spec.all0 [RunWatch] (p : Program) : Prop := kept p\n\
         theorem Spec.holds0 [RunWatch] {p : Program} (h : kept p) : Spec.all0 p := h\n",
    );
    for n in 1..=32 {
        let all = format!("Spec.all{}", n - 1);
        let holds = format!("Spec.holds{}", n - 1);
        doubled += &format!(
            "def Spec.all{n} [RunWatch] (p : Program) : Prop := {all} p ∧ {all} p\n\
             theorem Spec.holds{n} [RunWatch] {{p : Program}} (h : kept p) : Spec.all{n} p :=\n  \
             ⟨{holds} h, {holds} h⟩\n"
        );
    }
    let holds_all = "(@Spec.holds32 (Trusted.MirSemantics.runsOfTb Captured.program) _ rfl)";
    let runs_of = "def Spec.runs (q : Program) : RunWatch := runsOfTb q";
    let (checked, by_default) = ("@kept watchedRuns p", "kept p");
    let of_claims = "@kept (runsOfTb p) p ∧ claims p";
    let of_program = |body: &str| {
        let law = format!("def Spec.law (q p : Program) : Prop := {body}\n");
        specs("Spec.law p p").replace("def Spec.specs", &format!("{law}def Spec.specs"))
    };
    for (raw, spec, proof) in [
        (true, specs(checked), "rfl"),
        (true, declare("watchedRuns", specs(by_default)), "rfl"),
        (true, helper(specs("@Spec.helper watchedRuns p")), "rfl"),
        (true, specs(of_claims), "⟨rfl, rfl, rfl, rfl⟩"),
        (false, specs(by_default), "rfl"),
        (false, specs("keptByDefault p"), "rfl"),
        (false, specs(of_claims), "⟨rfl, rfl, rfl⟩"),
        (true, of_program("@kept (runsOfTb q) q ∧ @kept (runsOfTb p) p"), "⟨rfl, rfl⟩"),
        (true, helper(specs("@Spec.helper (runsOfTb p) p")), "rfl"),
        (true, specs("let runs := runsOfTb p; kept (runs := runs) p"), "rfl"),
        (true, define(runs_of, specs("@kept (Spec.runs p) p")), "rfl"),
        (true, define(&doubled, specs("@Spec.all32 (runsOfTb p) p")), holds_all),
    ] {
        let report = audit_program(&program(raw), &spec, proof).unwrap();
        assert_eq!(report["replay"], true, "{raw}: {spec}: {report}");
    }

    let (unwatched, watched) =
        ("Trusted.MirSemantics.unwatchedRuns", "Trusted.MirSemantics.watchedRuns");
    let made = "def Spec.runs : RunWatch := ⟨false⟩\ndef Spec.specs";
    let in_specs = "declaration Spec.specs";
    let in_model = "dependency Trusted.MirSemantics.keptByDefault";
    let in_law = "declaration Spec.law";
    let of_other = "Trusted.MirSemantics.runsOfTb Trusted.MirAst.lp64Layout q";
    let of_same = "Trusted.MirSemantics.runsOfTb Trusted.MirAst.lp64Layout p";
    // The auditor looks at what these do with the programs that they get.
    let pair = "def Spec.on (runs : RunWatch) (x : Program × Unit) : Prop := @kept runs x.1";
    let every = "def Spec.on (runs : RunWatch) : Prop := ∀ q, @kept runs q";
    let holds = "inductive Spec.On (runs : RunWatch) (p : Program) : Prop where\n  \
                 | mk (kept : @kept runs p) : Spec.On runs p";
    // That must not depend on which one it sees first. Lean stores them in the
    // order of a hash of their names.
    let named = ["Spec.a", "Spec.b", "Spec.c", "Spec.d"].map(|name| {
        let on = format!("def {name} [RunWatch] (_ p : Program) : Prop := kept p");
        (true, define(&on, of_program(&format!("@{name} (runsOfTb q) q p"))), in_law, of_other)
    });
    for (raw, spec, place, instance) in [
        (true, specs(by_default), in_specs, unwatched),
        (true, helper(specs("Spec.helper p")), in_specs, unwatched),
        (true, specs("keptByDefault p"), in_model, unwatched),
        (true, specs("@kept Spec.runs p").replace("def Spec.specs", made), in_specs, "Spec.runs"),
        (false, specs(checked), in_specs, watched),
        (true, of_program("@kept (runsOfTb q) p"), in_law, of_other),
        (true, of_program("id (@kept (runsOfTb q)) p"), in_law, of_other),
        (true, of_program("@keptOf (runsOfTb q) ⟨p, ⟨fun _ => True⟩⟩"), in_law, of_other),
        (true, of_program("@keptBody (runsOfTb q) p.main"), in_law, of_other),
        (true, of_program("(@model (runsOfTb q)).kept p"), in_law, of_other),
        (true, define(pair, of_program("Spec.on (runsOfTb q) (p, ())")), in_law, of_other),
        (true, define(every, specs("Spec.on (runsOfTb p)")), in_specs, of_same),
        (true, define(holds, specs("Spec.On (runsOfTb p) p")), in_specs, of_same),
    ]
    .into_iter()
    .chain(named)
    {
        let proof = match spec.as_str() {
            spec if spec.contains(every) => "fun _ => rfl",
            spec if spec.contains(holds) => "⟨rfl⟩",
            _ => "rfl",
        };
        let err = audit_program(&program(raw), &spec, proof).unwrap_err();
        assert_eq!(err.code, 1, "{spec}: {err}");
        assert_eq!(err.phase, "target-audit", "{spec}: {err}");
        let expected = format!(
            "specification {place} describes other runs than the claim about Captured.program: \
             {instance} is not its Trusted.MirSemantics.RunWatch"
        );
        assert!(err.message.contains(&expected), "{spec}: {err}");
    }
}
