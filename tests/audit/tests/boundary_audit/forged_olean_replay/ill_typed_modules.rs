// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 5d: ordinary repository modules that only the Pass 1 kernel replay
//! can reject. Some hold a bad proof, others declare a name that the kernel
//! generates for another module.

use super::*;

/// `(module, modules it imports besides Init.Core, its declarations)`. The
/// declarations are a Lean term over `thm`, `chain`, `family`, and `recursor`,
/// which the forge script below defines.
const MODULES: [(&str, &[&str], &str); 10] = [
    ("Anneal.IllTypedA", &[], "#[thm `Anneal.IllTypedA.bad `False `True.intro]"),
    ("Anneal.IllTypedSlow", &[], "chain `Anneal.IllTypedSlow `Anneal.IllTypedSlow.bad `False"),
    ("Anneal.IllTypedB", &[], "#[thm `Anneal.IllTypedB.bad `False `True.intro]"),
    (
        "Anneal.UsesIllTyped",
        &["Anneal.IllTypedA"],
        "#[thm `Anneal.UsesIllTyped.bad `False `Anneal.IllTypedA.bad]",
    ),
    ("Anneal.CircularA", &[], "#[thm `Anneal.CircularA.bad `False `Anneal.CircularB.bad]"),
    (
        "Anneal.CircularB",
        &["Anneal.CircularA"],
        "#[thm `Anneal.CircularB.bad `False `Anneal.CircularA.bad]",
    ),
    ("Anneal.Family", &[], "← family `Anneal.Family.T"),
    ("Anneal.FamilyRecursor", &["Anneal.Family"], "← recursor `Anneal.Family.T"),
    (
        "Anneal.RedeclaresLater",
        &["Anneal.Family"],
        "#[thm `Anneal.Family.T.rec `Anneal.Family.T `Anneal.Family.T.mk]",
    ),
    ("Anneal.RedeclaresSlowly", &[], "chain `Anneal.RedeclaresSlowly `Anneal.Family.T.rec `True"),
];

/// Runs section 5d and returns the checker.
pub(super) fn rejects_ill_typed_modules(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    orig_arts: &BTreeMap<String, ModuleArtifacts>,
    orig_graph: &BTreeMap<String, Vec<ImportEdge>>,
) -> Checker {
    let olean = |module: &str| forged_lib.join(module.replace('.', "/") + ".olean");
    let forge_calls: String = MODULES
        .iter()
        .map(|(module, imports, constants)| {
            format!("  forge {:?} `{module} #{imports:?} ({constants})\n", olean(module))
        })
        .collect::<String>();
    let script = r#"
import Lean
open Lean

def thm (name type proof : Name) : ConstantInfo := .thmInfo {
  name, levelParams := [], type := .const type []
  value := .const proof [], all := [name] }

/-- 500 valid theorems, each of which cites the one before, and a last theorem
`last : type` that cites the end of the chain. Replaying them takes long. -/
def chain (mod last type : Name) : Array ConstantInfo :=
  let ok (i : Nat) := mod.str s!"ok{i}"
  let oks := (Array.range 500).map fun i =>
    thm (ok i) `True (if i == 0 then `True.intro else ok (i - 1))
  oks.push (thm last type (ok 499))

/-- The kernel's declarations for `inductive name : Prop | mk`. -/
def familyEnv (name : Name) : IO Kernel.Environment := do
  let mk := name.str "mk"
  let decl := .inductDecl [] 0
    [{ name, type := .sort 0, ctors := [{ name := mk, type := .const name [] }] }]
    false
  let .ok env := (← mkEmptyEnvironment).toKernelEnv.addDeclCore 0 0 decl
    (cancelTk? := none) | throw <| IO.userError "invalid inductive family"
  return env

/-- The family of `familyEnv name`, without the recursor that the kernel
generates for it. -/
def family (name : Name) : IO (Array ConstantInfo) :=
  return #[name, name.str "mk"].filterMap (← familyEnv name).find?

def recursor (name : Name) : IO (Array ConstantInfo) :=
  return #[name.str "rec"].filterMap (← familyEnv name).find?

def forge (path : String) (mod : Name) (imports : Array String)
    (constants : Array ConstantInfo) : IO Unit :=
  saveModuleData path mod {
    isModule := false
    imports := (#[`Init.Core] ++ imports.map String.toName).map ({ module := · })
    constNames := constants.map (·.name), constants
    extraConstNames := #[], entries := #[] }

def main : IO Unit := do
"#;
    run_lean_script(
        &mut checker,
        "forge-pass1-ill-typed",
        &stage.join("forge_pass1_ill_typed.lean"),
        &format!("{script}{forge_calls}"),
    );
    let edge = |module: &str| ImportEdge {
        module: module.to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    let mut audit = |included: &[&str]| {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts = orig_arts.clone();
        adm.graph = orig_graph.clone();
        let mut theory = vec!["Anneal".to_string()];
        for (module, imports, _) in MODULES.iter().filter(|m| included.contains(&m.0)) {
            let avail = BTreeMap::from([("olean", olean(module).to_string_lossy().into_owned())]);
            let arts = ModuleArtifacts::from_available(&avail, "test", String::new).unwrap();
            let edges = ["Init.Core"].iter().chain(*imports).map(|m| edge(m)).collect();
            adm.artifacts.insert(module.to_string(), arts);
            adm.graph.insert(module.to_string(), edges);
            theory.push(module.to_string());
        }
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory,
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "audit"), "{included:?}: {err}");
        assert!(err.message.contains("kernel replay failed"), "{included:?}: {err}");
        err.message
    };

    let only_b = audit(&["Anneal.IllTypedB"]);
    assert!(only_b.contains("'Anneal.IllTypedB.bad'"), "{only_b}");
    // A theorem that is well typed on its own must not make the replay accept
    // the ill-typed one that it cites.
    let with_user = audit(&["Anneal.IllTypedA", "Anneal.UsesIllTyped"]);
    assert!(with_user.contains("'Anneal.IllTypedA.bad'"), "{with_user}");
    // Two proofs that cite each other prove nothing.
    let circular = audit(&["Anneal.CircularA", "Anneal.CircularB"]);
    assert!(circular.contains("groups refer to each other"), "{circular}");
    // The kernel generates `Anneal.Family.T.rec`. Another module must not
    // declare that name again, whether its replay starts after the family was
    // accepted or, as is likely here, ends after that.
    let redeclared = "another module already declares or generates Anneal.Family.T.rec";
    let later = audit(&["Anneal.Family", "Anneal.RedeclaresLater"]);
    assert!(later.contains(redeclared), "{later}");
    let slowly = audit(&["Anneal.Family", "Anneal.RedeclaresSlowly"]);
    let kernel_error = "constant has already been declared";
    assert!(slowly.contains(redeclared) || slowly.contains(kernel_error), "{slowly}");
    // Not even the genuine recursor may come from another module.
    let split = audit(&["Anneal.Family", "Anneal.FamilyRecursor"]);
    assert!(split.contains(redeclared), "{split}");
    // Modules replay in parallel, but the first failure in module order is the
    // one reported, whether that module finishes last or first.
    let slow_first = audit(&["Anneal.IllTypedSlow", "Anneal.IllTypedB"]);
    assert!(slow_first.contains("'Anneal.IllTypedSlow.bad'"), "{slow_first}");
    let slow_last = audit(&["Anneal.IllTypedA", "Anneal.IllTypedSlow"]);
    assert!(slow_last.contains("'Anneal.IllTypedA.bad'"), "{slow_last}");
    checker
}
