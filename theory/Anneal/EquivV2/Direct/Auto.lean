-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Program
public import Anneal.EquivV2.Direct.Find
public import Anneal.EquivV2.Direct.Sound

public section

/-!
# `replaces_direct` with the classes found (`Anneal.EquivV2.Direct.Auto`)
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The parts for the function `f` of `p`. -/
@[expose] noncomputable def partsFor (p : Program) (f : String) : List Part :=
  match findBody f p.bodies 0 with
  | some (i, _) => partsOf p i
  | none => []

/-- The function `f` of `p`, without references to its locals or to
constants. -/
@[expose] noncomputable def direct (p : Program) (f : String) : Program :=
  genProg p (partsFor p f)

/-- Whether some local of the original can be in memory, or refers to a
constant. -/
@[expose] noncomputable def borrows (T : List Part) : Bool :=
  T.any (fun q => q.cs.any (fun c =>
    match c with
    | .own | .con _ => true
    | .same | .ref _ | .val => false))

/-- Whether `replaces_direct_auto` can compare `f` in `old` and `g` in `new`. If
no function takes such a reference, `direct` changes nothing. -/
@[expose] noncomputable def canDirect (old : Program) (f : String)
    (new : Program) (g : String) : Bool :=
  (borrows (partsFor old f) || borrows (partsFor new g)) &&
    directReplaces old f (partsFor old f) new g (partsFor new g)

/-- `g` in `new` can replace `f` in `old`. This compares both functions after
`direct` changed them. Prove all hypotheses except `hBuild` with
`by decide +kernel`, each in a declaration of its own. -/
theorem replaces_direct_auto {old new : Program} {f g : String}
    (h : canDirect old f new g = true) (hOld : autoProgram old = true)
    (hNew : autoProgram new = true)
    (hOld' : autoProgram (direct old f) = true)
    (hNew' : autoProgram (direct new g) = true)
    (hBuild : SameBuildV2 old new)
    (hSame : autoSame (direct old f) (direct new g) 0 0 = true) :
    ReplacesV2 old f new g :=
  replaces_direct (fun ha _ => bodies_auto hOld ha _)
    (fun hb _ => bodies_auto hNew hb _) (fun ha => bodies_auto hOld' ha _)
    (fun hb => bodies_auto hNew' hb _) hBuild (bool_and_right h) hSame

end Anneal.EquivV2.Direct
