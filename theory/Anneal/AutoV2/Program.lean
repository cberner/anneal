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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Check
public import Anneal.AutoV2.Verify
public import Anneal.AutoV2.Infer

public section

/-!
# Safety of a whole program (`Anneal.AutoV2.Program`)

`programVerified_auto` proves `ProgramVerifiedV2` for a program whose bodies
are all in the fragment that the checker supports.

The check has one part for the program and one for each body. A body needs the
certificates of the others only to know that they exist, so the kernel does not
compute them for it. `autoProgram_each` takes a proof for every part. If each is
a declaration of its own, the kernel releases its memory after every body, while
one evaluation of `autoProgram` holds on to it until the last one.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A certificate for each body in `bs`, whose numbers start at `d`. -/
@[expose] noncomputable def allCerts (E : Env) : DefId → List Body → Certs
  | _, [] => []
  | d, b :: bs => (d, infer E b) :: allCerts E (d + 1) bs

/-- The part of the check that is about the whole program.
`programRecTysAdmittedV2` is a part of `BodyStaticAdmittedV2` that looks at the
types in all bodies. -/
@[expose] noncomputable def headOk (p : Program) : Bool :=
  Nat.beq p.pointerWidthBits 64 && Nat.beq p.mirProfileVersion 2 &&
    !p.bodies.isEmpty && Nat.blt p.entryDefId p.bodies.length &&
    bodiesHaveUniqueIdentities p.bodies && !programHasUnsafeCallV2 p &&
    programRecTysAdmittedV2 p

/-- What remains of the conjunction `b` without its last part `r`. The unifier
reads it from the definition of `b`. -/
@[expose] def before {b x : Bool} (r : Bool) (_ : b = (x && r)) : Bool := x

/-- What remains of the conjunction `b` without its second to last part `r`. -/
@[expose] def around {b x y : Bool} (r : Bool) (_ : b = (x && r && y)) : Bool :=
  x && y

/-- `BodyStaticAdmittedV2` without `programRecTysAdmittedV2`. -/
@[expose] noncomputable def admittedApart (p : Program) (b : Body) : Bool :=
  before (b := BodyStaticAdmittedV2 p b)
      (programRecTysAndVTablesAdmittedV2 p b) rfl &&
    around (b := programRecTysAndVTablesAdmittedV2 p b)
      (programRecTysAdmittedV2 p) rfl

theorem admitted_of_apart {p : Program} {b : Body}
    (hp : programRecTysAdmittedV2 p = true) (h : admittedApart p b = true) :
    BodyStaticAdmittedV2 p b = true := by
  have h2 : programRecTysAndVTablesAdmittedV2 p b = true := by
    have hR := bool_and_right h
    unfold programRecTysAndVTablesAdmittedV2
    rw [hp]
    exact (bool_and_iff _ _).mpr
      ⟨(bool_and_iff _ _).mpr ⟨bool_and_left hR, rfl⟩, bool_and_right hR⟩
  exact (bool_and_iff _ _).mpr ⟨bool_and_left h, h2⟩

/-- The part of the check that is about body `b`, whose number is `d`. -/
@[expose] noncomputable def bodyOk (p : Program) (d : DefId) (b : Body) :
    Bool :=
  admittedApart p b && entryOk b &&
    acceptBody (envOf p) (allCerts (envOf p) 0 p.bodies) d (infer (envOf p) b)

/-- `bodyOk` for each body in `bs`, whose numbers start at `d`. -/
@[expose] noncomputable def bodiesOk (p : Program) : DefId → List Body → Bool
  | _, [] => true
  | d, b :: bs => bodyOk p d b && bodiesOk p (d + 1) bs

/-- Everything that `programVerified_auto` needs to know about `p`. -/
@[expose] noncomputable def autoProgram (p : Program) : Bool :=
  headOk p && bodiesOk p 0 p.bodies

/-- `bodiesOk`, with a proof for each body. -/
inductive EachOk (p : Program) : DefId → List Body → Prop
  | nil {d : DefId} : EachOk p d []
  | cons {d : DefId} {b : Body} {bs : List Body} (h : bodyOk p d b = true)
    (hs : EachOk p (d + 1) bs) : EachOk p d (b :: bs)

theorem EachOk.bodies {p : Program} {d : DefId} {bs : List Body}
    (h : EachOk p d bs) : bodiesOk p d bs = true := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    unfold bodiesOk
    rw [h, ih]
    rfl

/-- `autoProgram` from a proof for each part. This proof script works for any
number of bodies:
```lean
autoProgram_each (by decide +kernel)
  (by repeat (first | exact .nil | refine .cons (by decide +kernel) ?_))
``` -/
theorem autoProgram_each {p : Program} (h : headOk p = true)
    (hs : EachOk p 0 p.bodies) : autoProgram p = true := by
  unfold autoProgram
  rw [h, hs.bodies]
  rfl

theorem bodiesOk_get {p : Program} : ∀ {d : DefId} {bs : List Body},
    bodiesOk p d bs = true → ∀ (k : Nat) (b : Body),
      Trusted.MirSemantics.getElem? bs k = some b → bodyOk p (d + k) b = true
  | _, [], _, _, _, hGet => by injection hGet
  | _, _ :: _, h, 0, _, hGet => by
    injection hGet with hEq
    subst hEq
    exact bool_and_left h
  | d, _ :: _, h, k + 1, b, hGet => by
    rw [show d + (k + 1) = d + 1 + k from by
      rw [Nat.add_assoc, Nat.add_comm 1 k]]
    exact bodiesOk_get (bool_and_right h) k b hGet

theorem allCerts_all {p : Program} {S : Certs}
    (hS : S = allCerts (envOf p) 0 p.bodies) :
    ∀ {d : DefId} {bs : List Body}, bodiesOk p d bs = true →
      (allCerts (envOf p) d bs).all
        (fun q => acceptBody (envOf p) S q.1 q.2) = true
  | _, [], _ => rfl
  | d, b :: bs, h => by
    have h1 := bool_and_right (bool_and_left h)
    have h2 := allCerts_all hS (bool_and_right h)
    change (acceptBody (envOf p) S d (infer (envOf p) b) &&
      (allCerts (envOf p) (d + 1) bs).all
        (fun q => acceptBody (envOf p) S q.1 q.2)) = true
    rw [h2, hS, h1]
    rfl

theorem allCerts_some {E : Env} : ∀ {d : DefId} {bs : List Body} (k : Nat)
    (b : Body), Trusted.MirSemantics.getElem? bs k = some b →
      (certOf (allCerts E d bs) (d + k)).isSome = true
  | _, [], _, _, hGet => by injection hGet
  | d, b :: bs, k, _, hGet => by
    change (if Nat.beq d (d + k) then some (infer E b)
      else certOf (allCerts E (d + 1) bs) (d + k)).isSome = true
    cases k with
    | zero =>
      rw [Nat.add_zero, nat_beq_refl]
      rfl
    | succ k =>
      cases Nat.beq d (d + (k + 1)) with
      | true => rfl
      | false =>
        rw [show d + (k + 1) = d + 1 + k from by
          rw [Nat.add_assoc, Nat.add_comm 1 k]]
        exact allCerts_some k _ hGet

/-- Every body of `p` is safe for every valid argument. -/
theorem bodies_auto {p : Program} (h : autoProgram p = true) {d : DefId}
    {body : Body} (hGet : Trusted.MirSemantics.getElem? p.bodies d = some body)
    (pre : Query → Prop) : BodyVerifiedV2 p d body pre := by
  have hAll := bool_and_right h
  have hB := bodiesOk_get hAll d body hGet
  have hC := allCerts_some (E := envOf p) (d := 0) d body hGet
  rw [Nat.zero_add] at hB hC
  have h1 := bool_and_left hB
  exact bodyVerified_of_accept hGet
    (admitted_of_apart (bool_and_right (bool_and_left h)) (bool_and_left h1))
    hC (bool_and_right h1) (allCerts_all rfl hAll)

/-- A program is verified if every body is safe for every valid argument. Prove
the hypothesis `h` with `by decide +kernel`. -/
theorem programVerified_auto {p : Program} {specs : SpecsV2}
    (h : autoProgram p = true) (hProperty : specs.property p) :
    ProgramVerifiedV2 p specs := by
  have hAll := fun (d : DefId) (body : Body)
    (hGet : Trusted.MirSemantics.getElem? p.bodies d = some body) =>
      bodies_auto h hGet (specs.safety body.identity)
  have h6 := bool_and_left (bool_and_left h)
  have hUnsafe := bool_not_true_eq_false (bool_and_right h6)
  have h5 := bool_and_left h6
  have h4 := bool_and_left h5
  have h3 := bool_and_left h4
  have h2 := bool_and_left h3
  refine ⟨bool_and_left h2, bool_and_right h2, bool_and_right h3,
    bool_and_right h4, bool_and_right h5, ?_, hProperty⟩
  intro d body hGet
  unfold BodyVerifiedWithCallSafetyV2
  rw [hUnsafe]
  exact hAll d body hGet

end Anneal.AutoV2
