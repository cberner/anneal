-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.SafeTwin.V2

public section

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-!
# Comparing two Profile v2 entries

Use `EquivalentBodiesV2` to compare two functions in one capture. At a
single query, either prove a relational postcondition directly with
`EquivalentAtV2.of_relational_exec`, or apply `EquivalentAtV2.of_spec` to
two proofs of the same deterministic specification.

These are additional properties of the modeled executions. The crate or
unit theorem still has to discharge all call-site safety obligations.
-/

/-- The total guarantee from `wellFormed_and_spec_of_execV2_base`. The
witness keeps postconditions usable even without a determinism assumption. -/
@[expose] def TotalPostV2 (p : Program) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
    ∃ t, BehaviorV2 p q t ∧ post t

theorem TotalPostV2.mono {p : Program} {q : Query}
    {post next : TerminalOut → Prop} (h : TotalPostV2 p q post)
    (weaken : ∀ t, post t → next t) : TotalPostV2 p q next := by
  let ⟨t, ht, hp⟩ := h.2.2
  exact ⟨⟨h.1.1, fun u hu => weaken u (h.1.2 u hu)⟩, h.2.1, t, ht, weaken t hp⟩

/-- Initialization succeeds, all prefixes are fault-free, every terminal
behavior is this normal return, and at least one such behavior exists.
Divergence is excluded independently of the witness. -/
@[expose] def ReturnsExactlyV2 (p : Program) (q : Query) (out : Out) : Prop :=
  SatisfiesPostV2 p q (fun t => t = .returned out) ∧ ¬ DivergesV2 p q ∧
    BehaviorV2 p q (.returned out)

theorem ReturnsExactlyV2.of_exec {p : Program} {q : Query} {out : Out}
    {fuel : Nat} (h : execProgV2 p fuel q (fun t => t = .returned out)) :
    ReturnsExactlyV2 p q out := by
  have r := spec_and_behaviorV2_of_exec_eq h
  exact ⟨r.2.2.2 _ rfl, r.2.2.1, r.2.1⟩

/-- Equality of `Out` includes the complete caller memory after return.
This observes writes even for two functions returning `()`. -/
@[expose] def SameReturnV2 (t u : TerminalOut) : Prop :=
  ∃ out, t = .returned out ∧ u = .returned out

/-- Both invocations must produce the same unique normal result. -/
@[expose] def EquivalentAtV2 (left right : Program) (q : Query) : Prop :=
  ∃ out, ReturnsExactlyV2 left q out ∧ ReturnsExactlyV2 right q out

theorem EquivalentAtV2.same_return {left right : Program} {q : Query}
    (h : EquivalentAtV2 left right q) {t u : TerminalOut}
    (hl : BehaviorV2 left q t) (hr : BehaviorV2 right q u) :
    SameReturnV2 t u := by
  let ⟨out, l, r⟩ := h
  exact ⟨out, l.1.2 _ hl, r.1.2 _ hr⟩

/-- Compare every left behavior with every right behavior. The two sides
may take different numbers of steps and make different internal choices. -/
theorem EquivalentAtV2.of_relational {left right : Program} {q : Query}
    (h : TotalPostV2 left q (fun t => TotalPostV2 right q (SameReturnV2 t))) :
    EquivalentAtV2 left right q := by
  let ⟨t, ht, r⟩ := h.2.2
  let ⟨u, hu, out, et, eu⟩ := r.2.2
  subst t
  subst u
  refine ⟨out, ⟨⟨h.1.1, ?_⟩, h.2.1, ht⟩, ⟨⟨r.1.1, ?_⟩, r.2.1, hu⟩⟩
  · intro a ha
    let ⟨_, ea, eb⟩ := (h.1.2 a ha).1.2 _ hu
    exact ea.trans eb.symm
  · intro b hb
    let ⟨_, ea, eb⟩ := r.1.2 b hb
    exact eb.trans ea.symm

theorem EquivalentAtV2.of_relational_exec {left right : Program} {q : Query}
    {m n : Nat}
    (h : execProgV2 left m q (fun t => execProgV2 right n q (SameReturnV2 t))) :
    EquivalentAtV2 left right q := by
  have l : TotalPostV2 left q (fun t => execProgV2 right n q (SameReturnV2 t)) :=
    wellFormed_and_spec_of_execV2_base _ _ _ _ h
  exact of_relational (l.mono fun _ r =>
    wellFormed_and_spec_of_execV2_base _ _ _ _ r)

/-- A common specification has to determine a normal result, including
the memory. A shared bound on the return values would be insufficient. -/
theorem EquivalentAtV2.of_spec {left right : Program} {q : Query}
    {post : TerminalOut → Prop}
    (det : ∀ t u, post t → post u → SameReturnV2 t u)
    (l : TotalPostV2 left q post) (r : TotalPostV2 right q post) :
    EquivalentAtV2 left right q :=
  of_relational (l.mono fun t ht => r.mono fun u hu => det t u ht hu)

/-- Fix the two captured functions and the target features available to
the caller. Checking both requirements handles an optimized reference
implementation as well as a baseline scalar one. -/
structure AdmittedPairV2 (p : Program) (available : X86Requirement)
    (left right : DefId) (l r : Body) : Prop where
  leftBody : Trusted.MirSemantics.getElem? p.bodies left = some l
  rightBody : Trusted.MirSemantics.getElem? p.bodies right = some r
  distinct : left ≠ right
  leftAdmitted : BodyStaticAdmittedV2 p l = true
  rightAdmitted : BodyStaticAdmittedV2 p r = true
  leftTarget : coversX86 available l.targetFeature = true
  rightTarget : coversX86 available r.targetFeature = true
  args : (l.locals.drop 1).take l.argumentCount =
    (r.locals.drop 1).take r.argumentCount
  result : Trusted.MirSemantics.getElem? l.locals 0 =
    Trusted.MirSemantics.getElem? r.locals 0
  vtables : l.vtables = r.vtables

/-- Quantifying over the reference entry covers every valid input to
either entry. -/
theorem AdmittedPairV2.valid_iff {p : Program} {available : X86Requirement}
    {left right : DefId} {l r : Body}
    (pair : AdmittedPairV2 p available left right l r) (q : Query) :
    ValidEntryArgsV2 l q ↔ ValidEntryArgsV2 r q := by
  unfold ValidEntryArgsV2
  rw [pair.args, pair.vtables]

/-- Compare all valid arguments and caller memories satisfying an explicit
common precondition. A witness rules out empty domains and invalid signatures.
The same query, including its initial memory, goes to both entries. -/
@[expose] def EquivalentOnV2 (p : Program) (available : X86Requirement)
    (left right : DefId) (domain : Query → Prop) : Prop :=
  ∃ l r, AdmittedPairV2 p available left right l r ∧
    (∃ q, ValidEntryArgsV2 r q ∧ domain q) ∧
    ∀ q, ValidEntryArgsV2 r q → domain q →
      EquivalentAtV2 (entryProgForBody p left) (entryProgForBody p right) q

/-- Require the comparison on every consistent setting of the two runtime
detectors considered by the Profile v2 claim. The direct entry requirement
`available` is independent of the answers to detectors in the bodies. -/
@[expose] def EquivalentBodiesV2 (p : Program) (available : X86Requirement)
    (left right : DefId) (domain : Query → Prop := fun _ => True) : Prop :=
  everyX86Machine p (fun m => EquivalentOnV2 m available left right domain)

theorem EquivalentBodiesV2.base {p : Program} {available : X86Requirement}
    {left right : DefId} {domain : Query → Prop}
    (h : EquivalentBodiesV2 p available left right domain) :
    EquivalentOnV2 p available left right domain := by
  unfold EquivalentBodiesV2 everyX86Machine at h
  cases hd : usesX86Detection p with
  | false => rw [hd] at h; exact h
  | true => rw [hd] at h; exact h.1

theorem EquivalentOnV2.atQuery {p : Program} {available : X86Requirement}
    {left right : DefId} {domain : Query → Prop}
    (h : EquivalentOnV2 p available left right domain) {r : Body} {q : Query}
    (hr : Trusted.MirSemantics.getElem? p.bodies right = some r)
    (hv : ValidEntryArgsV2 r q) (hd : domain q) :
    EquivalentAtV2 (entryProgForBody p left) (entryProgForBody p right) q := by
  let ⟨_, _, pair, _, run⟩ := h
  cases Option.some.inj (pair.rightBody.symm.trans hr)
  exact run q hv hd

/-- The exact result also supports SafeTwin's postcondition transfer rules.
The reference entry is on the right of the comparison. -/
theorem EquivalentAtV2.safeTwin {left right : Program} {q : Query}
    (h : EquivalentAtV2 left right q) :
    SafeTwin.SafeTwinV2QueryEquiv right left q q Eq := by
  let ⟨out, l, r⟩ := h
  exact ⟨r.1.1, l.1.1,
    fun t ht => ⟨.returned out, r.2.2, (l.1.2 t ht).symm⟩,
    fun u hu => ⟨.returned out, l.2.2, r.1.2 u hu⟩,
    ⟨fun hd => False.elim (l.2.1 hd), fun hd => False.elim (r.2.1 hd)⟩⟩

/-- Both entries run with exactly the same arguments and memory, so the
identity adapter covers the reference domain. -/
theorem EquivalentOnV2.safeTwin {p : Program} {available : X86Requirement}
    {left right : DefId} {domain : Query → Prop} {l r : Body}
    (h : EquivalentOnV2 p available left right domain)
    (pair : AdmittedPairV2 p available left right l r) :
    SafeTwin.TotalSafeTwinV2BodyEquiv p right r p left l
      (SafeTwin.InputAdapter.id Query) domain Eq := by
  refine ⟨pair.rightBody, pair.rightAdmitted, pair.leftBody, pair.leftAdmitted,
    fun q hv _ => ⟨trivial, q, rfl, (pair.valid_iff q).mpr hv⟩, ?_⟩
  intro q q' hv _ hd he
  change q = q' at he
  subst q'
  exact (h.atQuery pair.rightBody hv hd).safeTwin

end Anneal.MirWp

end
