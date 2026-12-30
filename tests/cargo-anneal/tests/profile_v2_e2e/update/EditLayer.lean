-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditLayerSpec
import WrapperCheck

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

variable {σ : Type} {t : Case σ} {id pc fuel : Nat}
  {x y z : σ} {s : Regs} {r : Reply σ}

variable {m : Call.Method} {l : Call.Layer} {due : Bool} {enter : σ → Prop}

-- Retain a checked return from the one child that can edit the table.
-- The depth bound and determinism in Reply.agrees make this enough for
-- the continuation at every possible return from that frame.
inductive PathWith (t : Case σ) (id : Nat) (m : Call.Method)
    (l : Call.Layer) (enter : σ → Prop)
    (reads : σ → σ → Regs → Data → Prop) : WrapperInv σ where
  | jump {pc s due x z u j y} :
    Lead t.e id pc 0 x z → step l.body pc s = some (u, .jump j) →
    t.e.tick z = .step y → t.e.depth y = t.e.depth z →
    t.visible y = t.visible x → PathWith t id m l enter reads j u due y →
    (due = false → Caller.WrapperStore.Across t.e t.view.abi l.body pc x s y u) →
    t.control (Caller.checkSwitch t.e l.body.basicBlocks pc z u) = true →
    PathWith t id m l enter reads pc s due x
  | other {pc s due x z u name xs dst j y path v edit} :
    Lead t.e id pc 0 x z →
    step l.body pc s = some (u, .invoke name xs dst j) →
    name ≠ l.target → (Machine.passive m l).call name xs = some (v, edit) →
    Incoming t.e t.view.abi z xs →
    Segment t.e t.view.service (t.e.depth z) z y path →
    t.view.abi.reg y dst = some v →
    t.visible y = t.visible x → PathWith t id m l enter reads j (resumeAt u dst v edit) due y →
    (due = false → Caller.WrapperStore.Across t.e t.view.abi l.body pc x s y
      (resumeAt u dst v edit)) →
    t.control (callback t.e id dst j z path) = true →
    PathWith t id m l enter reads pc s due x
  | child {pc s x z u xs dst j y w} {r : Reply σ} :
    Lead t.e id pc 0 x z →
    step l.body pc s = some (u, .invoke l.target xs dst j) →
    Incoming t.e t.view.abi z xs → t.e.tick z = .step y →
    t.e.depth y = t.e.depth z + 1 → Here t.e l.target 0 0 y → enter y →
    r.exits t l.target y → t.e.tick r.exit = .step w →
    t.e.depth y = t.e.depth w + 1 → t.view.abi.reg w dst = some r.data →
    t.view.abi.cell w = some r.root →
    t.visible y = t.visible x → t.visible w = t.visible r.exit →
    PathWith t id m l enter reads j (resumeAt u dst r.data (some r.root)) false w →
    Caller.WrapperStore.Destination u dst →
    t.control (Caller.parked t.e id pc dst j r.exit) = true →
    PathWith t id m l enter reads pc s true x
  | done {pc s x z u v} :
    Lead t.e id pc 0 x z → step l.body pc s = some (u, .done v) →
    ReturnsAt t.e id z → reads x z u v →
    Caller.WrapperStore.lastBlock l.body pc = true →
    PathWith t id m l enter reads pc s false x

-- Decompose a checked path once, at its actual transfer. Each wrapper
-- rule then takes its own projection using the recorded instruction.
private def AtWrapper {τ : Type} (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (live : WrapperInv σ) (enter : σ → Prop)
    (reads : σ → σ → Regs → Data → Prop) (pc : Nat) (due : Bool) (x : σ) :
    Dispatch.Block → Prop
  | some (u, .jump j) =>
    ∃ z y, Lead e id pc 0 x z ∧ e.tick z = .step y ∧ e.depth y = e.depth z ∧
      a.state y = a.state x ∧ live j u due y
  | some (u, .invoke name args dst j) =>
    (name ≠ l.target → ∀ v edit, (Machine.passive m l).call name args = some (v, edit) →
      ∃ z y path, Lead e id pc 0 x z ∧ Incoming e a.abi z args ∧
        Segment e a.service (e.depth z) z y path ∧ a.abi.reg y dst = some v ∧
        a.state y = a.state x ∧ live j (resumeAt u dst v edit) due y) ∧
    (name = l.target → due = true ∧
      ∃ z y, Lead e id pc 0 x z ∧ Incoming e a.abi z args ∧ e.tick z = .step y ∧
        e.depth y = e.depth z + 1 ∧ a.state y = a.state x ∧ Here e l.target 0 0 y ∧
        enter y ∧ Continue e a l live u dst j y)
  | some (u, .done v) =>
    due = false ∧ ∃ z, Lead e id pc 0 x z ∧ ReturnsAt e id z ∧ reads x z u v
  | _ => False

theorem wrapperUsing {τ : Type} (store : Nat → τ)
    (publish : σ × σ → List PageLog.Request)
    {reads localRead : σ → σ → Regs → Data → Prop}
    (observed : ∀ x z u v, reads x z u v → localRead x z u v) :
    WrapperRules t.e (t.viewWith store publish) id m l
      (PathWith t id m l enter reads) enter localRead := by
  have keep {a b} (eq : t.visible a = t.visible b) :
      (t.viewWith store publish).state a = (t.viewWith store publish).state b := by
    rw [t.account, t.account, eq]
  have current {pc s due x} (path : PathWith t id m l enter reads pc s due x) :
      AtWrapper t.e (t.viewWith store publish) id m l (PathWith t id m l enter reads)
        enter localRead pc due x (step l.body pc s) := by
    cases path with
    | jump block op tick depth same tail =>
      rw [op]
      exact ⟨_, _, block, tick, depth, keep same, tail⟩
    | other block op ne result args seg reg same tail =>
      rw [op]
      refine ⟨?_, fun eq => False.elim (ne eq)⟩
      intro _ v edit call
      rw [result] at call
      cases call
      exact ⟨_, _, _, block, args, seg, reg, keep same, tail⟩
    | child block op args tick depth here child exit pop back reg cell same kept tail =>
      rw [op]
      refine ⟨fun ne => False.elim (ne rfl), fun _ =>
        ⟨rfl, _, _, block, args, tick, depth, keep same, here, child, ?_⟩⟩
      intro z answer root observed
      obtain ⟨rfl, rfl, rfl⟩ := Reply.agrees exit observed
      exact ⟨_, pop, back, keep kept, reg, cell, tail⟩
    | done block op ret h =>
      rw [op]
      exact ⟨rfl, _, block, ret, observed _ _ _ _ h⟩
  constructor
  · intro pc s due x u j path acted
    have h := current path
    rw [acted] at h
    exact h
  · intro pc s due x u name xs dst j v edit path acted ne call
    have h := current path
    rw [acted] at h
    exact h.1 ne v edit call
  · intro pc s due x u xs dst j path acted
    have h := current path
    rw [acted] at h
    exact h.2 rfl
  · intro pc s due x u v path acted
    have h := current path
    rw [acted] at h
    exact h

abbrev LayerPath (t : Case σ) (id : Nat) (m : Call.Method)
    (l : Call.Layer) (enter : σ → Prop) :=
  PathWith t id m l enter fun x z u v =>
    t.view.validExit z ∧ t.view.abi.reg z 0 = some v ∧
      t.view.abi.cell z = read u slot ∧ t.visible z = t.visible x

theorem wrapperWith {τ : Type} (store : Nat → τ)
    (publish : σ × σ → List PageLog.Request) :
    Wrapper t.e (t.viewWith store publish) id m l (LayerPath t id m l enter) enter := by
  apply wrapperUsing store publish
  intro x z u v h
  obtain ⟨valid, value, root, same⟩ := h
  refine ⟨valid, ?_, value, root⟩
  rw [t.account, t.account, same]

end EditCheck

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

variable {σ : Type} {t : Case σ} {id pc fuel : Nat}
  {x y z : σ} {s : Regs} {r : Reply σ}

variable {m : Call.Method} {l : Call.Layer} {due : Bool} {enter : σ → Prop}

theorem started {e : Engine σ} (h : atStart e id x = true) : Here e id 0 0 x := by
  unfold atStart at h
  split at h
  · rename_i f frame
    split at h
    · rename_i regular
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨f, frame, regular, h.1.1, h.1.2, h.2⟩
    · cases h
  · cases h

-- The public reader only needs the path to the final block. A
-- nested call also needs its exact span to resume its caller.
def Carries (t : Case σ) (goal : σ → Prop) :=
  ∀ {x y : σ}, goal y → Span t.e t.view.service (t.e.depth x) x y →
    t.e.depth y = t.e.depth x → goal x

theorem acrossChild {goal : σ → Prop} (carry : Carries t goal) {w : σ} {a : Reply σ} {target : Nat}
    (exit : goal w) (block : Lead t.e id pc 0 x z)
    (tick : t.e.tick z = .step y) (depth : t.e.depth y = t.e.depth z + 1)
    (child : a.exits t target y) (pop : t.e.tick a.exit = .step w)
    (back : t.e.depth y = t.e.depth w + 1) : goal x := by
  have eq := Nat.succ.inj (back.symm.trans depth)
  have lt : t.e.depth z < t.e.depth y := Nat.le_of_eq depth.symm
  obtain ⟨pre, dep⟩ := block.reach t.view.service
  apply carry exit _ (eq.trans dep)
  apply Span.join pre
  rw [← dep]
  exact .cons (.tick tick) (Nat.le_of_lt lt)
    ((child.1.lower (Nat.le_of_lt lt)).join
      (.cons (.tick pop) (Nat.le_of_eq eq.symm) .nil))

theorem wrappedTo {child : σ → Option (Reply σ)}
    {accept : σ → σ → Data → Data → Option (Reply σ)}
    {reads : σ → σ → Regs → Data → Prop} {goal : σ → Prop}
    (carry : Carries t goal)
    (close : ∀ x z u v root, read u slot = some root →
      accept x z v root = some r → goal z ∧ ReturnsAt t.e id z ∧ reads x z u v)
    (run : ∀ y a, child y = some a → a.exits t l.target y ∧ enter y)
    (h : wrapTo t id accept m l child fuel pc s due x = some r) :
    goal x ∧ PathWith t id m l enter reads pc s due x := by
  induction fuel generalizing child pc s due x with
  | zero => cases h
  | succ _ ih =>
    rw [wrapTo] at h
    split at h
    · rename_i block acted
      split at h
      · rename_i tick
        split at h
        · rename_i ok
          obtain ⟨exit, rest⟩ := ih run h
          obtain ⟨ok, seen⟩ := Bool.and_eq_true _ _ |>.mp ok
          obtain ⟨ok, switch⟩ := Bool.and_eq_true _ _ |>.mp ok
          obtain ⟨d, same⟩ := Bool.and_eq_true _ _ |>.mp ok
          have depth := Nat.beq_eq.mp d
          have reached := (leading block).cross (service := t.view.service)
            (.stop (.tick (advanced tick)) depth)
          exact ⟨carry exit reached.1 reached.2,
            .jump (leading block) acted (advanced tick) depth (of_decide_eq_true same)
              rest (acrossOk seen) switch⟩
        · cases h
      · cases h
    · rename_i block acted
      split at h
      · rename_i args
        split at h
        · rename_i name
          rw [Nat.beq_eq.mp name] at acted
          split at h
          · rename_i tick
            split at h
            · rename_i ok
              simp only [Bool.and_eq_true, Nat.beq_eq] at ok
              obtain ⟨⟨ok, same⟩, dst⟩ := ok
              rw [ok.1.1]
              split at h
              · rename_i nested
                obtain ⟨childExit, inside⟩ := run _ _ nested
                split at h
                · rename_i pop
                  split at h
                  · rename_i back
                    simp only [Bool.and_eq_true, Nat.beq_eq] at back
                    obtain ⟨⟨back, kept⟩, place⟩ := back
                    obtain ⟨exit, rest⟩ := ih (child := fun _ => none)
                      (fun _ _ eq => by cases eq) h
                    exact ⟨acrossChild carry exit (leading block) (advanced tick)
                      ok.1.2 childExit (advanced pop) back.1.1,
                      .child (leading block) acted (incoming args)
                        (advanced tick) ok.1.2 (started ok.2) inside childExit
                        (advanced pop) back.1.1 (matched back.1.2)
                        (matched back.2) (of_decide_eq_true same)
                        (of_decide_eq_true kept) rest (destOk dst) place⟩
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · rename_i ne
          split at h
          · rename_i result seg
            split at h
            · rename_i reg
              obtain ⟨exit, rest⟩ := ih run h
              obtain ⟨reg, link⟩ := Bool.and_eq_true _ _ |>.mp reg
              obtain ⟨reg, seen⟩ := Bool.and_eq_true _ _ |>.mp reg
              obtain ⟨reg, same⟩ := Bool.and_eq_true _ _ |>.mp reg
              have path := Case.crossed seg
              have reached := (leading block).cross path
              exact ⟨carry exit reached.1 reached.2,
                .other (leading block) acted (fun eq => ne (Nat.beq_eq.mpr eq))
                  result (incoming args) path (matched reg) (of_decide_eq_true same)
                  rest (acrossOk seen) link⟩
            · cases h
          · cases h
      · cases h
    · rename_i block acted
      split at h
      · rename_i root
        split at h
        · rename_i last
          obtain ⟨exit, ret, localRead⟩ := close _ _ _ _ _ root h
          have reached := (leading block).reach t.view.service
          exact ⟨carry exit reached.1 reached.2,
            .done (leading block) acted ret localRead last⟩
        · cases h
      · cases h
    · cases h

theorem wrapped {child : σ → Option (Reply σ)}
    (run : ∀ y a, child y = some a → a.exits t l.target y ∧ enter y)
    (h : wrap t id m l child fuel pc s due x = some r) :
    r.exits t id x ∧ LayerPath t id m l enter pc s due x := by
  refine wrappedTo (accept := endFrame t id) (goal := r.exits t id)
    (fun h p d => Reply.before h p d) ?_ run h
  intro x z u v root cell checked
  unfold endFrame at checked
  split at checked
  · rename_i same
    obtain ⟨rfl, exit⟩ := finished checked
    refine ⟨exit, ?_⟩
    obtain ⟨_, _, ret, ok, value, header⟩ := exit
    exact ⟨ret, ok, value, header.trans cell.symm, same⟩
  · cases checked

end EditCheck
