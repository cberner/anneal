-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResponseSpec

namespace Direct
open Dispatch Spec TreeFlow TreeFlow.Grow PageLog PlanDelete

-- Constructor 44 is not a store primitive. It has a single
-- straight-line block copying page number, checksum and count.
theorem headerLaw (byte : Bool) :
    HeaderLaw byte (if byte then ByteProgram.program else WordProgram.program) := by
  cases byte <;> exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

-- Invert one actual step. Retain the invoked function and inputs as
-- well as its answer, even when the caller has supplied no trace.
private def Progress (c : Config) (b : List Block) (effect : Option Data)
    (es : List Event) (ds : List Data) (out root : Data) :
    Option (Regs × Transfer) → Prop
  | some (s, .jump j) | some (s, .check _ j) =>
    Execute c b effect j s es ds out root
  | some (s, .drop x j) =>
    ∃ tail, ds = x :: tail ∧ Execute c b effect j s es tail out root
  | some (s, .call id args dst j) =>
    ∃ y more, es = .call id args y :: more ∧
      Execute c b effect j (set s dst (some y)) more ds out root
  | some (s, .finish [_, reply, .word n] dst j) =>
    ∃ new more, effect = some new ∧ es = Driver.finish c reply n :: more ∧
      Execute c b effect j
        (set (set s 1000 (some new)) dst (some (success unit))) more ds out root
  | some (_, .done x r) => es = [] ∧ ds = [] ∧ out = x ∧ root = r
  | _ => False

private theorem progress {c b e i s es ds v root}
    (h : Execute c b e i s es ds v root) : Progress c b e es ds v root (step b i s) := by
  cases h with
  | jump h tail | check h _ tail =>
    rw [h]
    exact tail
  | drop h tail =>
    rw [h]
    exact ⟨_, rfl, tail⟩
  | call h tail =>
    rw [h]
    exact ⟨_, _, rfl, tail⟩
  | finish h wrote _ tail =>
    rw [h]
    exact ⟨_, _, wrote, rfl, tail⟩
  | done h =>
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem rest {byte effect target want got e f}
    (ok : Answers byte (e :: want) target (f :: got) effect) :
    Answers byte want target got effect := by
  intro id args value mem
  let ⟨write, call⟩ := ok id args value (.tail _ mem)
  refine ⟨write, ?_⟩
  cases pc : Nat.beq id Site.newRoot with
  | true => rw [pc] at call; exact call
  | false =>
    rw [pc] at call
    exact fun x h => call x (.tail _ h)

private theorem matchCall {byte effect target want got id args x y}
    (ok : Answers byte (.call id args x :: want) target
      (.call id args y :: got) effect)
    (ctors : Constructors byte (.call id args x :: want)) :
    y = x ∧ Constructors byte want := by
  have call := (ok _ _ _ (.head _)).2
  rw [Constructors] at ctors
  cases pc : Nat.beq id Site.newRoot with
  | true =>
    rw [pc] at call ctors
    exact ⟨Option.some.inj (call.symm.trans ctors.1), ctors.2⟩
  | false =>
    rw [pc] at call ctors
    exact ⟨call x (.head _), ctors⟩

-- The entry and the observed execution need not have the same event
-- list, drops, root effect or return value as premises. Stepping the
-- same code forces the same next request. Only then use its answer.
theorem Execute.observed {c b target i s es ds v r}
    (reference : Execute c b target i s es ds v r) {byte} :
    Constructors byte es →
    ∀ {effect got xs y a}, Execute c b effect i s got xs y a →
      Answers byte es target got effect →
      got = es ∧ xs = ds ∧ y = v ∧ a = r := by
  induction reference with
  | jump pc _ ih | check pc _ _ ih =>
    intro valid effect got xs y a actual ok
    have h := progress actual
    rw [pc] at h
    exact ih valid h ok
  | drop pc _ ih =>
    intro valid effect got xs y a actual ok
    have h := progress actual
    rw [pc] at h
    let ⟨_, eq, more⟩ := h
    let ⟨events, same, conclusion⟩ := ih valid more ok
    exact ⟨events, eq.trans (congrArg (List.cons _) same), conclusion⟩
  | call pc _ ih =>
    intro valid effect got xs y a actual ok
    have h := progress actual
    rw [pc] at h
    let ⟨z, tail, eq, more⟩ := h
    subst got
    let ⟨same, next⟩ := matchCall ok valid
    subst z
    let ⟨events, conclusion⟩ := ih next more (rest ok)
    exact ⟨congrArg (List.cons _) events, conclusion⟩
  | finish pc written _ _ ih =>
    intro valid effect got xs y a actual ok
    have h := progress actual
    rw [pc] at h
    let ⟨z, tail, write, eq, more⟩ := h
    subst got
    have agree := (ok _ _ _ (.head _)).1 rfl
    cases Option.some.inj (written.symm.trans (agree.symm.trans write))
    let ⟨events, conclusion⟩ := ih valid more (rest ok)
    exact ⟨congrArg (List.cons _) events, conclusion⟩
  | done pc =>
    intro _ effect got xs y a actual _
    have h := progress actual
    rw [pc] at h
    exact h

theorem Observation.matchesRun {o : Observation} {c b init publish byte es ds v root}
    (ran : o.Ran c b init) (ok : o.Accepts byte es publish)
    (body : Returns c b init publish es ds v root)
    (valid : Constructors byte es) : o.Matches es ds v root :=
  body.1.observed valid ran ok

end Direct
