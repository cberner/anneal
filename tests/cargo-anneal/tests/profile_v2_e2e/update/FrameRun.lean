-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameUnique

namespace Update.Frame
open Spec Dispatch Trusted.MirAst

variable {b : Body} {pc : Nat} {s : Regs} {v : Data} {xs : List Input}

private theorem prepend (a : Action) {k t} (rest : Determines b k t xs v)
    {p : Prop} (eq : next b pc s a = some ⟨k, t, p⟩) (ok : p) :
    Determines b pc s (a.reply.toList ++ xs) v := by
  obtain ⟨as, replies, result⟩ := rest
  refine ⟨a :: as, ?_, ?_⟩
  · rw [List.filterMap_cons, replies]
    cases a.reply <;> rfl
  intro out
  rw [Runs, eq]
  constructor
  · intro h
    obtain ⟨q, same, _, tail⟩ := h
    cases Option.some.inj same
    exact (result _).mp tail
  · exact fun h => ⟨_, rfl, ok, (result _).mpr h⟩

private theorem done {t} (eq : step b pc s = some (t, .done v)) :
    Determines b pc s [] v := by
  refine ⟨[], rfl, ?_⟩
  intro out
  rw [Runs, eq]
  constructor
  · intro h
    obtain ⟨_, same⟩ := h
    cases same
    rfl
  · intro h
    subst out
    exact ⟨_, rfl⟩

-- Remove every register trim from the proof before replay. A
-- comparison passed to a callee must realize its computed bit.
private theorem record {post stop es} (path : Dispatch.Path b post stop pc s es)
    (finish : ∀ w, post w → w = v ∧ xs = [])
    (more : ∀ i r, stop i r → Determines b i r xs v) :
    Determines b pc s (es.map Input.event ++ xs) v := by
  induction path with
  | jump h _ ih => exact prepend .advance ih (by rw [next, h]; rfl) trivial
  | check h ok _ ih => exact prepend .advance ih (by rw [next, h]; rfl) ok
  | yes h ok _ ih => exact prepend (.branch true) ih (by rw [next, h]; rfl) ok
  | no h ok _ ih => exact prepend (.branch false) ih (by rw [next, h]; rfl) ok
  | @call _ _ _ id vs _ _ w _ h _ ih =>
    exact prepend (.supply (.event (.call id vs w))) ih
      (by rw [next, h]; rfl) (And.intro rfl (Or.inl rfl))
  | @copy _ _ _ dst lo hi src _ _ _ h bounds _ ih =>
    exact prepend (.supply (.event (.copy dst lo hi src))) ih
      (by rw [next, h]; rfl) (And.intro rfl bounds)
  | @cursors _ _ _ id page _ _ src dst span _ _ u w _ h _ ih =>
    exact prepend (.supply (.event (.cursors id page src dst span u w))) ih
      (by rw [next, h]; rfl) rfl
  | @mapped _ _ _ id f arg _ _ w _ h _ ih =>
    exact prepend (.supply (.event (.call id [f, arg] w))) ih
      (by rw [next, h]; rfl) (And.intro rfl rfl)
  | @sum _ _ _ id vs _ _ n _ h _ ih =>
    exact prepend (.supply (.event (.sum id vs n))) ih
      (by rw [next, h]; rfl) (And.intro rfl rfl)
  | index h valid _ ih =>
    exact prepend .advance ih (by rw [next, h]; dsimp only [Option.bind, go]; rw [valid]; rfl) trivial
  | last h valid _ ih =>
    exact prepend .advance ih (by rw [next, h]; dsimp only [Option.bind, go]; rw [valid]; rfl) trivial
  | @windows _ _ _ id days _ _ ok _ h _ ih =>
    exact prepend (.supply (.event (.windowsAll id days ok))) ih
      (by rw [next, h]; rfl) (And.intro rfl rfl)
  | more h lt _ ih =>
    exact prepend .advance ih
      (by rw [next, h]; dsimp only [Option.bind, go]; rw [ite_eq_left lt]) trivial
  | stop h le _ ih =>
    exact prepend .advance ih
      (by rw [next, h]; dsimp only [Option.bind, go]; rw [ite_eq_right (Nat.not_lt.mpr le)]) trivial
  | trim live _ ih => exact untrim ih
  | done h endValue =>
    obtain ⟨same, empty⟩ := finish _ endValue
    subst xs
    subst v
    exact done h
  | cut h => exact more _ _ h
  | @compared _ _ _ id _ _ w _ p leading y h ok _ ih =>
    have args : Supplied (leading ++ [.test p])
        (leading ++ [.word (if y then 1 else 0)]) :=
      .inr ⟨leading, p, y, rfl, rfl, ok⟩
    exact prepend (.supply (.event (.call id
      (leading ++ [.word (if y then 1 else 0)]) w))) ih
      (by rw [next, h]; rfl) (And.intro rfl args)

theorem run {es} (path : Run b v pc s es) :
    Determines b pc s (es.map Input.event) v := by
  have result := record (xs := []) path (fun _ h => ⟨h, rfl⟩)
    (fun _ _ bad => False.elim bad)
  rw [List.append_nil] at result
  exact result

theorem forward {es stop} (path : Direct.Resume.untilCall b es stop pc s)
    (more : ∀ i r, stop i r → Determines b i r xs v) :
    Determines b pc s (es.map Input.event ++ xs) v :=
  record path (fun _ bad => False.elim bad) more

theorem External.tracker :
    External .arcServiceRef [TreeFlow.tracking] := by
  intro t os dst k read
  simp only [finish, transfer, Transfer.run, read]
  rfl

theorem External.retire {v} : External .vecPush [.token 5, v] := by
  intro t os dst k read
  simp only [finish, transfer, Transfer.run, read]
  rfl

theorem External.bytes {bs} :
    External (.vec (.fromSlice (.int .i8 false) true)) [.bytes bs] := by
  intro t os dst k read
  simp only [finish, transfer, Transfer.run, read]
  rfl

theorem primitive {op args y stop} (gap : External op args)
    (path : Direct.Resume.core b op args y stop pc s)
    (more : ∀ i r, stop i r → Determines b i r xs v) :
    Determines b pc s (.core op args y :: xs) v := by
  obtain ⟨block, t, ops, dst, k, read, st, term, inputs, rest⟩ := path
  exact prepend (.supply (.core op args y)) (more _ _ rest)
    (by rw [next, resume, read]; dsimp only [bind, Option.bind]
        rw [st]; dsimp only [bind, Option.bind]; rw [term, respond])
    (And.intro rfl (And.intro inputs gap))

theorem skip {id args stop} (path : Direct.Resume.skip b id args stop pc s)
    (more : ∀ i r, stop i r → Determines b i r xs v) :
    Determines b pc s (.skip id args :: xs) v := by
  obtain ⟨block, t, ops, dst, k, read, st, term, inputs, rest⟩ := path
  exact prepend (.supply (.skip id args)) (more _ _ rest)
    (by rw [next, resume, read]; dsimp only [bind, Option.bind]
        rw [st]; dsimp only [bind, Option.bind]; rw [term, respond])
    (And.intro rfl inputs)

theorem release {byte sibling es r}
    (path : Direct.Rise.finish byte sibling es r pc s) :
    Determines (Direct.Path.insert byte) pc s (.release sibling :: es.map Input.event)
      (TreeFlow.success r.arg) := by
  obtain ⟨block, t, ty, k, read, st, term, value, rest⟩ := path
  exact prepend (.supply (.release sibling)) (run rest)
    (by rw [next, resume, read]; dsimp only [bind, Option.bind]
        rw [st]; dsimp only [bind, Option.bind]; rw [term]; rfl)
    value

end Update.Frame
