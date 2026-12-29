-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicationsSpec

namespace Update.Machine.Publications
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog Caller

variable {σ τ : Type}

-- The final return and root finisher are different observations.
-- Keep the instruction that can return and exclude an ordinary call
-- to the distinguished site in the same case split.
private def regular (op : Option Direct.End) : Option (Regs × Direct.Transfer) → Prop
  | some (_, .call i _ _ _) => Nat.beq i Site.finish = false
  | some (_, .done ..) => op = some .return_
  | _ => True

-- Ordinary callbacks expose their site number immediately. Check
-- the shapes of the remaining core arguments separately to avoid
-- expanding the full match on targets and arguments in the proof.
private theorem dispatch {op} (s : Regs) (dst next : Nat) (f : Direct.Target)
    (xs : List Data) : regular op (Direct.call s dst next f xs) := by
  cases f <;> try exact True.intro
  all_goals try rfl
  all_goals
    rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
    cases v <;> try exact True.intro
    try cases more <;> exact True.intro
  all_goals try
    rename_i i args
    rcases i with _ | _ | i <;>
      rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> cases more <;> exact True.intro
  -- The tracking call recognizes just token 6.
  rename_i n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> cases more <;> exact True.intro

-- The finish event only comes from the dedicated root-writing
-- transfer. An ordinary call cannot publish in its place.
private theorem terminal (s : Regs) (op : Direct.End) :
    regular (some op) (Direct.exit s op) := by
  cases op with
  | dead | jump _ => exact True.intro
  | switch x arms other =>
    dsimp only [Direct.exit]
    cases Direct.argument s x with
    | none => exact True.intro
    | some value => cases value <;> exact True.intro
  | check x expected next =>
    dsimp only [Direct.exit]
    cases Direct.argument s x with
    | none => exact True.intro
    | some value => cases value <;> exact True.intro
  | drop p next =>
    dsimp only [Direct.exit]
    cases Direct.load s p <;> exact True.intro
  | call f xs dst next =>
    dsimp only [Direct.exit]
    cases Direct.args s xs with
    | none => exact True.intro
    | some values => exact dispatch _ _ _ _ values
  | return_ =>
    dsimp only [Direct.exit]
    cases s 0 <;> cases s 1000 <;> first | exact True.intro | rfl

private theorem checked (code : List Direct.Block) (pc : Nat) (s : Regs) :
    regular (code[pc]?.map Direct.Block.exit) (Direct.step code pc s) := by
  unfold Direct.step
  cases code[pc]? with
  | none => exact True.intro
  | some block =>
    dsimp only [bind, Option.bind]
    cases Direct.instructions s block.code with
    | none => exact True.intro
    | some regs => exact terminal regs block.exit

theorem site {pc name dst next : Nat} {s t : Regs} {code : List Direct.Block}
    {xs : List Data}
    (h : Direct.step code pc s = some (t, .call name xs dst next)) :
    Nat.beq name Site.finish = false := by
  have ok := checked code pc s
  rw [h] at ok
  exact ok

theorem returns {pc : Nat} {s t : Regs} {code : List Direct.Block} {v root}
    (h : Direct.step code pc s = some (t, .done v root)) :
    code[pc]?.map Direct.Block.exit = some .return_ := by
  have ok := checked code pc s
  rw [h] at ok
  exact ok

end Update.Machine.Publications
