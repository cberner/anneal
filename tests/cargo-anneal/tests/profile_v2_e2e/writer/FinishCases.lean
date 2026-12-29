-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Finisher

namespace Update.Descent.Finisher
open Spec Dispatch TreeFlow TreeEdit PageLog Machine PlanDelete
open Direct.Replay (tick)

-- Keep the service stream fixed. Removing a block or moving the
-- return to an earlier block cannot yield another valid observation.
theorem Local.unique {b exit cell pcs pc step es endPC value seen}
    (h : Local b exit cell pcs pc step es)
    (other : Local b endPC value seen pc step es) :
    pcs = seen ∧ exit = endPC ∧ cell = value := by
  induction h generalizing seen with
  | jump _ ih =>
    cases other with
    | jump next =>
      obtain ⟨rfl, same⟩ := ih next
      exact ⟨rfl, same⟩
  | call _ ih =>
    cases other with
    | call next =>
      obtain ⟨rfl, same⟩ := ih next
      exact ⟨rfl, same⟩
  | check _ _ ih =>
    cases other with
    | check _ next =>
      obtain ⟨rfl, same⟩ := ih next
      exact ⟨rfl, same⟩
  | yes pos _ ih =>
    cases other with
    | yes _ next =>
      obtain ⟨rfl, same⟩ := ih next
      exact ⟨rfl, same⟩
    | no neg _ => exact False.elim (neg pos)
  | no neg _ ih =>
    cases other with
    | no _ next =>
      obtain ⟨rfl, same⟩ := ih next
      exact ⟨rfl, same⟩
    | yes pos _ => exact False.elim (neg pos)
  | done a c =>
    cases other with
    | done d f => exact ⟨rfl, a.trans d.symm, c.trans f.symm⟩

namespace Tests
variable (b : Bool) (c : Config) (old : Data)

theorem empty :
    Local b (some 67) (some absent) [0, 5, 62, 67] 0
      (tick b 0 (Finish.initial c old gone 0)) [] := by
  cases b <;> exact .jump (.jump (.jump (.done rfl rfl)))

theorem missed :
    ¬ Local b (some 67) (some absent) [0, 5, 67] 0
      (tick b 0 (Finish.initial c old gone 0)) [] := by
  intro wrong
  cases ((empty b c old).unique wrong).1

theorem early :
    ¬ Local b (some 62) (some absent) [0, 5, 62, 67] 0
      (tick b 0 (Finish.initial c old gone 0)) [] := by
  intro wrong
  cases ((empty b c old).unique wrong).2.1

-- Even if fed a different constructor response, the replay computes
-- the new header using the actual page, checksum and count.
theorem keep (q : Page) (n : Nat) (reply : Data) :
    Local b (some 67) (some (present (header q 999 n))) [0, 6, 7, 62, 67] 0
      (tick b 0 (Finish.initial c old (subtree q) n))
      [.call 44 [num q, .word 999, .word n] reply] := by
  cases b <;> exact .jump (.call (.jump (.jump (.done rfl rfl))))

theorem lost (q : Page) (n : Nat) :
    ¬ Local b (some 67) (some absent) [0, 6, 7, 62, 67] 0
      (tick b 0 (Finish.initial c old (subtree q) n))
      [.call 44 [num q, .word 999, .word n] absent] := by
  intro wrong
  cases ((keep b c old q n absent).unique wrong).2.2

theorem promote (x : Child) (n : Nat) :
    Local b (some 67) (some (present (header x.1 x.2.toNat n)))
      [0, 2, 61, 62, 67] 0
      (tick b 0 (Finish.initial c old (collapse x.1 x.2.toNat) n))
      [Direct.Publish.set x.1 x.2.toNat n] := by
  cases b <;> exact .jump (.call (.jump (.jump (.done rfl rfl))))

-- No edge may substitute empty event lists for a decode failure.
theorem undecoded {σ : Type} (fixed : Bool) (pos : σ → Nat)
    (e : Engine σ) (a : Layout σ) (z y : σ) (path : List (σ × σ))
    (xs : List Data) (dst : Nat) (edge : σ × σ)
    (inside : edge ∈ path) (bad : a.record edge = none) :
    inspect fixed pos e a z y path xs dst = none := by
  have invalid : path.all a.valid = false := by
    cases checked : path.all a.valid with
    | false => rfl
    | true =>
      have ok := List.all_eq_true.mp checked edge inside
      rw [Layout.valid, bad] at ok
      cases ok
  unfold inspect
  split
  · rfl
  · split
    · simp only [invalid, Bool.and_false, Bool.false_eq_true, ite_false]
    · rfl

variable {τ : Type} {src : Supply} {fixed : Bool} {cfg : Config}
    {db : Direct.Backend τ} {h : Payment.History τ} {xs : List Data}
    {r : Sample}

theorem wrongEntry (bad : r.initial ≠ src.before) :
    ¬ r.Valid src fixed cfg db h xs := by
  rintro ⟨_, _, _, _, _, _, same, _⟩
  exact bad same

theorem wrongCount (n : Nat) :
    ¬ r.Valid src fixed cfg db h [helper cfg, gone, .word (n + 1)] := by
  rintro ⟨_, impossible, _⟩
  cases impossible

-- A checksum larger than the representation cannot be truncated
-- into an otherwise valid child promotion.
theorem wrongSum (p : Page) :
    ¬ r.Valid src fixed cfg db h
      [helper cfg, collapse p (2 ^ 128), .word 1] := by
  rintro ⟨st, read, same, _⟩
  have converted : st = ⟨collapse p 0, 1, present (header p 0 1),
      [setRoot p 0 1]⟩ := Option.some.inj read.symm
  subst st
  have bad : (2 : Nat) ^ 128 = 0 := by
    have eq : collapse p (2 ^ 128) = collapse p 0 :=
      (List.cons.inj (List.cons.inj same).2).1
    exact Data.word.inj (List.cons.inj
      (List.cons.inj (Data.tagged.inj eq).2).2).1
  exact (by decide : (2 : Nat) ^ 128 ≠ 0) bad

end Tests
end Update.Descent.Finisher
