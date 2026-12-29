-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicRunSpec
import LookupEntry

namespace Update.Public
open Spec Dispatch TreeFlow TreeFlow.Grow Trusted.MirAst

private def Next (b : Body) (a : Bindings) (es : List Event) (v : Data)
    (r q : Option Data) : Block → Prop
  | some (s, .jump j) => Walk b a j s es v r q
  | some (s, .invoke id args dst j) =>
    match a.call id args with
    | some (x, change) =>
      ∃ rest, es = .call id args x :: rest ∧
        Walk b a j (resumeAt s dst x change) rest v r q
    | none => False
  | some (s, .done x) => es = [] ∧ v = x ∧ r = s 1 ∧ q = read s slot
  | _ => False

private theorem Walk.next {b a pc s es v r q} (run : Walk b a pc s es v r q) :
    Next b a es v r q (step b pc s) := by
  cases run with
  | jump h more => rw [h]; exact more
  | call h reply more =>
    rw [h]
    dsimp only [Next]
    rw [reply]
    exact ⟨_, rfl, more⟩
  | done h => rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem Walk.unique {b a pc s es v r q} (ref : Walk b a pc s es v r q) :
    ∀ ys x u t, Walk b a pc s ys x u t → ys = es ∧ x = v ∧ u = r ∧ t = q := by
  induction ref with
  | jump h _ ih =>
    intro ys x u t run
    have more := run.next
    rw [h] at more
    exact ih _ _ _ _ more
  | call h reply _ ih =>
    intro ys x u t run
    have more := run.next
    rw [h] at more
    dsimp only [Next] at more
    rw [reply] at more
    obtain ⟨rest, eq, tail⟩ := more
    obtain ⟨same, result⟩ := ih _ _ _ _ tail
    rw [eq, same]
    exact ⟨rfl, result⟩
  | done h =>
    intro ys x u t run
    have more := run.next
    rw [h] at more
    exact more

private theorem checked {b a owner before args calls v}
    (ref : Walk b a 0 (frame owner before args) calls v (some owner)
      (some a.after)) : Checked b a owner before args calls v :=
  ⟨ref, ref.unique⟩

private theorem exitAt {b a pc s v r q t}
    (done : step b pc s = some (t, .done v)) (owner : t 1 = r)
    (root : read t slot = q) : Walk b a pc s [] v r q := by
  subst r q
  exact .done done

private theorem encodeWord {k} (key : Point.typed true k) :
    some (Data.bytes (little 8 (readNat 8 k)), (none : Option Data)) =
      some (.bytes k, none) := by
  rw [Point.roundTrip (key rfl)]

theorem controllers (fixed : Bool) (c : Config) : Controllers fixed c := by
  constructor
  · intro before after k v old key value
    constructor
    · apply checked
      cases fixed
      · exact .call rfl rfl (.jump rfl (.call rfl rfl (.jump rfl
          (.call rfl rfl (.jump rfl (.jump rfl (exitAt rfl rfl rfl)))))))
      · exact .call rfl (encodeWord key) (.jump rfl
          (.call rfl (encodeWord value) (.jump rfl
            (.call rfl rfl (.jump rfl (.jump rfl (exitAt rfl rfl rfl)))))))
    · apply checked
      cases fixed <;>
        exact .call rfl rfl (.call rfl rfl (.jump rfl
          (.call rfl rfl (.jump rfl (.jump rfl (.call rfl rfl
            (.call rfl rfl (.jump rfl (.call rfl rfl (.jump rfl
              (exitAt rfl rfl rfl)))))))))))
  · intro before after k old key
    constructor
    · apply checked
      cases fixed
      · exact .call rfl rfl (.jump rfl (.call rfl rfl (.jump rfl (exitAt rfl rfl rfl))))
      · exact .call rfl (encodeWord key) (.jump rfl
          (.call rfl rfl (.jump rfl (exitAt rfl rfl rfl))))
    · apply checked
      cases fixed <;>
        exact .call rfl rfl (.call rfl rfl
          (.jump rfl (.call rfl rfl (.call rfl rfl (exitAt rfl rfl rfl)))))

end Update.Public
