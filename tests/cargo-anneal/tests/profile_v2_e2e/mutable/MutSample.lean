-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHome

namespace MutCursor
open Spec
open Scan (Data ok absent present)

-- The optional references are used only for copying their keys. The
-- caller stores the vectors and releases both references before
-- constructing the buffer.
inductive Copy : Data → Data → List Event → Prop where
  | empty : Copy absent absent []
  | key (g : Scan.Guard) (e : Entry) :
    Copy (present (ref g)) (present (.vector e.1)) [keyBytes g e]

theorem copy_key (g : Scan.Guard) (e : Entry) :
    Run .copyKey [.tag 117 [], ref g] (.vector e.1) [] [keyBytes g e] :=
  fun _ => .event rfl (.done rfl)

theorem Sample.ran {a i allow d start l r pos log}
    (peek : Sample a i allow d start l r pos log) :
    ∃ v first last,
      Body (raw false d) (clean i.root start) [] (ok v) (clean i.root pos) first ∧
      Copy v (keyCopy (neighbor d l r)) last ∧ log = first ++ last := by
  cases peek with
  | endTree stop visit =>
    refine ⟨_, _, [], stopped .endTree visit.ran false, ?_, (List.append_nil _).symm⟩
    cases d
    · change r = [] at stop
      subst r
      exact .empty
    · change l = [] at stop
      subst l
      exact .empty
  | @row x e g log visit has fits edge =>
    rw [edge]
    refine ⟨_, _, _, read_entry has fits visit.ran false g, .key g e, ?_⟩
    rw [List.append_assoc]
    rfl

inductive Fill : Bool → Data → List Entry → List Event → Prop where
  | descending (pos : Data) : Fill true pos [] []
  | empty : Fill false absent [] []
  | copy (c : Config) (x : Scan.Focus) (page : Bytes) (xs left : List Entry) :
    Fill false (position x) left
      (accessor c x.tip.page page xs ++
        [extend x.tip.page page xs 0 x.tip.pos true [] left])

theorem Anchored.fill {a i h} (anchor : Anchored a i h) (d : Bool) :
    Fill d h.pos (h.live d []).buffer (prefixLog a h d) := by
  cases d
  · have leaf := anchor.leaf
    change Fill _ _ (h.left ++ []) _
    rw [List.append_nil]
    unfold Local at leaf
    unfold Home.pos prefixLog
    cases eq : h.focus with
    | none =>
      rw [eq] at leaf
      rw [leaf.2]
      exact .empty
    | some x => exact .copy a.cfg x h.page h.localRows h.left
  · exact .descending h.pos

end MutCursor
