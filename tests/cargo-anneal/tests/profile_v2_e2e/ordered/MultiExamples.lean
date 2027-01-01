-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiReads
import MemberExamples

namespace Ordered.Multimap.Examples
open Spec TableProgress.Multi Ordered.MemberExamples.Repeated
open Tree.Sample (cfg)

-- The two keys in each real outer page share the same inline bytes.
-- Removing one must neither remove the other nor count it twice.
def seven (f : Bool) : Bytes := if f then little 8 7 else [7]
def decode (f : Bool) : Decode := fun _ => [(seven f, [])]

def Example {f} (i : Image f none) (v : Config) (cmp : Compare) :=
  let d := decode f
  let xs := contentsOf i
  let k := (row f 1).1
  let x := seven f
  total d xs = 2 ∧ hit (group d xs k) x = true ∧
  PairEdit i.cfg v i.cmp cmp d d xs k x (raw f) true false ∧
  PairEdit i.cfg v i.cmp cmp d d xs k x (raw f) false false ∧
  Removed i v d d k ∧ total d (edit i.cmp k none xs) = 1 ∧
  Ranges i d (.excluded k) .unbounded ∧
  i.rows (.excluded k) .unbounded = [row f 2]

private theorem sample {f} (checked : Law) (i : Image f none) (v : Config) (cmp : Compare)
    (keys : KeyOrder v cmp) (valid : Valid i.cfg v (decode f) (contentsOf i))
    (legal : Scan.Legal i.cfg (.excluded (row f 1).1))
    (two : total (decode f) (contentsOf i) = 2)
    (one : group (decode f) (contentsOf i) (row f 1).1 = [(seven f, [])])
    (rest : i.rows (.excluded (row f 1).1) .unbounded = [row f 2]) : Example i v cmp := by
  have frame : Frame (decode f) (decode f) (contentsOf i) (row f 1).1 := fun _ _ _ => rfl
  have taken := checked.removed f i v _ _ _ valid frame
  have unit : ∀ b, lookup (seven f) (group (decode f) (contentsOf i) (row f 1).1) = some b →
      b = [] := by
    rw [one, lookup, ite_eq_left rfl]; exact fun _ h => (Option.some.inj h).symm
  have sorted := groupOrder i.order valid (row f 1).1
  refine ⟨two, ?_, checked.edits.pair _ _ _ _ _ _ _ _ _ _ _ _ i.order keys valid frame unit ?_,
    checked.edits.pair _ _ _ _ _ _ _ _ _ _ _ _ i.order keys valid frame unit ?_, taken,
    ?_, checked.range f i _ _ _ legal trivial, rest⟩
  · rw [one, hit, lookup, ite_eq_left rfl]; rfl
  · intro ys built
    rw [deterministic (build (add := true) (cut keys sorted _ _) unit) built,
      one, edit, (keys.equal _ _).mpr rfl]
    exact fun _ => rfl
  · intro ys built
    rw [deterministic (build (add := false) (cut keys sorted _ _) unit) built,
      one, edit, (keys.equal _ _).mpr rfl]
    exact fun ne => False.elim (ne rfl)
  · rw [taken.1.2.2.2, two, one]; rfl

private theorem valid {f} (i : Image f none) (v : Config)
    (root : i.source = some (pair f)) : Valid i.cfg v (decode f) (contentsOf i) := by
  refine ⟨?_, fun _ _ => ⟨List.cons_ne_nil _ _, .cons (fun _ h => by cases h) .nil⟩⟩
  have ok := i.valid
  unfold contentsOf Image.rows
  rw [root] at ok ⊢
  exact (Tree.tree_laws _ _ _ _ ok.2).2.1 i.order.trans

theorem widths {p} (checked : Ordered.specs.property p) :
    Example wordImage (wordKeys {cfg with valueWidth := some 0}) compareWords ∧
    Example sliceImage (byteKeys {cfg with valueWidth := some 0}) compareBytes := by
  have law := checked.2.2.2.2.1.multimap
  exact ⟨sample law wordImage _ _ (WordOrder.total _) (valid _ _ rfl)
    ⟨by decide, fun _ h => by cases h; rfl⟩ rfl rfl rfl,
    sample law sliceImage _ _ (ByteKeys.total _) (valid _ _ rfl)
    ⟨by decide, fun _ h => nomatch h⟩ rfl rfl rfl⟩

end Ordered.Multimap.Examples
