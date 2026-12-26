-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowBranchSpec
import SingleFlowSpec
import PageBase

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

variable {c : Config} {s : Store} {d : Directory} {p : Page} {xs : List Entry}
  {page : Bytes} {i : Nat} {k v : Bytes}

theorem openedAt (pages : PageLog.Law) (support : Supported c) (free : Disjoint d)
    (base : Present c s d) {node : Node} (entry : d p = some node) :
    Reads c s p node := by
  let ⟨_, _, same, _, _, reader, _⟩ := pages c d s [] support free base trivial
  change some s = _ at same
  cases same
  exact reader p _ entry

theorem leafFields (pages : PageLog.Law) (support : Supported c)
    (free : Disjoint d) (base : Present c s d) (entry : d p = some (.leaf xs))
    (saved : s p = some page) : Fields.LeafFields c page xs := by
  let ⟨_, _, eq, bs, reader⟩ := openedAt pages support free base entry
  rw [saved] at eq
  cases eq
  exact reader.fields

theorem entry (ok : Fields.LeafFields c page xs) (hit : xs[i]? = some (k, v)) :
    entryAt c page i = (k, v) ∧
    LeafEdit.valueAt c page (i + 1) = LeafEdit.valueAt c page i + v.length := by
  let ⟨hi, lookup⟩ := List.getElem?_eq_some_iff.mp hit
  have keys : i < (xs.map Prod.fst).length := by rw [List.length_map]; exact hi
  have vals : i < (xs.map Prod.snd).length := by rw [List.length_map]; exact hi
  let km := ok.keys.field i keys
  let vm := ok.values.field i vals
  rw [List.getElem_map, lookup] at km vm
  have cnt : LeafEdit.count page = xs.length := ok.header.count.read
  unfold entryAt
  dsimp only
  unfold LeafEdit.valueAt LeafEdit.keyAt
  rw [cnt]
  exact ⟨Prod.ext km.bytes vm.bytes, vm.size⟩

theorem access {a : Branch} (pages : PageLog.Law) (support : Supported a.c)
    (free : Disjoint d) (base : Present a.c s d)
    (entry : d a.p = some (.branch a.ps a.ks)) (saved : s a.p = some a.page) :
    a.Access := by
  let ⟨_, _, eq, used, ws, bs, _, reader⟩ := openedAt pages support free base entry
  rw [saved] at eq
  cases eq
  refine ⟨used, ws, bs, reader, ?_⟩
  intro j hi
  rw [reader.fields.count] at hi
  exact congrArg (BitVec.ofNat 128)
    (reader.fields.checksum j (Nat.le_of_lt_succ hi)).read

theorem atIndex {l r : List Entry} : (l ++ (k, v) :: r)[l.length]? = some (k, v) := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

end TreeFlow
