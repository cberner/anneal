-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallDescent
import GuardRead
import LookupCases
import LookupEntry
import LookupHeight
import LookupObserve
import LookupClient
import ProbeBranch

namespace Point
open Spec Fields Dispatch

private theorem fitsValue {fixed c s p xs i}
    (types : fixed = true → Types fixed c) (leaf : Spec.leaf c s p xs) (hi : i < xs.length) :
    typed fixed (xs[i]'hi).2 := by
  intro word
  have fits := leaf.2.2.2.2.1
  rw [(types word).2, word] at fits
  have bound : i < (xs.map Prod.snd).length := by rw [List.length_map]; exact hi
  have mem := List.getElem_mem bound
  rw [List.getElem_map] at mem
  exact fits _ mem

-- The proof threads the live root slot, loop index, current page and
-- ownership bit. The result includes a run of the loop, with the same
-- events as the field and storage witnesses.
private theorem run (req : ReadArgs) {fixed c cmp s} (types : fixed = true → Types fixed c)
    (route : Routing fixed c cmp) (q : Bytes) (fault : Fault)
    (slot header : Data) {h t image}
    (tree : WellFormedTree c s h t) (load : s t.root = some image)
    (fallback : Snapshot) (owned : Bool) {i : Nat} (room : i + h < 128) :
    let r : Snapshot := ⟨t.root, image⟩
    ∃ es reply, Loop fixed (inputs req slot header) fallback q r owned i
      reply.result es ∧ Descent req fixed c cmp s q fault r owned es reply ∧
      Correct fixed fault (t.get q) reply := by
  induction h generalizing t image fallback owned i with
  | zero =>
    let ⟨page, atPage, fields⟩ := leaf_fields tree.2
    rw [load] at atPage
    cases atPage
    let r : Snapshot := ⟨t.root, image⟩
    let ⟨j, hit, leaf, found⟩ := route.1 image t.rows fields tree.2.2.2.1 q
    cases hit with
    | false =>
      exact ⟨_, .miss, lookupMiss fixed _ fallback c q r owned room
        fields.header.kind _ j, .miss fields leaf, found⟩
    | true =>
      have atKey := leaf.1.2.1.mp rfl
      let ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atKey
      rw [List.length_map] at bound
      let pos := valueOffset c r t.rows.length
      let g := guardAt r (pos j) (pos (j + 1))
      refine ⟨_, .hit g, lookupHit fixed _ fallback c q r owned room
        fields.header.kind _ j g, .hit fields leaf rfl rfl
          (makeGuard fixed r _ j _ _), (t.rows[j]'bound).2, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem bound] at found
        exact found
      · exact delivers r (fields.entry bound).2 fields.header.length
          (fitsValue types tree.2 bound)
  | succ h ih =>
    let r : Snapshot := ⟨t.root, image⟩
    let ⟨vs, ks, used, bytes, part, rows, _, _, kids⟩ := tree
    let ⟨_, atPage, fields⟩ := branch_fields bytes (Decode.roots kids)
    rw [load] at atPage
    cases atPage
    have live : live vs := fun v hv => (Tree.tree_laws _ _ _ _ (kids v hv)).1
    let ⟨j, hit, child, atChild, branch, same⟩ :=
      route.2 t.root image vs ks used fields part live q
    have space := Nat.lt_of_le_of_lt (Nat.le_add_right i (h + 1)) room
    cases service : fault child.root with
    | some e =>
      exact ⟨_, .failed child.root e, lookupFail req fixed _ _ fallback c q r
        owned space fields.header.kind ks.length j _ e,
        .failed fields branch service, service⟩
    | none =>
      have smaller := kids child (List.mem_of_getElem? atChild)
      let ⟨childPage, loaded⟩ := presentRoot smaller
      have next : i + 1 + h < 128 := by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact room
      let ⟨es, reply, steps, descend, correct⟩ :=
        ih smaller loaded (original fallback r owned) true next
      have agree : t.get q = child.get q := by
        unfold View.get
        rw [rows]
        exact same
      rw [← agree] at correct
      exact ⟨_, reply, lookupChild req fixed _ _ fallback c q r owned space
        fields.header.kind ks.length j ⟨child.root, childPage⟩ steps,
        .child fields branch service loaded descend, correct⟩

-- With byte-valued arguments the comparison and width events
-- carry the caller's codec. Word arguments additionally use the
-- concrete eight-byte conversion.
theorem projected {fixed c cmp} (types : fixed = true → Types fixed c)
    (order : KeyOrder c cmp) (widths : c.keyWidth = c.valueWidth) :
    Lookup fixed c cmp := by
  have route := routing fixed order
  refine ⟨route, fun req => emptyTree req fixed, ?_⟩
  intro s h t tree size req
  have bound := height tree size
  let ⟨image, load⟩ := presentRoot tree
  let r : Snapshot := ⟨t.root, image⟩
  refine ⟨bound, MapProof.find order
    ((Tree.tree_laws _ _ _ _ tree).2.1 order.trans),
    image, load, created req fixed r _, ?_⟩
  intro q key fault
  let ⟨es, reply, loop, descend, correct⟩ :=
    run req types route q fault (present r.handle)
      (present (header req t.root t.rows.length)) tree load r false
      (i := 0) (by rw [Nat.zero_add]; exact bound)
  have visit := start fixed _ q r _ es loop
  have wrapper := get req fixed r t.rows.length q reply.result
  have read : Read req fixed c cmp s r t.rows.length q fault reply :=
    ⟨encode key, wrapper.path, es, visit.path, descend⟩
  refine ⟨reply, read, correct, outcome read (exactExecution ⟨_, wrapper, ?_⟩)⟩
  have allow := descend.allowed widths
  have bytes := encoded key
  cases fixed <;> exact .cons ⟨[], bytes, .nil⟩ (.cons ⟨es, visit, allow⟩ .nil)

theorem lookupLaw {fixed c cmp} (types : Types fixed c)
    (order : KeyOrder c cmp) : Lookup fixed c cmp :=
  projected (fun _ => types) order (types.1.trans types.2.symm)

end Point
