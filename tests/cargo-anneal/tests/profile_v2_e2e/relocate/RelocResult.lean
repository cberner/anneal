-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocTree
import RelocEntry
import Map

namespace Reloc
open Spec

variable {c : Config} {s : Store} {r : Plan} {m : Memory} {t : View}
    {p q top : Page} {h i : Nat} {ps : List Page} {bs : Bytes}

theorem pageCalls {program : Trusted.MirAst.Program}
    (size : Specifies program 3
      "rust-path-v1::tree_store::page_store::base::PageNumber::serialized_size"
      pageNumber)
    (codec : CodecLaw program 4 5) : PageCalls program := by
  intro k r f
  constructor
  · intro n op
    cases op
    exact size
  intro p valid cm good
  obtain ⟨write, read⟩ := codec p valid cm good
  constructor
  · intro bs op
    cases op
    exact write
  · intro q op
    cases op with
    | decode _ eq =>
      rw [← eq, decodePage valid]
      exact read

-- Reachability uses numbers read from the original bytes, independently
-- of the visit count, allocation grants, and output tree.
theorem indexOfMem (hp : p ∈ ps) : ∃ i : Nat, ps[i]? = some p := by
  induction hp with
  | head => exact ⟨0, rfl⟩
  | tail _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, hi⟩

theorem paths (tree : WellFormedTree c s h t) (prefix_ : Path s top ps t.root)
    (hp : p ∈ t.pages) : ∃ ancestors, Path s top ancestors p := by
  induction h generalizing t ps with
  | zero =>
    unfold View.pages at hp
    rw [tree.1] at hp
    rw [List.eq_of_mem_singleton hp]
    exact ⟨_, prefix_⟩
  | succ _ ih =>
    rcases List.mem_cons.mp hp with e | down
    · rw [e]; exact ⟨_, prefix_⟩
    obtain ⟨_, _, _, branch, _, _, below, _, kids⟩ := tree
    rw [below] at down
    obtain ⟨v, hv, hp⟩ := subview down
    obtain ⟨_, b, roots, read, _⟩ := branchData branch (Decode.roots kids)
    have mem : v.root ∈ children b.raw := by
      rw [b.numbers, roots]
      exact memberRoots hv
    obtain ⟨_, slot⟩ := indexOfMem mem
    exact ih (kids v hv) (.child prefix_ read rfl slot) hp

theorem branchAt (tree : WellFormedTree c s h t) (hp : p ∈ t.pages)
    (read : s p = some bs) (tag : (bs.headD 0).toNat = 2) :
    ∃ b : Branch, bs = b.raw ∧ ∀ a, a ∈ b.ps → a ∈ t.pages := by
  induction h generalizing t with
  | zero =>
    unfold View.pages at hp
    rw [tree.1] at hp
    obtain ⟨_, _, eq, _⟩ := leafData tree.2
    rw [List.eq_of_mem_singleton hp] at read
    cases read.symm.trans eq
    nomatch tag
  | succ _ ih =>
    obtain ⟨_, _, _, branch, _, _, below, _, kids⟩ := tree
    unfold View.pages at hp ⊢
    rw [below] at hp ⊢
    rcases List.mem_cons.mp hp with e | down
    · obtain ⟨_, b, roots, eq, _⟩ := branchData branch (Decode.roots kids)
      rw [e] at read
      refine ⟨b, Option.some.inj (read.symm.trans eq), ?_⟩
      intro a ha
      rw [roots] at ha
      obtain ⟨v, hv, e⟩ := ofRoots ha
      rw [← e]
      exact .tail _ (inside hv (.head _))
    · obtain ⟨v, hv, hp⟩ := subview down
      obtain ⟨b, raw, mem⟩ := ih (kids v hv) hp
      exact ⟨b, raw, fun _ ha => .tail _ (inside hv (mem _ ha))⟩

-- Read the same slot from the rewritten bytes. Validating each new
-- number lets the existing decoder recover the whole child array.
theorem follow {next : Store} {f : Page → Page}
    (tree : WellFormedTree c s h t) (move : Moved s next f t.pages)
    (hp : p ∈ t.pages) (read : s p = some bs) (tag : (bs.headD 0).toNat = 2)
    (slot : (children bs)[i]? = some q) :
    q ∈ t.pages ∧ ∃ out, next (f p) = some out ∧ (out.headD 0).toNat = 2 ∧
      (children out)[i]? = some (f q) := by
  obtain ⟨b, rfl, mem⟩ := branchAt tree hp read tag
  rw [b.numbers] at slot
  have copy := (move p hp).2.2.2 b.raw read
  change ∃ sums, sums.length = 16 * count b.raw ∧
    next (f p) = some (rewriteChildren f (count b.raw) b.raw sums) at copy
  rw [b.countEq] at copy
  obtain ⟨sums, len, eq⟩ := copy
  rw [b.rewrite] at eq
  have valid : ∀ a, a ∈ b.ps.map f → a.valid := by
    intro a ha
    obtain ⟨j, atJ⟩ := indexOfMem ha
    rw [List.getElem?_map] at atJ
    cases h : b.ps[j]? with
    | none => rw [h] at atJ; contradiction
    | some x =>
      rw [h] at atJ
      cases atJ
      exact (move x (mem _ (List.mem_of_getElem? h))).1
  let out : Branch := { b with
    ps := b.ps.map f
    sums := sums
    arity := by rw [List.length_map, b.arity]
    sumSize := by rw [List.length_map, len]
    valid := valid }
  refine ⟨mem _ (List.mem_of_getElem? slot), out.raw, eq, rfl, ?_⟩
  rw [out.numbers]
  change (b.ps.map f)[i]? = _
  rw [List.getElem?_map, slot]
  rfl

theorem routes {next : Store} {f : Page → Page}
    (tree : WellFormedTree c s h t) (move : Moved s next f t.pages)
    (path : Path s t.root ps p) :
    p ∈ t.pages ∧ Path next (f t.root) (ps.map f) (f p) := by
  induction path with
  | root_ => exact ⟨.head _, .root_⟩
  | child _ read tag slot ih =>
    obtain ⟨mem, _, eq, tag', child⟩ := follow tree move ih.1 read tag slot
    exact ⟨mem, .child ih.2 eq tag' child⟩

theorem visits (tree : WellFormedTree c s h t) (first : (m t.root).reads = 1)
    (move : Moved s (store m) (address r m) t.pages)
    (pages : ∀ a, a ∈ t.pages → PageResult r s m a)
    (path : Path s t.root ps p) : p ∈ t.pages ∧
      ((m p).reads = 1 ↔ ∀ a, a ∈ ps → (r.request a).isSome = true) := by
  induction path with
  | root_ => exact ⟨.head _, (fun _ _ h => nomatch h), fun _ => first⟩
  | @child ancestors parent data i child _ read tag slot ih =>
    obtain ⟨hp, visited⟩ := ih
    obtain ⟨_, _, _, slots⟩ := (pages parent hp).image data read
    have rd := (slots tag i child slot).1
    have step : (m child).reads = 1 ↔
        (m parent).reads = 1 ∧ (r.request parent).isSome = true := by
      rw [rd, selected]
      split
      · rename_i yes
        rw [and_iff_right yes]
        cases r.request parent
        · decide
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rename_i no
        exact ⟨(fun bad => nomatch bad), fun h => False.elim (no h.1)⟩
    refine ⟨(follow tree move hp read tag slot).1, ?_⟩
    rw [step, visited]
    constructor
    · intro h a ha
      rcases List.mem_cons.mp ha with e | rest
      · rw [e]; exact h.2
      · exact h.1 a rest
    · exact fun h => ⟨fun a ha => h a (.tail _ ha), h parent (.head _)⟩

theorem effective (m : Memory) (r : Plan) (p : Page) :
    address r m p = p ∨ r.request p = some (address r m p) := by
  unfold address selected
  split
  · cases r.request p
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl rfl

theorem moved (tree : WellFormedTree c s h t) (grants : Grants c s r t.pages)
    (pages : ∀ a, a ∈ t.pages → PageResult r s m a) :
    Moved s (store m) (address r m) t.pages := by
  intro p hp
  have same : (address r m p).valid ∧ (address r m p).order = p.order := by
    rcases effective m r p with e | req
    · rw [e]
      exact ⟨validPages tree p hp, rfl⟩
    · have granted := grants.reserved p hp _ req
      exact ⟨granted.1, granted.2.1⟩
  refine ⟨same.1, same.2, ?_, fun _ read => ((pages p hp).image _ read).1⟩
  intro q hq sep
  rcases effective m r p with e | req <;> rcases effective m r q with f | ask
  · rw [e, f]; exact sep
  · rw [e]; exact reverseSep ((grants.reserved q hq _ ask).2.2.2.2 p hp)
  · rw [f]; exact (grants.reserved p hp _ req).2.2.2.2 q hq
  · exact grants.disjoint p hp q hq sep _ _ req ask

theorem result (tree : WellFormedTree c s h t) (grants : Grants c s r t.pages)
    (acted : Effect s r t.pages (initial s) m) (first : (m t.root).reads = 1)
    (miss : r.request t.root = none → m = fetch (initial s) t.root) :
    Result c s r h t m := by
  have pages := acted.pages m (fun _ _ => rfl)
  have move := moved tree grants pages
  have next := (MapProof.relocation _ _ _ _ _ _ tree move).1
  have decode := Decode.reconstruct next (h + 1)
  rw [ite_eq_left (Nat.lt_succ_self _)] at decode
  change readTree c (store m) (h + 1) (address r m t.root) = _ at decode
  refine ⟨first, pages, acted.frame, fun _ hp => paths tree .root_ hp,
    fun _ _ path => visits tree first move pages path,
    fun _ _ path => (routes tree move path).2, ?_, move, next, ?_,
    (Tree.tree_laws _ _ _ _ tree).2.1, ?_⟩
  · intro no a
    rw [miss no]
    unfold store fetch put
    split
    · rename_i eq
      have e : a = t.root := by
        cases a
        dsimp only at eq
        rw [eq.1, eq.2.1, eq.2.2]
      rw [e]
      rfl
    · rfl
  · rw [decode]; rfl
  · intro cmp order
    have law := MapProof.access_law c cmp order s h t tree
    refine ⟨fun k => (law.2.2.1 _ _ move k).trans (law.1 k), ?_⟩
    intro lo hi rev
    unfold readRange
    rw [decode, Decode.reconstruct tree, ite_eq_left (Nat.lt_succ_self _)]
    rfl

theorem law : Law := by
  intro k c s r h t support tree grants _ sum
  let before := header t.root sum.toNat t.rows.length
  obtain ⟨out, acted, first, miss, helper⟩ :=
    descent k before r support tree (initial s) grants (fun _ _ => rfl)
  have call := untyped helper
  refine ⟨out, result tree grants acted first miss,
    Executes.exactRun helper, call.exactRun, ?_⟩
  intro matches_
  apply Executes.exactRun
  refine viaUntyped matches_ ?_ call
  intro same
  cases e : r.request t.root
  · rfl
  · rw [e] at same
    nomatch same

end Reloc
