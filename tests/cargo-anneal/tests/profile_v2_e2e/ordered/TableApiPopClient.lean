-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import UpdateSplit
import UpdateMerge

namespace TableApi.Pop
open Spec Dispatch Direct.Example

-- Exercise both public pops after a real insertion. The returned key is
-- still readable after the value guard is released. Reopen that store and
-- pop once more: the singleton did not leave an empty live root behind.
private theorem split {last : Bool} {e : Entry} {xs : List Entry}
    (p : End last rows e xs) : e = ([], content) ∧ xs = [] := by
  cases last with
  | false =>
    have same : [(([] : Bytes), content)] = e :: xs := p
    obtain ⟨key, rest⟩ := List.cons.inj same
    exact ⟨key.symm, rest.symm⟩
  | true =>
    have same : [] ++ [(([] : Bytes), content)] = xs ++ [e] := p
    obtain ⟨rest, key⟩ := List.append_singleton_inj.mp same
    exact ⟨key.symm, rest.symm⟩

-- The public key and value are distinguishable by their reads even if
-- both constructors retain the same page. Reject their reversed reply.
private theorem notSwapped {s j e k v reply} (link : Slot false s j e k v reply)
    (different : k ≠ v) :
    let reversed := Point.ok (.fields [j.reply.arg, Point.present v, k])
    (¬ Slot false s j e k v reversed) ∧ (¬ Slot false s j e v k reversed) := by
  constructor
  · intro wrong
    have eq := wrong.result
    cases eq
    exact different rfl
  · intro wrong
    exact different (link.key.trans wrong.key.symm)

theorem singleton {p : Trusted.MirAst.Program} (checked : Ordered.specs.property p) :
    ∃ s, Created s ∧ ∃ t : View, t.rows = rows ∧ ∀ last,
      ∃ (k v : Data) (j : TreeFlow.RemovePath.Job) (z y : Cache),
        Delivers bc (Point.present (TreeFlow.header far 999 1)) last
          (Point.ok (Point.present (.fields [k, v]))) ∧
        (∃ rs, Direct.Run backend bc (cache s) rs z) ∧
        Update.Guard.Reads false k [] ∧ Update.Guard.Reads false v content ∧
        Update.Guard.value z.read v = some content ∧
        Direct.Release backend bc z j y ∧ Update.Guard.value y.read k = some [] ∧
        Published false bc compareBytes s 0 t ([], content) [] y.read none ∧
        Delivers bc Point.absent last (Point.ok Point.absent) ∧
        ∃ i w g, Direct.Primitive.Returns (Direct.Example.remove s) (j, w, g) ∧
          j.own = false ∧ j.a.ids = [i] ∧
          Slot false ⟨bc, j.a.p, j.a.page, i, j.a.q⟩ j ([], content) k v
            (Point.ok (.fields [j.reply.arg, Point.present k, v])) ∧
          let reversed := Point.ok (.fields [j.reply.arg, Point.present v, k])
          (¬ Slot false ⟨bc, j.a.p, j.a.page, i, j.a.q⟩ j ([], content) k v reversed) ∧
          (¬ Slot false ⟨bc, j.a.p, j.a.page, i, j.a.q⟩ j ([], content) v k reversed) := by
  have receipt := checked.1
  have api := checked.2.2.2.2.1.tables
  obtain ⟨_, _, _, s, made, _⟩ := createOne receipt.1.2.2.2.1 receipt.2.2.1
  refine ⟨s, made, ?_⟩
  obtain ⟨_, _, stored, t, root, items, base⟩ := made
  refine ⟨t, items, ?_⟩
  intro last
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have limits := atLimit receipt.2.2.1 root items base
  obtain ⟨_, x, e, kept, found, run⟩ := api.endpoints.2.2 cfg Cache backend (cache s)
    current lawful live 0 t base limits last 999
  have reserve : Reserve bc compareBytes (byteSeparator none) current s 0 t last grants := by
    intro item tail atEnd
    rw [items] at atEnd
    rw [(split atEnd).1, root]
    exact noRoomNeeded stored
  obtain ⟨j, w, g, permissions, _, returned, own, _, _, _, key, _, _, _, _, _, _,
    delivered, link, _, ⟨z, issued⟩, held⟩ := run grants reserve
  obtain ⟨value, read, _, ⟨y, released⟩, finish⟩ := held z issued
  have pub := (finish y released).2.2.2
  obtain ⟨_, _, _, _, name, _, _, _, _, gone⟩ := (finish y released).2.2.2
  have one := found.split
  rw [items] at one
  obtain ⟨identity, empty⟩ := split one
  rw [gone empty, Option.map_none] at name
  have absent := Option.map_eq_none_iff.mp name.symm
  rw [absent, identity, empty] at pub
  rw [root, items] at delivered
  subst e
  rw [root] at returned
  refine ⟨_, _, j, z, y, delivered, ⟨_, issued⟩, key.2.1, value, read, released,
    key.2.2.2 _, pub, (api.endpoints.1 bc last).2, _, w, g, returned, own,
    permissions.index, link, notSwapped link ?_⟩
  intro same
  rw [← same, key.2.2.2] at read
  cases read

-- Both services admit a singleton deletion. Neither path may stand in
-- for the other: the job must use the caller's ownership decision.
def exclusive : Update.Feed.Supply := {grants with owns := fun _ => true}

noncomputable def ownedRemoval (s : Store) :=
  Direct.Primitive.delete (exclusive.input bc compareBytes) (byteSeparator none)
    current s bc 0 far [] true

theorem twoSupplies {p : Trusted.MirAst.Program} (checked : Ordered.specs.property p)
    (last : Bool) :
    ∃ s, Created s ∧ ∃ (j k : TreeFlow.RemovePath.Job), ∃ w g u a,
      Direct.Primitive.Returns (Direct.Example.remove s) (j, w, g) ∧
      Direct.Primitive.Returns (ownedRemoval s) (k, u, a) ∧
      j.own = false ∧ k.own = true ∧ ¬Direct.Primitive.Returns (ownedRemoval s) (j, w, g) := by
  have receipt := checked.1
  have api := checked.2.2.2.2.1.tables
  obtain ⟨_, _, _, s, made, _⟩ := createOne receipt.1.2.2.2.1 receipt.2.2.1
  refine ⟨s, made, ?_⟩
  obtain ⟨_, _, stored, t, root, items, base⟩ := made
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have limits := atLimit receipt.2.2.1 root items base
  obtain ⟨_, x, e, kept, found, run⟩ := api.endpoints.2.2 cfg Cache backend (cache s)
    current lawful live 0 t base limits last 999
  have reserve : ∀ supply, Reserve bc compareBytes (byteSeparator none) current s 0 t last supply := by
    intro supply item tail atEnd
    rw [items] at atEnd
    rw [(split atEnd).1, root]
    unfold Update.Feed.reserveDelete
    dsimp only
    rw [Update.Feed.shrink]
    intro bs same
    cases Option.some.inj (stored.symm.trans same)
    intro xs atFar
    have source : Direct.Primitive.leafAt current far = some rows := rfl
    cases Option.some.inj (source.symm.trans atFar)
    intro loc atSlot
    have seek : (supply.input bc compareBytes).seek far image [] false = some (0, true) := rfl
    cases Option.some.inj (seek.symm.trans atSlot)
    refine ⟨?_, trivial⟩
    intro h
    cases h
  obtain ⟨j, w, g, _, _, returned, own, _⟩ := run grants (reserve grants)
  obtain ⟨k, u, a, _, _, second, exclusivePage, _⟩ := run exclusive (reserve exclusive)
  have atEnd := found.split
  rw [items] at atEnd
  rw [root, (split atEnd).1] at returned second
  refine ⟨j, k, w, g, u, a, returned, second, own, exclusivePage, ?_⟩
  intro bad
  have same : j.own = true := (bad (fun z => z.1.own = true)).mp
    ((second (fun z => z.1.own = true)).mpr exclusivePage)
  have notOwned : j.own = false := own
  cases notOwned.symm.trans same

open Direct.Example.Pages
open Tree.Sample (page)

private theorem limitsOf (f : Bool) : Update.Reach.Limits (table f) (root f) := by
  intro p mem
  change p ∈ [page 0, page 1, page 2] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  constructor
  · intro xs loc x atX
    rcases mem with rfl | rfl | rfl
    · cases loc
    · cases loc
      cases atX with
      | head => exact rowBound f 1
      | tail _ h => cases List.eq_of_mem_singleton h; exact rowBound f 2
    · cases loc
      cases atX with
      | head => exact rowBound f 3
      | tail _ h => cases List.eq_of_mem_singleton h; exact rowBound f 4
  · intro ps ks loc k atK
    rcases mem with rfl | rfl | rfl <;> cases loc
    cases List.eq_of_mem_singleton atK
    cases f <;> decide

private theorem roomAfter (f : Bool) (p : Page) (xs : List Entry)
    (size : leafSize (config f) xs = 52) :
    fresh.Fits (config f) (PageLog.final (table f) [⟨p, .retire⟩]) xs := by
  have fits : leafSize (config f) xs ≤ (config f).pageSize := by
    rw [size]; cases f <;> decide
  refine ⟨⟨?_, ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, by decide, ?_⟩⟩,
    fun _ bad => False.elim (Nat.not_lt_of_ge fits bad)⟩
  · intro q node loc
    change (if q.region = p.region ∧ q.index = p.index ∧ q.order = p.order then none
      else table f q) = some node at loc
    split at loc
    · cases loc
    · obtain ⟨_, before⟩ := inSample loc
      rcases TreeEdit.Example.entries before with rfl | rfl | rfl <;>
        exact Or.inl (by decide)
  · cases f <;> decide
  · cases f <;> rfl
  · rw [size]; cases f <;> decide

private theorem small (f : Bool) (xs : List Entry) (size : leafSize (config f) xs = 52)
    (len : xs.length = 3) : ¬ TreeFlow.Rebuild.divide (config f) xs := by
  unfold TreeFlow.Rebuild.divide
  rw [size, len]
  cases f <;> decide

private theorem enough (f last : Bool) :
    Reserve (config f) (cmp f) (pick f) (table f) (db f) 1 (root f) last grants := by
  intro e kept atEnd
  have which : e = row f (if last then 4 else 1) := by
    cases last with
    | false => exact (List.cons.inj atEnd).1.symm
    | true =>
      have eq : [row f 1, row f 2, row f 3] ++ [row f 4] = kept ++ [e] := atEnd
      exact (List.append_singleton_inj.mp eq).2.symm
  rw [which]
  unfold Update.Feed.reserveDelete
  dsimp only
  rw [Update.Feed.shrink]
  intro bs h
  cases h
  intro b h
  cases h
  intro pos h
  have seek : (grants.input (config f) (cmp f)).seek (page 0) (head f ++ pad f)
      (key f (if last then 4 else 1)) true = some (if last then 1 else 0, false) := by
    cases f <;> cases last <;> rfl
  cases Option.some.inj (seek.symm.trans h)
  intro q h
  have child : [page 1, page 2][if last then 1 else 0]? = some (page (if last then 2 else 1)) := by
    cases last <;> rfl
  cases Option.some.inj (child.symm.trans h)
  unfold Direct.Primitive.nextWith
  rw [Update.Feed.shrink]
  intro bs h
  -- Reduce the actual child read and binary search in all four cases.
  -- Neither child is oversized. Merge, then promote the only child.
  cases last <;> cases h <;> intro xs h <;> cases h <;>
    intro pos h <;> cases f <;> cases h <;>
    refine ⟨(by intro bad; cases bad), Or.inr ⟨(by intro bad; cases bad.1),
      Or.inr ⟨?_, ?_, Or.inl ⟨rfl, rfl, trivial⟩⟩⟩⟩
  · exact small false (survivor false) rfl rfl
  · exact roomAfter false (page 1) (survivor false) rfl
  · exact small true (survivor true) rfl rfl
  · exact roomAfter true (page 1) (survivor true) rfl
  · exact small false [row false 1, row false 2, row false 3] rfl rfl
  · exact roomAfter false (page 2) [row false 1, row false 2, row false 3] rfl
  · exact small true [row true 1, row true 2, row true 3] rfl rfl
  · exact roomAfter true (page 2) [row true 1, row true 2, row true 3] rfl

-- Exercise both projections and directions with a parent above two
-- leaves. The one grant at index zero must cover the three-row merge;
-- the client supplies neither the leaf nor the parent repair.
theorem twoLevels {p : Trusted.MirAst.Program} (checked : Ordered.specs.property p)
    (f last : Bool) :
    ∃ x e kept j, ∃ (w : Direct.Cuts.Path), ∃ g,
      End last (root f).rows e kept ∧ (w.up j).hs.length = 1 ∧
      Direct.Primitive.Returns (Direct.Primitive.delete (grants.input (config f) (cmp f))
        (pick f) (table f) (db f) (config f) 1 (root f).root e.1 true) (j, w, g) ∧
      Popped backend f (config f) (cmp f) (start f) 1 (root f) last x e kept j w g 999 := by
  have api := checked.2.2.2.2.1.tables
  have uses : FromStore f (config f) (cmp f) (pick f) := by
    cases f
    · exact api.endpoints.2.2 cfg
    · exact api.endpoints.2.1 cfg
  have live : backend.Tracks (start f) (table f) := fun _ => rfl
  obtain ⟨_, x, e, kept, loc, run⟩ := uses Cache backend (start f) (table f)
    (validBackend f) live 1 (root f) (starts f) (limitsOf f) last 999
  obtain ⟨j, w, g, _, depth, exactRun, _, _, popped⟩ := run grants (enough f last)
  exact ⟨x, e, kept, j, w, g, loc.split, depth, exactRun, popped⟩

end TableApi.Pop
