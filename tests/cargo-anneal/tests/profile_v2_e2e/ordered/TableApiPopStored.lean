-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopFeedSpec
import TableApiPopSearch
import TableApiPopRelease
import FeedObserved

namespace TableApi.Pop
open Spec Dispatch Point

open PageLog TreeFlow TreeEdit

variable {c : Config} {cmp : Compare} {s : Store} {d : Directory} {h : Nat}
  {t : View} {x : Scan.Focus} {e : Entry} {last : Bool} {v : Scan.World}

-- An extreme key lies in the extreme child. Establish this on flattened
-- rows before reasoning about comparator probes or physical addresses.
private theorem extremeChild {vs : List View} {n : Nat}
    (count : vs.length = n + 1) (live : Spec.live vs)
    (extreme : ∃ kept, End last (contents vs) e kept) :
    ∃ u, vs[if last then n else 0]? = some u ∧ ∃ kept, End last u.rows e kept := by
  obtain ⟨kept, eq⟩ := extreme
  have non : vs ≠ [] := by intro empty; rw [empty] at count; cases count
  cases last with
  | false =>
    cases vs with
    | nil => exact False.elim (non rfl)
    | cons u rest =>
      have someRows := live u (List.Mem.head _)
      refine ⟨u, rfl, ?_⟩
      change u.rows ++ contents rest = e :: kept at eq
      cases hu : u.rows with
      | nil => exact False.elim (someRows hu)
      | cons a tail =>
        rw [hu] at eq
        exact ⟨tail, congrArg (fun z => z :: tail) (List.cons.inj eq).1⟩
  | true =>
    obtain ⟨l, u, rfl⟩ := Scan.exists_last non
    rw [List.length_append] at count
    have size := Nat.succ.inj count
    have someRows := live u (List.mem_append_right _ (List.Mem.head _))
    refine ⟨u, ?_, ?_⟩
    · change (l ++ [u])[n]? = some u
      rw [← size, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · obtain ⟨pre, a, hu⟩ := Scan.exists_last someRows
      change contents (l ++ [u]) = kept ++ [e] at eq
      unfold contents at eq
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hu, ← List.append_assoc] at eq
      have same := (List.append_singleton_inj.mp eq).2
      exact ⟨pre, same ▸ hu⟩

private def tracePath : Driver.Search → Page × Nat × List Scan.Frame
  | .stop p _ _ i _ _ => (p, i, [])
  | .frame p _ _ _ i subtree _ =>
    let result := tracePath subtree
    (result.1, result.2.1, ⟨p, i⟩ :: result.2.2)

private theorem saved (j : RemovePath.Job) (w : Direct.Cuts.Path) :
    tracePath (w.up j).t = (j.a.p, j.a.ids.headD 0, frames (w.up j).hs) := by
  induction w with
  | leaf => rfl
  | branch a b below ih =>
    change tracePath (.frame _ _ _ _ _ (below.up j).t _) = _
    rw [tracePath, ih]
    simp only [Direct.Cuts.Path.up, frames, List.map_append, List.reverse_append]
    rfl

private theorem edgeRow {xs : List Entry} {i : Nat}
    (atEnd : ∃ kept, End last xs e kept)
    (index : i = (if last then xs.length else 0)) :
    xs[Index last i]? = some e := by
  obtain ⟨rest, split⟩ := atEnd
  subst i
  cases last with
  | false =>
    change xs = e :: rest at split
    rw [split]; rfl
  | true =>
    change xs = rest ++ [e] at split
    change xs[xs.length - 1]? = some e
    rw [← List.getLast?_eq_getElem?, split, List.getLast?_concat]

private theorem atChild {vs : List View} {ks : List Bytes} {i : Nat} {hit : Bool}
    (order : KeyOrder c cmp) (part : Partition c vs ks) (live : Spec.live vs)
    (count : vs.length = ks.length + 1) (endAt : ∃ kept, End last (contents vs) e kept)
    (pos : position cmp e.1 ks = some (i, hit)) :
    i = (if last then ks.length else 0) ∧
    ∃ u, vs[i]? = some u ∧ ∃ kept, End last u.rows e kept := by
  obtain ⟨u, atU, rest, split⟩ := extremeChild count live endAt
  have inside : e ∈ u.rows := by
    cases last with
    | false =>
      change u.rows = e :: rest at split
      rw [split]; exact List.Mem.head _
    | true =>
      change u.rows = rest ++ [e] at split
      rw [split]; exact List.mem_append_right _ (List.Mem.head _)
  obtain ⟨j, eq, found, bound, _, lo, hi⟩ :=
    MapProof.position_ok order e.1 (MapProof.sorted_separators order.trans part live)
  cases pos.symm.trans found
  have same := branchSlot order part atU inside bound lo hi
  exact ⟨same.symm, u, same ▸ atU, rest, split⟩

-- A successful extreme descent and the storage plan must name the
-- very same child on every level. Compare the physical child words,
-- not merely the heights or the keys observed on the two paths.
private theorem coincide {a : Driver.Search} (order : KeyOrder c cmp)
    (data : Present c s d) (store : v.store = s) (image : Image c d h t)
    (root : a.p = t.root) (live : a.Open d s true)
    (route : Update.Selected cmp e.1 true a) (endAt : ∃ kept, End last t.rows e kept)
    (down : Scan.Down v (edge last) a.p x) :
    tracePath a = (x.tip.page, Index last x.tip.pos, x.path) := by
  induction a generalizing h t x with
  | stop p page xs i q own =>
    obtain ⟨loc, read, _⟩ := live
    have rows := (image.ofLeaf ((congrArg d root.symm).trans loc)).2
    rw [rows] at endAt
    have fs := Update.fields data loc read
    change Scan.Down v (edge last) p x at down
    cases down with
    | @tip _ _ _ j loaded fields slot =>
      rw [store, read] at loaded
      cases loaded
      have count := fields.header.count.read.symm.trans fs.1.header.count.read
      have here := edgeRow endAt (i := j) (by
        cases last <;> cases slot
        · rfl
        · exact count)
      have yes := keySlot (i := Index last j) (k := e.1) order (MapProof.sorted_keys fs.2)
        (by rw [List.getElem?_map, here]; rfl)
      change position cmp e.1 (xs.map Prod.fst) = some (i, true) at route
      cases route.symm.trans yes
      rfl
    | step loaded fields =>
      rw [store, read] at loaded
      cases loaded
      cases fields.header.kind.symm.trans fs.1.header.kind
  | frame p page ps ks i below after ih =>
    obtain ⟨loc, read, index, lower, _⟩ := live
    obtain ⟨n, vs, _, rfl, part, rows, _, sub⟩ :=
      image.ofBranch ((congrArg d root.symm).trans loc)
    rw [rows] at endAt
    obtain ⟨valid, _, branch⟩ := data _ _ loc
    obtain ⟨raw, found, fs⟩ := Fields.branch_fields branch valid
    cases found.symm.trans read
    have alive : Spec.live vs := fun u mem => (sub u mem).nonempty data
    have count := fs.count
    rw [List.length_map] at count
    obtain ⟨⟨hit, pos⟩, next⟩ := route
    obtain ⟨boundary, u, atU, childEnd⟩ := atChild order part alive count endAt pos
    rw [List.getElem?_map, atU] at index
    have atRoot := Option.some.inj index
    change Scan.Down v (edge last) p x at down
    cases down with
    | tip loaded fields =>
      rw [store, read] at loaded
      cases loaded
      cases fields.header.kind.symm.trans fs.header.kind
    | @step _ _ _ _ fences j nextPage y loaded fields slot _ addr tail =>
      rw [store, read] at loaded
      cases loaded
      have width := fields.header.count.read.symm.trans fs.header.count.read
      have same : j = i := by
        rw [boundary]
        cases last <;> cases slot
        · rfl
        · exact width
      subst j
      have bound : i ≤ ks.length := by rw [boundary]; cases last <;> simp
      obtain ⟨q, got, word⟩ := fs.child _ bound
      rw [List.getElem?_map, atU] at got
      rw [width] at addr
      have link : nextPage = below.p :=
        (addr.read.symm.trans word.read).trans ((Option.some.inj got).symm.trans atRoot)
      rw [link] at tail
      have rest := ih (sub u (List.mem_of_getElem? atU)) atRoot.symm lower next childEnd tail
      rw [tracePath, rest]

-- reserveDelete is a bound on local resources, not a successful probe.
-- Feed.shrinks derives all child and sibling requests from the input.
-- The point-delete probe is only a calculation used to show that the
-- resulting plan consumes the already-saved cursor, not a second search.
theorem provision {pick : Separator} {fixed : Bool} {kept : List Entry}
    {supply : Update.Feed.Supply} (order : KeyOrder c cmp)
    (keep : TreeCheck.Preserve c pick) (base : TreeEdit.Starts c d s h t)
    (limits : Update.Reach.Limits d t) (location : Located fixed c cmp s last h t x e kept)
    (reserve : Reserve c cmp pick d s h t last supply) :
    ∃ j w g, Grants c pick d s t last x j w g ∧ (w.up j).hs.length = h ∧
      Direct.Primitive.Returns (Direct.Primitive.delete (supply.input c cmp) pick d s
        c h t.root e.1 true) (j, w, g) ∧ j.own = supply.owns j.a.p ∧
      Direct.Primitive.Sought (supply.input c cmp) e.1 true (w.up j).t := by
  have found := (endpoint order (Update.orderedBefore order base) location.split).1
  have hit : lookup e.1 t.rows ≠ none := fun miss => by rw [miss] at found; cases found
  obtain ⟨j, w, g, returned, allowed, space, cfg, root, single, ok, own, ⟨i, _, ids, _⟩, seek⟩ :=
    Direct.Primitive.ofDelete _ _ _ _ _ _ _ _ _
      (Update.Feed.shrinks order base limits hit (reserve e kept location.split))
  have checked := (keep.2.2.2 j d s h t _ _ _ _ _ 0 _ _ base cfg root (Update.small base)
    (Direct.Cuts.Path.checked allowed).2 (Direct.Cuts.installed space)).1
  have live := (checked.2.2.2.2.2.2.2.2 single).1
  have selected := (Update.probes order _ _ _ _ _ _ _ base root live).mp
    (Update.Feed.sampled seek)
  have down := (location.descent (fun _ _ => true)).1
  rw [← root] at down
  have matchPath := coincide order base.1.2.2 rfl base.image root live selected
    ⟨kept, location.split⟩ down
  rw [saved, ids, List.headD_cons] at matchPath
  obtain ⟨same, rest⟩ := Prod.mk.inj matchPath
  obtain ⟨index, path⟩ := Prod.mk.inj rest
  refine ⟨j, w, g, ⟨cfg, root, single, ok, same, index ▸ ids, path, allowed, space⟩,
    ?_, returned, own, seek⟩
  have height := congrArg List.length path
  rw [frames, List.length_reverse, List.length_map, location.gap.length] at height
  exact height

end TableApi.Pop
