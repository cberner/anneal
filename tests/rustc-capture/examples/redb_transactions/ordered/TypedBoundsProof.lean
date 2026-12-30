-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedBoundsClient
import OrderedTreesProof

namespace MVCC.TypedBounds
open Isolation PublicMap TableBytes TreeStorage OrderedCalls OrderedTrees

variable {f : File} {s t : Store} {h j : Nat} {r u : Root} {v : Option Spec.View}

theorem field {bs : Spec.Bytes} {xs : List Spec.Bytes} (mem : bs ∈ xs) :
    bs.length ≤ xs.flatten.length := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append]
    cases mem with
    | head => exact Nat.le_add_right _ _
    | tail _ later => exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

theorem small {n : Nat} {xs : List Spec.Bytes} {bs : Spec.Bytes}
    (fits : Spec.fitsColumn none n xs) (mem : bs ∈ xs) :
    (decode bs).length < 2 ^ 63 := by
  rw [decode, List.length_map]
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (field mem)
    (Nat.le_add_left _ n)) fits) (by decide : 4294967296 < 2 ^ 63)

-- The two variable-width columns have 32-bit end offsets. Follow
-- the child containing this row down to its own leaf before applying
-- those bounds. The concatenation of an entire tree may be larger.
theorem slices {w : Spec.View} {e : Spec.Entry}
    (tree : Spec.WellFormedTree f.format (store s) h w) (mem : e ∈ w.rows) :
    (decode e.1).length < 2 ^ 63 ∧ (decode e.2).length < 2 ^ 63 := by
  induction h generalizing w with
  | zero =>
    have placed := tree.2.2.2.2
    exact ⟨small placed.1 (List.mem_map.mpr ⟨e, mem, rfl⟩),
      small placed.2.1 (List.mem_map.mpr ⟨e, mem, rfl⟩)⟩
  | succ h ih =>
    obtain ⟨vs, _, _, _, _, contents, _, _, sub⟩ := tree
    rw [contents, Spec.contents] at mem
    obtain ⟨child, inside, member⟩ := List.mem_flatMap.mp mem
    exact ih (sub child inside) member

theorem member {k b : Spec.Bytes} {xs : Rows} (hit : Spec.lookup k xs = some b) :
    (k, b) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons e xs ih =>
    rcases e with ⟨key, value⟩
    rw [Spec.lookup] at hit
    split at hit
    · subst key
      cases hit
      exact .head _
    · exact .tail _ (ih hit)

theorem sizes (held : Holds f.format s r h v) {k b}
    (hit : Spec.lookup k (Update.rows v) = some b) :
    (decode k).length < 2 ^ 63 ∧ (decode b).length < 2 ^ 63 := by
  rw [PublicMap.rows] at hit
  cases v with
  | none => cases hit
  | some w => exact slices (w := w) held.2.1 (member hit)

theorem represented (held : Holds f.format s r h v) : Ordered.Represents codec v := by
  intro k value found
  exact ⟨⟨decode k, (sizes held found).1⟩, bytes k⟩

theorem legal (e : End) : BoundOK (bound e) := by
  cases e with
  | unbounded => exact trivial
  | included k | excluded k => exact k.small

theorem encoded (e : End) : endpoint (bound e) = codec.bound e := by
  cases e <;> rfl

theorem decoded (xs : List Item) :
    (xs.map codec.entry).map entry = xs.map pair := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons, List.map_cons, ih, List.map_cons]
    change (decode (encode p.1.bytes), decode p.2) :: _ = _
    rw [blob]
    rfl

theorem scanAs {lo hi : End} {xs : List Item}
    (code : xs.map codec.entry =
      Spec.forward Spec.compareBytes (Spec.lower (codec.bound lo))
        (Spec.upper (codec.bound hi)) (Update.rows v)) (rev : Bool) :
    scan (DirectoryMap.rows v) (bound lo) (bound hi) rev = results xs rev := by
  rw [scan, PublicMap.range, ← PublicMap.rows, encoded, encoded, ← code]
  cases rev with
  | false => exact decoded xs
  | true =>
    change (xs.map codec.entry).reverse.map entry = xs.reverse.map pair
    rw [← List.map_reverse]
    exact decoded xs.reverse

theorem opened (constructors : Ordered.Constructors)
    (calls : Calls f s v (DirectoryMap.rows v)) (q : Input) : Opened f s v q := by
  have kind : q.arg.fixed = false := by cases q <;> rfl
  have reads : Ordered.Reads q.arg.fixed f.format Spec.compareBytes (store s) v
      (DirectoryMap.rows v) := by
    rw [kind]
    exact calls.full
  have lo : q.arg.lower = endpoint q.lo := by cases q <;> rfl
  have hi : q.arg.upper = endpoint q.hi := by cases q <;> rfl
  have l : BoundOK q.lo := by
    cases q with
    | between a b => exact a.small
    | all => exact trivial
  have h : BoundOK q.hi := by
    cases q with
    | between a b => exact b.small
    | all => exact trivial
  have built := (constructors.2 q.arg _ _ _ _ _ reads
    (lo.symm ▸ OrderedCalls.legal f _ l) (hi.symm ▸ OrderedCalls.legal f _ h)).2.2.2
  rw [kind] at built
  intro rev ds
  obtain ⟨start, raw, begin, _, _, only⟩ := built (ds.map (PublicScan.side rev))
  have starts := (((constructors.1 false).2 q.arg).2.2 _ _ _).mp (begin false)
  rw [lo, hi] at starts
  have same : RangeCall f s v q.lo q.hi rev ds raw :=
    ⟨start, starts, (only false _ _ (begin false)).mpr rfl⟩
  obtain ⟨out, seen, unique⟩ := calls.bounds _ _ l h rev ds
  have eq := (unique raw).mp same
  subst out
  exact ⟨start, raw, begin, seen, unique, only⟩

theorem law (tables : OrderedTrees.Law) : Law := by
  intro f s t left right h j v a b
  have reader := tables.2 f
  have first := (reader.table _ _ _ _ _ a rfl).calls
  have second := (reader.table _ _ _ _ _ b rfl).calls
  refine ⟨represented a, ?_, ?_, ?_⟩
  · exact fun q => ⟨opened reader.constructors first q, opened reader.constructors second q⟩
  · intro k
    refine ⟨?_, ?_, fun bs found => (sizes a found).2⟩
    · rw [Ordered.atKey, PublicMap.rows]
      exact first.point k.bytes
    · rw [Ordered.atKey, PublicMap.rows]
      exact second.point k.bytes
  · intro lo hi
    have ok := valid a
    have checked := reader.typed.bounds _ _ _ ok.1 ok.2 lo hi
    obtain ⟨ys, sorted, code, _, hits⟩ := checked.2.2 (represented a)
    refine ⟨ys, sorted, hits, ?_, ?_⟩
    · intro p mem
      exact (sizes a ((hits p.1 p.2).mp mem).1).2
    · intro rev
      rw [← scanAs code rev]
      exact ⟨first.bounds _ _ (legal lo) (legal hi) rev,
        second.bounds _ _ (legal lo) (legal hi) rev⟩

end MVCC.TypedBounds
