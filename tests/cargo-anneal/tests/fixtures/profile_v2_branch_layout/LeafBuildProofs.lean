-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafBuildSpec
import Tree
import Decode

namespace LeafBuild
open Spec

private theorem slice_length {page : Bytes} {pos n : Nat}
    (h : pos + n ≤ page.length) :
    ((page.drop pos).take n).length = n := by
  apply List.length_take_of_le
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le' h

theorem write_ok {page data : Bytes} {pos : Nat}
    (h : pos + data.length ≤ page.length) : WriteOK page pos data := by
  have left := List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h)
  refine ⟨h, slice_length h, ?_, ?_⟩
  · unfold write
    rw [List.length_append, List.length_append, left, List.length_drop,
      Nat.add_sub_of_le h]
  · unfold write
    rw [List.append_assoc, List.drop_left' left, List.take_left]

-- A write at the next free byte extends an overlay without disturbing
-- either neighbor. Split at the end of the write inside the reservation.
private theorem grow {before after reserved filled next : Bytes} {pos : Nat}
    (start : before.length + filled.length = pos)
    (fits : filled.length + next.length ≤ reserved.length) :
    write (before ++ overlay reserved filled ++ after) pos next =
      before ++ overlay reserved (filled ++ next) ++ after := by
  have here : (before ++ filled).length = pos :=
    List.length_append.trans start
  have len : next.length ≤ (reserved.drop filled.length).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le' fits
  have skip :
      ((reserved.drop filled.length) ++ after).drop next.length =
        reserved.drop (filled.length + next.length) ++ after := by
    have split := congrArg (fun bs : Bytes => (bs ++ after).drop next.length)
      (List.take_append_drop next.length (reserved.drop filled.length))
    rw [List.append_assoc, List.drop_left' (List.length_take_of_le len),
      List.drop_drop] at split
    exact split.symm
  unfold overlay write
  rw [← List.append_assoc before filled, List.append_assoc (before ++ filled),
    List.take_left' here, ← List.drop_drop, List.drop_left' here, skip,
    List.length_append]
  simp only [List.append_assoc]

private theorem overlay_length {reserved filled : Bytes}
    (h : filled.length ≤ reserved.length) :
    (overlay reserved filled).length = reserved.length := by
  unfold overlay
  rw [List.length_append, List.length_drop, Nat.add_sub_of_le h]

private theorem complete {reserved filled : Bytes}
    (h : reserved.length = filled.length) :
    overlay reserved filled = filled := by
  unfold overlay
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq h), List.append_nil]

theorem start_ok {l : Layout} {old : Bytes} {xs : List Entry}
    (h : Sized l old xs) : StartOK l old xs := by
  have size : l.size = leafSize l.config xs := by
    unfold leafSize payload
    rw [h.count, h.keys, h.values, ← Nat.add_assoc]
    rfl
  have bound : l.size ≤ old.length := size ▸ h.capacity
  have head : 4 ≤ l.keys.base :=
    Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _)
  have keys : l.keys.base ≤ l.values.base := Nat.le_add_right _ _
  have room : l.keys.base ≤ old.length :=
    Nat.le_trans keys (Nat.le_trans (Nat.le_add_right _ _) bound)
  have four := Nat.le_trans head room
  have tag : WriteOK old 0 [1] :=
    write_ok (Nat.le_trans (by decide : 1 ≤ 4) four)
  have header : WriteOK (write old 0 [1]) 2 (little 2 l.count) := by
    apply write_ok
    rw [tag.length, Tree.little_length]
    exact four
  refine ⟨⟨h.count ▸ List.length_pos_iff.mpr h.nonempty, h.narrow⟩,
    ⟨head, keys⟩, size, bound, tag, header, ?_⟩
  intro _
  apply write_ok
  unfold Layout.header Layout.poison
  rw [header.length, tag.length, List.length_replicate, ← Nat.add_assoc]
  exact room

-- Restrict a whole-column budget to a prefix. The bases and the space
-- reserved for *all* items stay fixed as the two prefixes grow.
structure Bounds (a : Column) (n capacity : Nat) (xs : List Bytes) :
    Prop where
  count : xs.length ≤ n
  bytes : xs.flatten.length ≤ a.bytes
  fits : fitsColumn a.width a.base xs
  table : 4 + a.skip + offsetBytes n a.width.isSome ≤ a.base
  data : a.base + a.bytes ≤ capacity

private theorem bounds {l : Layout} {old : Bytes} {xs : List Entry}
    (h : Sized l old xs) :
    Bounds l.keys l.count old.length (xs.map Prod.fst) ∧
    Bounds l.values l.count old.length (xs.map Prod.snd) := by
  have cap := (start_ok h).capacity
  constructor
  · exact ⟨Nat.le_of_eq ((List.length_map _).trans h.count),
      Nat.le_of_eq h.keys, h.keyFits, Nat.le_add_right _ _,
      Nat.le_trans (Nat.le_add_right _ _) cap⟩
  · exact ⟨Nat.le_of_eq ((List.length_map _).trans h.count),
      Nat.le_of_eq h.values, h.valueFits, Nat.le_add_right _ _, cap⟩

private theorem flat_le (xs ys : List Bytes) :
    xs.flatten.length ≤ (xs ++ ys).flatten.length := by
  rw [List.flatten_append, List.length_append]
  exact Nat.le_add_right _ _

private theorem Bounds.left {a : Column} {n cap : Nat} {xs ys : List Bytes}
    (r : Bounds a n cap (xs ++ ys)) : Bounds a n cap xs := by
  have count := r.count
  rw [List.length_append] at count
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) count,
    Nat.le_trans (flat_le _ _) r.bytes, ?_, r.table, r.data⟩
  have fit := r.fits
  cases width : a.width with
  | some w =>
    rw [width] at fit
    exact fun x hx => fit x (List.mem_append.mpr (.inl hx))
  | none =>
    rw [width] at fit
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (flat_le xs ys) a.base) fit

private theorem prefix_bounds {l : Layout} {old : Bytes}
    {xs done rest : List Entry} (h : Sized l old xs)
    (split : xs = done ++ rest) :
    Bounds l.keys l.count old.length (done.map Prod.fst) ∧
    Bounds l.values l.count old.length (done.map Prod.snd) := by
  have both := bounds h
  rw [split, List.map_append, List.map_append] at both
  exact ⟨both.1.left, both.2.left⟩

private theorem Bounds.table_length {a : Column} {l : Layout} {old : Bytes}
    {xs : List Bytes} (r : Bounds a l.count old.length xs) :
    (a.table l old).length = offsetBytes l.count a.width.isSome := by
  unfold Column.table
  cases l.debug with
  | true => exact List.length_replicate
  | false =>
    exact slice_length
      (Nat.le_trans r.table (Nat.le_trans (Nat.le_add_right _ _) r.data))

private def slots (a : Column) (l : Layout) (old : Bytes) (xs : List Bytes) :=
  overlay (a.table l old) (offsets a.width a.base xs)

private noncomputable def body (a : Column) (old : Bytes) (xs : List Bytes) :=
  overlay (a.data old) xs.flatten

private theorem Bounds.slots {a : Column} {l : Layout} {old : Bytes}
    {xs : List Bytes} (r : Bounds a l.count old.length xs) :
    (slots a l old xs).length = offsetBytes l.count a.width.isSome := by
  have len := Bounds.table_length (l := l) r
  apply Eq.trans (overlay_length _) len
  rw [len, Tree.offset_length]
  cases a.width.isSome with
  | true => exact Nat.le_refl _
  | false => exact Nat.mul_le_mul_left 4 r.count

private theorem Bounds.body {a : Column} {n : Nat} {old : Bytes}
    {xs : List Bytes} (r : Bounds a n old.length xs) :
    (body a old xs).length = a.bytes := by
  have len : (a.data old).length = a.bytes := slice_length r.data
  have space := Nat.le_trans r.bytes (Nat.le_of_eq len.symm)
  exact (overlay_length space).trans len

private theorem fixed_bytes {xs : List Bytes} {w : Nat}
    (width : ∀ x, x ∈ xs → x.length = w) :
    xs.flatten.length = w * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, width _ (.head _),
      ih (fun y hy => width y (.tail _ hy)), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

private theorem Bounds.room {a : Column} {n cap : Nat}
    {xs : List Bytes} {x : Bytes} (r : Bounds a n cap (xs ++ [x])) :
    Room a n xs.length (a.base + xs.flatten.length) x := by
  have count := r.count
  have fit := r.fits
  have bytes := r.bytes
  rw [List.length_append, List.length_singleton] at count
  rw [List.flatten_append, List.flatten_singleton, List.length_append] at bytes
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left bytes _
  · cases width : a.width with
    | some w =>
      rw [width] at fit
      have stride := fixed_bytes (w := w) (xs := xs ++ [x]) fit
      rw [List.length_append, List.length_singleton] at stride
      exact ⟨(fit x (List.mem_append.mpr (.inr (.head _)))).symm,
        Nat.le_trans (Nat.le_of_eq stride.symm) r.bytes⟩
    | none =>
      have table := r.table
      rw [width] at table fit
      refine ⟨?_, table, ?_⟩
      · unfold Column.slot
        rw [Nat.add_right_comm 4, Nat.add_assoc, ← Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 count) _
      · change a.base + (xs ++ [x]).flatten.length < 4294967296 at fit
        rw [List.flatten_append, List.flatten_singleton, List.length_append,
          ← Nat.add_assoc] at fit
        exact fit

private theorem ends_append (xs ys : List Bytes) (base : Nat) :
    ends base (xs ++ ys) =
      ends base xs ++ ends (base + xs.flatten.length) ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, ends, ends, ih, List.flatten_cons, List.length_append,
      ← Nat.add_assoc, List.append_assoc]

-- Only use the written prefix. An arbitrary suffix allows the same
-- argument to apply to either table and either payload.
private def Holds (page : Bytes) (pos : Nat) (data : Bytes) : Prop :=
  ∃ rest, page.drop pos = data ++ rest

private theorem slot_after (a : Column) (xs : List Bytes) :
    a.slot xs.length = 4 + a.skip + (ends a.base xs).length := by
  unfold Column.slot
  rw [Tree.ends_length, Nat.add_right_comm]

private theorem read_slot {a : Column} {page x : Bytes} {xs ys : List Bytes}
    (table : Holds page (4 + a.skip) (ends a.base (xs ++ x :: ys)))
    (fit : a.base + xs.flatten.length + x.length < 4294967296) :
    let stop := a.base + xs.flatten.length + x.length
    (page.drop (a.slot xs.length)).take 4 = little 4 stop ∧
      readNat 4 (page.drop (a.slot xs.length)) = stop := by
  let ⟨rest, data⟩ := table
  intro stop
  rw [slot_after, ← List.drop_drop, data, ends_append, List.append_assoc,
    List.drop_left, ends, List.append_assoc]
  exact ⟨List.take_left' (Tree.little_length _ _), Decode.number (w := 4) fit _⟩

private theorem read_item {a : Column} {n cap : Nat} {page : Bytes}
    {xs : List Bytes} (r : Bounds a n cap xs)
    (table : Holds page (4 + a.skip) (offsets a.width a.base xs))
    (data : Holds page a.base xs.flatten) (i : Nat) (x : Bytes)
    (atIndex : xs[i]? = some x) :
    let start := a.pos xs i
    let stop := start + x.length
    Room a n i start x ∧ a.endAt page i = stop ∧
    (page.drop start).take x.length = x ∧
    (a.width = none → (page.drop (a.slot i)).take 4 = little 4 stop ∧
      readNat 4 (page.drop (a.slot i)) = stop) := by
  let ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp atIndex
  let prev := xs.take i
  let rest := xs.drop (i + 1)
  have len : prev.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have split : xs = prev ++ x :: rest := by
    have s := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons hi, hx] at s
    exact s.symm
  rw [split] at r table data
  have upto : Bounds a n cap (prev ++ [x]) := by
    apply Bounds.left (ys := rest)
    rw [List.append_assoc]
    exact r
  have room := upto.room
  have payload :
      (page.drop (a.base + prev.flatten.length)).take x.length = x := by
    let ⟨_, shape⟩ := data
    rw [← List.drop_drop, shape, List.flatten_append, List.append_assoc,
      List.drop_left, List.flatten_cons, List.append_assoc, List.take_left]
  intro start stop
  rw [← len]
  have slot : a.width = none →
      (page.drop (a.slot prev.length)).take 4 = little 4 stop ∧
      readNat 4 (page.drop (a.slot prev.length)) = stop := by
    intro width
    have fit := room.2.2
    rw [width] at table fit
    exact read_slot (a := a) table fit.2.2
  refine ⟨room, ?_, payload, slot⟩
  unfold Column.endAt
  cases width : a.width with
  | none => exact (slot width).2
  | some w =>
    have fits := upto.fits
    rw [width] at fits
    have stride := fixed_bytes (w := w) (xs := prev ++ [x]) fits
    rw [List.length_append, List.length_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at stride
    change a.base + w * (prev.length + 1) =
      a.base + prev.flatten.length + x.length
    rw [← stride, Nat.add_assoc]

private theorem indexed {a : Column} {n : Nat} {page : Bytes}
    {xs : List Bytes} (r : Bounds a n page.length xs)
    (table : Holds page (4 + a.skip) (offsets a.width a.base xs))
    (data : Holds page a.base xs.flatten) : Indexed a n page xs := by
  have item := read_item r table data
  have cursor : ∀ i, i ≤ xs.length → a.cursor page i = a.pos xs i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have endEq := (item i _ (List.getElem?_eq_getElem hi)).2.1
      rw [Column.cursor, endEq]
      unfold Column.pos
      rw [List.take_succ_eq_append_getElem hi, List.flatten_append,
        List.flatten_singleton, List.length_append, Nat.add_assoc]
  refine ⟨r.data, cursor, ?_, item⟩
  intro i j ij hj
  have le := Nat.succ_le_succ ij
  have small := flat_le ((xs.take (j + 1)).take (i + 1))
    ((xs.take (j + 1)).drop (i + 1))
  rw [List.take_append_drop, List.take_take, Nat.min_eq_left le] at small
  change a.cursor page (i + 1) ≤ a.cursor page (j + 1)
  rw [cursor _ (Nat.le_trans le hj), cursor _ hj]
  exact Nat.add_le_add_left small _

private theorem contains {before reserved filled : Bytes} {pos : Nat}
    (len : before.length = pos) (after : Bytes) :
    Holds (before ++ overlay reserved filled ++ after) pos filled := by
  rw [List.append_assoc]
  unfold Holds
  rw [List.drop_left' len, overlay, List.append_assoc]
  exact ⟨_, rfl⟩

private def headerBytes (l : Layout) (old : Bytes) :=
  [1, pad old] ++ little 2 l.count

-- A column always occupies its full reservation. These lengths also
-- hold midway through an append, when only the key has been written.
private theorem boundaries {l : Layout} {old : Bytes} {ks vs : List Bytes}
    (rk : Bounds l.keys l.count old.length ks)
    (rv : Bounds l.values l.count old.length vs) :
    let head := headerBytes l old
    let kt := slots l.keys l old ks
    let vt := slots l.values l old vs
    let k := body l.keys old ks
    (head ++ kt).length = 4 + l.values.skip ∧
    (head ++ kt ++ vt).length = l.keys.base ∧
    (head ++ kt ++ vt ++ k).length = l.values.base := by
  dsimp only
  simp only [List.length_append, Bounds.slots (l := l) rk,
    Bounds.slots (l := l) rv, rk.body]
  exact ⟨rfl, rfl, rfl⟩

private theorem of_snapshot {l : Layout} {old : Bytes}
    {done : List Entry} {s : State} (narrow : l.count < 65536)
    (both : Bounds l.keys l.count old.length (done.map Prod.fst) ∧
      Bounds l.values l.count old.length (done.map Prod.snd))
    (count : s.written = done.length)
    (len : s.page.length = old.length) (shape : s.page = snapshot l old done) :
    Prefix l old done s := by
  let ks := done.map Prod.fst
  let vs := done.map Prod.snd
  let head := headerBytes l old
  let kt := slots l.keys l old ks
  let vt := slots l.values l old vs
  let k := body l.keys old ks
  let v := body l.values old vs
  let tail := old.drop l.size
  let ⟨rk, rv⟩ := both
  let ⟨vtable, kdata, vdata⟩ := boundaries rk rv
  change s.page = head ++ kt ++ vt ++ k ++ v ++ tail at shape
  refine ⟨count, len, shape, ?_, ?_, ?_⟩
  · rw [shape]
    unfold head headerBytes
    simp only [List.append_assoc]
    exact Decode.number (w := 2) narrow _
  · apply indexed
    · rw [len]
      exact rk
    · rw [shape, List.append_assoc (head ++ kt ++ vt ++ k),
        List.append_assoc (head ++ kt ++ vt), List.append_assoc (head ++ kt)]
      exact contains (before := head) rfl _
    · rw [shape, List.append_assoc (head ++ kt ++ vt ++ k)]
      exact contains kdata _
  · apply indexed
    · rw [len]
      exact rv
    · rw [shape, List.append_assoc (head ++ kt ++ vt ++ k),
        List.append_assoc (head ++ kt ++ vt)]
      exact contains vtable _
    · rw [shape]
      exact contains vdata _

private theorem header_eq (l : Layout) (old : Bytes) (h : 4 ≤ old.length) :
    l.header old = headerBytes l old ++ old.drop 4 := by
  cases old with
  | nil => cases h
  | cons _ rest =>
    cases rest with
    | nil => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 4) h)
    | cons _ _ => rfl

private theorem split_at (page : Bytes) (start n : Nat) :
    (page.drop start).take n ++ page.drop (start + n) = page.drop start := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem empty_offsets (w : Option Nat) (pos : Nat) :
    offsets w pos [] = [] := by
  cases w <;> rfl

private theorem empty_snapshot (l : Layout) (old : Bytes) :
    snapshot l old [] = headerBytes l old ++ l.keys.table l old ++
      l.values.table l old ++ old.drop l.keys.base := by
  simp only [snapshot, List.map_nil, empty_offsets, List.flatten_nil,
    overlay, List.length_nil, List.drop_zero, List.nil_append]
  let t := headerBytes l old ++ l.keys.table l old ++ l.values.table l old
  change t ++ (old.drop l.keys.base).take l.keyBytes ++
    (old.drop l.values.base).take l.valueBytes ++
    old.drop (l.values.base + l.valueBytes) = t ++ old.drop l.keys.base
  rw [List.append_assoc, split_at, List.append_assoc]
  exact congrArg (t ++ ·) (split_at old l.keys.base l.keyBytes)

-- The debug loop fills exactly the contiguous pair of reserved tables.
-- In release mode these tables still contain the original bytes.
theorem new_bytes (l : Layout) (old : Bytes) (h : 4 ≤ old.length) :
    (l.new old).page = snapshot l old [] := by
  let nk := offsetBytes l.count l.config.keyWidth.isSome
  let nv := offsetBytes l.count l.config.valueWidth.isSome
  have len : (headerBytes l old).length = 4 := rfl
  rw [empty_snapshot]
  unfold Layout.new Column.table
  dsimp only
  rw [header_eq l old h]
  cases flag : l.debug with
  | false =>
    change headerBytes l old ++ old.drop 4 =
      headerBytes l old ++ (old.drop 4).take nk ++
      (old.drop (4 + nk)).take nv ++ old.drop (4 + nk + nv)
    rw [List.append_assoc (headerBytes l old ++ _), split_at, List.append_assoc,
      split_at]
  | true =>
    change write (headerBytes l old ++ old.drop 4) 4 l.poison =
      headerBytes l old ++ List.replicate nk 255 ++ List.replicate nv 255 ++
        old.drop (4 + nk + nv)
    unfold write Layout.poison
    rw [List.take_left' len, ← List.drop_drop, List.drop_left' len,
      List.drop_drop, List.length_replicate,
      List.append_assoc (headerBytes l old) (List.replicate nk 255),
      List.replicate_append_replicate, ← Nat.add_assoc]

theorem new_prefix {l : Layout} {old : Bytes} {xs : List Entry}
    (h : Sized l old xs) : Prefix l old [] (l.new old) := by
  have ready := start_ok h
  have four := Nat.le_trans ready.tables.1
    (Nat.le_trans ready.tables.2
      (Nat.le_trans (Nat.le_add_right _ _) ready.capacity))
  apply of_snapshot h.narrow (prefix_bounds h (rest := xs) rfl) rfl _
    (new_bytes l old four)
  have len := ready.header.length.trans ready.tag.length
  unfold Layout.new
  dsimp only
  cases flag : l.debug with
  | false => exact len
  | true => exact (ready.poison flag).length.trans len

private theorem mark_step {l : Layout} {old : Bytes} {a : Column}
    {xs : List Bytes} {x : Bytes}
    (r : Bounds a l.count old.length (xs ++ [x]))
    (before after : Bytes) (start : before.length = 4 + a.skip) :
    a.mark (before ++ slots a l old xs ++ after) xs.length
        (a.base + xs.flatten.length + x.length) =
      before ++ slots a l old (xs ++ [x]) ++ after := by
  unfold Column.mark slots offsets
  cases width : a.width with
  | some _ => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [ends_append, ends, ends, List.append_nil]
    apply grow
    · rw [start, slot_after]
    · have count := r.count
      have len := Bounds.table_length (l := l) r
      rw [List.length_append, List.length_singleton] at count
      rw [width] at len
      rw [len, Tree.ends_length, Tree.little_length, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left 4 count

-- In the key case the gap is the value table. In the value case it is
-- the key data, which already contains this entry's key.
private theorem emit_step {l : Layout} {old : Bytes} {a : Column}
    {xs : List Bytes} {x : Bytes}
    (r : Bounds a l.count old.length (xs ++ [x]))
    (before gap after : Bytes) (start : before.length = 4 + a.skip)
    (base : (before ++ slots a l old (xs ++ [x]) ++ gap).length = a.base) :
    a.emit (before ++ slots a l old xs ++ gap ++ body a old xs ++ after)
        xs.length (a.base + xs.flatten.length) x =
      before ++ slots a l old (xs ++ [x]) ++ gap ++
        body a old (xs ++ [x]) ++ after := by
  unfold Column.emit
  rw [List.append_assoc (before ++ slots a l old xs ++ gap),
    List.append_assoc (before ++ slots a l old xs),
    mark_step r before _ start, ← List.append_assoc, ← List.append_assoc]
  unfold body
  rw [List.flatten_append, List.flatten_singleton]
  apply grow
  · rw [base]
  · have space := r.bytes
    rw [List.flatten_append, List.flatten_singleton,
      List.length_append] at space
    unfold Column.data
    rw [slice_length r.data]
    exact space

private theorem mark_length {a : Column} {page : Bytes} {i stop : Nat}
    (h : a.width = none → WriteOK page (a.slot i) (little 4 stop)) :
    (a.mark page i stop).length = page.length := by
  unfold Column.mark
  cases width : a.width with
  | some _ => rfl
  | none => exact (h width).length

theorem EmitOK.length {a : Column} {page x : Bytes} {i pos : Nat}
    (h : EmitOK a page i pos x) :
    (a.emit page i pos x).length = page.length :=
  h.2.length.trans (mark_length h.1)

theorem emit_bounded {a : Column} {page x : Bytes} {i pos : Nat}
    (slot : a.width = none → a.slot i + 4 ≤ page.length)
    (data : pos + x.length ≤ page.length) :
    EmitOK a page i pos x := by
  have mark : a.width = none →
      WriteOK page (a.slot i) (little 4 (pos + x.length)) := by
    intro width
    apply write_ok
    rw [Tree.little_length]
    exact slot width
  refine ⟨mark, write_ok ?_⟩
  rw [mark_length mark]
  exact data

private theorem emit_ok {a : Column} {page x : Bytes} {n i pos : Nat}
    (r : Room a n i pos x) (budget : a.base + a.bytes ≤ page.length) :
    EmitOK a page i pos x := by
  refine emit_bounded ?_ (Nat.le_trans r.2.1 budget)
  intro width
  have bound := r.2.2
  rw [width] at bound
  exact Nat.le_trans bound.1 (Nat.le_trans bound.2.1
    (Nat.le_trans (Nat.le_add_right _ _) budget))

theorem Indexed.next {a : Column} {n : Nat} {page : Bytes}
    {xs : List Bytes} {i : Nat} (r : Indexed a n page xs)
    (len : xs.length = i) :
    a.cursor page i = a.base + xs.flatten.length := by
  rw [← len, r.cursor _ (Nat.le_refl _), Column.pos, List.take_length]

private theorem append_bytes {l : Layout} {old : Bytes}
    {done : List Entry} {s : State} {e : Entry} (p : Prefix l old done s)
    (rk : Bounds l.keys l.count old.length (done.map Prod.fst ++ [e.1]))
    (rv : Bounds l.values l.count old.length (done.map Prod.snd ++ [e.2])) :
    (l.append s e).page = snapshot l old (done ++ [e]) := by
  let ks := done.map Prod.fst
  let vs := done.map Prod.snd
  let head := headerBytes l old
  let kt := slots l.keys l old (ks ++ [e.1])
  let vt := slots l.values l old vs
  let k := body l.keys old (ks ++ [e.1])
  let v := body l.values old vs
  let tail := old.drop l.size
  let ⟨vtable, _, vdata⟩ := boundaries rk rv
  have kdata := (boundaries rk rv.left).2.1
  have key := emit_step rk head vt (v ++ tail) rfl kdata
  have value := emit_step rv (head ++ kt) k tail vtable vdata
  rw [List.length_map, ← List.append_assoc _ v tail,
    ← List.append_assoc _ v tail] at key
  rw [List.length_map] at value
  unfold Layout.append
  dsimp only
  rw [p.count, p.keys.next (List.length_map _),
    p.values.next (List.length_map _), p.bytes]
  simp only [snapshot, List.map_append, List.map_singleton]
  exact (congrArg (fun pg =>
    l.values.emit pg done.length (l.values.base + vs.flatten.length) e.2)
    key).trans value

-- Only the rows through this call need representable ends. Keep the
-- reservations for the complete request, including all later rows.
theorem append_bounded {l : Layout} {old : Bytes}
    {done : List Entry} {s : State} {e : Entry}
    (narrow : l.count < 65536)
    (both : Bounds l.keys l.count old.length ((done ++ [e]).map Prod.fst) ∧
      Bounds l.values l.count old.length ((done ++ [e]).map Prod.snd))
    (p : Prefix l old done s) :
    AppendOK l s e ∧ Prefix l old (done ++ [e]) (l.append s e) := by
  have boundsNext := both
  simp only [List.map_append, List.map_singleton] at both
  let ⟨rk, rv⟩ := both
  have count := rk.count
  rw [List.length_append, List.length_singleton, List.length_map] at count
  have key := rk.room
  have value := rv.room
  rw [List.length_map] at key value
  have k := emit_ok key p.keys.budget
  have v := emit_ok value (page :=
    l.keys.emit s.page done.length
      (l.keys.base + (done.map Prod.fst).flatten.length) e.1)
    (k.length.symm ▸ p.values.budget)
  constructor
  · unfold AppendOK
    dsimp only
    rw [p.count, p.keys.next (List.length_map _),
      p.values.next (List.length_map _)]
    exact ⟨count, key, value, Nat.sub_le_iff_le_add'.mpr key.2.1, k, v⟩
  · refine of_snapshot narrow boundsNext ?_ ?_ (append_bytes p rk rv)
    · change s.written + 1 = _
      rw [p.count, List.length_append, List.length_singleton]
    · unfold Layout.append
      dsimp only
      rw [p.count, p.keys.next (List.length_map _),
        p.values.next (List.length_map _)]
      exact v.length.trans (k.length.trans p.length)

theorem append_prefix {l : Layout} {old : Bytes}
    {xs done rest : List Entry} {s : State} {e : Entry}
    (h : Sized l old xs) (split : xs = done ++ e :: rest)
    (p : Prefix l old done s) :
    AppendOK l s e ∧ Prefix l old (done ++ [e]) (l.append s e) := by
  have cut : xs = (done ++ [e]) ++ rest := by
    rw [List.append_assoc]
    exact split
  exact append_bounded h.narrow (prefix_bounds h cut) p

private theorem advance {l : Layout} {old : Bytes}
    {xs done rest : List Entry} {s : State} (h : Sized l old xs)
    (more : List Entry) (p : Prefix l old done s)
    (split : xs = (done ++ more) ++ rest) :
    Prefix l old (done ++ more) (more.foldl l.append s) := by
  induction more generalizing done s with
  | nil =>
    rw [List.append_nil]
    exact p
  | cons e more ih =>
    have cut : xs = done ++ e :: (more ++ rest) := by
      rw [List.append_assoc] at split
      exact split
    have next := (append_prefix h cut p).2
    have result := ih next (by rw [List.append_assoc done [e]]; exact split)
    rw [List.append_assoc done [e]] at result
    exact result

theorem build_prefix {l : Layout} {old : Bytes} {xs done rest : List Entry}
    (h : Sized l old xs) (split : xs = done ++ rest) :
    Prefix l old done (l.build old done) :=
  advance (rest := rest) h done (new_prefix h) split

private theorem full_slots {l : Layout} {old : Bytes} {a : Column}
    {xs : List Bytes} (r : Bounds a l.count old.length xs)
    (count : xs.length = l.count) :
    slots a l old xs = offsets a.width a.base xs := by
  apply complete
  rw [Bounds.table_length (l := l) r, Tree.offset_length, count]

private theorem full_body {old : Bytes} {a : Column} {n : Nat}
    {xs : List Bytes} (r : Bounds a n old.length xs)
    (bytes : xs.flatten.length = a.bytes) :
    body a old xs = xs.flatten := by
  apply complete
  exact (slice_length r.data).trans bytes.symm

private theorem full_snapshot {l : Layout} {old : Bytes} {xs : List Entry}
    (h : Sized l old xs) :
    snapshot l old xs =
      image l.config (pad old) xs ++ old.drop (leafSize l.config xs) := by
  let ⟨rk, rv⟩ := bounds h
  let ks := xs.map Prod.fst
  let vs := xs.map Prod.snd
  change headerBytes l old ++ slots l.keys l old ks ++
    slots l.values l old vs ++ body l.keys old ks ++ body l.values old vs ++
    old.drop l.size = _
  rw [full_slots rk ((List.length_map _).trans h.count),
    full_slots rv ((List.length_map _).trans h.count),
    full_body rk h.keys, full_body rv h.values, (start_ok h).size]
  unfold image
  dsimp only
  rw [h.keys, h.count]
  rfl

theorem finish {l : Layout} {old : Bytes} {xs : List Entry} {s : State}
    (h : Sized l old xs) (p : Prefix l old xs s) :
    Finished l old xs s := by
  have count := p.count.trans h.count
  have positive := (start_ok h).count.1
  have last := p.keys.next ((List.length_map _).trans h.count)
  have shape := p.bytes.trans (full_snapshot h)
  refine ⟨count, ⟨positive, ?_⟩, shape, ?_⟩
  · rw [h.keys] at last
    change l.keys.cursor s.page (l.count - 1 + 1) = l.values.base
    rw [Nat.sub_add_cancel positive]
    exact last
  · intro db page valid size allocated small stored
    have placedHere : placed l.config db page xs := by
      refine ⟨?_, ?_, pad old, valid, size, old.drop (leafSize l.config xs),
        stored.trans (congrArg some shape), ?_, ?_⟩
      · rw [h.count]
        exact h.keyFits
      · rw [h.count, h.keys]
        exact h.valueFits
      · rw [← shape, p.length, allocated]
      · rw [← shape, p.length]
        exact small
    refine ⟨placedHere, ?_⟩
    intro sorted
    have live : leaf l.config db page xs :=
      ⟨h.nonempty, h.count.symm ▸ h.narrow, sorted, placedHere⟩
    exact ⟨live, Decode.leaf live⟩

theorem law : BuildLaw := by
  intro l old xs h
  refine ⟨start_ok h, fun _ _ eq => build_prefix h eq,
    fun _ _ _ _ eq p => append_prefix h eq p, ?_⟩
  exact finish h (build_prefix h (List.append_nil xs).symm)

end LeafBuild
