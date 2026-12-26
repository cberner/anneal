-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafEditSpec
import Tree
import Decode

namespace LeafEdit
open Spec

-- The positions lemma relates raw reads to the rows. The shift lemmas
-- handle interleaved end updates, then the move lemmas rearrange live
-- bytes. The final theorem applies both edit laws to a search result.

def keys (xs : List Entry) := xs.map Prod.fst
def vals (xs : List Entry) := xs.map Prod.snd

private theorem keys_append (l r : List Entry) :
    keys (l ++ r) = keys l ++ keys r := List.map_append

private theorem vals_append (l r : List Entry) :
    vals (l ++ r) = vals l ++ vals r := List.map_append

private theorem keys_cons (k v : Bytes) (r : List Entry) :
    keys ((k, v) :: r) = k :: keys r := rfl

private theorem vals_cons (k v : Bytes) (r : List Entry) :
    vals ((k, v) :: r) = v :: vals r := rfl

noncomputable def valueBase (c : Config) (xs : List Entry) :=
  keyStart c xs.length + (keys xs).flatten.length

def header (pad : BitVec 8) (n : Nat) := [1, pad] ++ little 2 n

theorem header_length (pad : BitVec 8) (n : Nat) :
    (header pad n).length = 4 := rfl

theorem size_eq (c : Config) (xs : List Entry) :
    leafSize c xs = valueBase c xs + (vals xs).flatten.length :=
  (Nat.add_assoc _ _ _).symm

theorem image_eq (c : Config) (pad : BitVec 8) (xs : List Entry) :
    image c pad xs = header pad xs.length ++
      offsets c.keyWidth (keyStart c xs.length) (keys xs) ++
      offsets c.valueWidth (valueBase c xs) (vals xs) ++
      (keys xs).flatten ++ (vals xs).flatten := rfl

private theorem fixed_take {w : Nat} {xs : List Bytes}
    (h : ∀ x, x ∈ xs → x.length = w) {i : Nat} (hi : i ≤ xs.length) :
    (xs.take i).flatten.length = w * i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => cases hi
    | cons x xs =>
      rw [List.take_succ_cons, List.flatten_cons, List.length_append,
        h x (.head _), ih (fun y hy => h y (.tail _ hy))
          (Nat.le_of_succ_le_succ hi), Nat.mul_succ, Nat.add_comm]

private theorem read_ends {xs : List Bytes} {base i : Nat}
    (h : base + xs.flatten.length < 4294967296) (hi : i < xs.length)
    (tail : Bytes) :
    readNat 4 ((ends base xs ++ tail).drop (4 * i)) =
      bytePos base xs (i + 1) := by
  induction xs generalizing i base with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at h
    rw [ends, List.append_assoc]
    cases i with
    | zero =>
      rw [Nat.mul_zero, List.drop_zero, Decode.number (w := 4)
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)]
      simp only [bytePos, List.take_succ_cons, List.take_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm _ 4, ← List.drop_drop,
        List.drop_left' (Tree.little_length _ _),
        ih h (Nat.lt_of_succ_lt_succ hi)]
      unfold bytePos
      rw [List.take_succ_cons, List.flatten_cons, List.length_append,
        Nat.add_assoc]

theorem boundary_eq {w : Option Nat} {base i : Nat} {xs : List Bytes}
    (h : fitsColumn w base xs) (hi : i ≤ xs.length) (head tail : Bytes) :
    boundary w head.length base (head ++ offsets w base xs ++ tail) i =
      bytePos base xs i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases w with
    | some width =>
      change base + width * (i + 1) = base + (xs.take (i + 1)).flatten.length
      rw [fixed_take h hi]
    | none =>
      change readNat 4 ((head ++ ends base xs ++ tail).drop
        (head.length + 4 * i)) = _
      rw [List.append_assoc, ← List.drop_drop, List.drop_left]
      exact read_ends h hi tail

private theorem read_count {xs : List Entry} (c : Config) (pad : BitVec 8)
    (tail : Bytes) (h : xs.length < 65536) :
    count (image c pad xs ++ tail) = xs.length := by
  unfold count image
  simp only [List.append_assoc]
  exact Decode.number (w := 2) h _

-- Recover every cut, including the cut past the last row. The count and
-- positions used by the edits come directly from the input bytes.
theorem positions {c : Config} {s : Store} {p : Page} {page : Bytes}
    {xs : List Entry} (h : leaf c s p xs) (hp : s p = some page) :
    count page = xs.length ∧ total c page = leafSize c xs ∧
    leafSize c xs ≤ page.length ∧
    ∀ i, i ≤ xs.length →
      keyAt c page i = bytePos (keyStart c xs.length) (keys xs) i ∧
      valueAt c page i = valuePos c xs i := by
  let ⟨_, hn, _, hk, hv, pad, _, _, tail, data, _⟩ := h
  have pageEq := Option.some.inj (hp.symm.trans data)
  subst page
  let head := header pad xs.length
  let kt := offsets c.keyWidth (keyStart c xs.length) (keys xs)
  let vt := offsets c.valueWidth (valueBase c xs) (vals xs)
  let rest := (keys xs).flatten ++ (vals xs).flatten ++ tail
  have headLen : (head ++ kt).length = valueTable c xs.length := by
    unfold kt keys
    rw [List.length_append, Tree.offset_length, List.length_map]
    rfl
  have n := read_count c pad tail hn
  have k (i : Nat) (hi : i ≤ xs.length) :
      keyAt c (image c pad xs ++ tail) i =
        bytePos (keyStart c xs.length) (keys xs) i := by
    have hki : i ≤ (keys xs).length := by rw [keys, List.length_map]; exact hi
    have eq := boundary_eq hk hki head (vt ++ rest)
    unfold keyAt
    rw [n, image_eq]
    simp only [rest, List.append_assoc] at eq ⊢
    exact eq
  have kLast := k xs.length (Nat.le_refl _)
  rw [bytePos, List.take_of_length_le
    (show (keys xs).length ≤ xs.length from Nat.le_of_eq (List.length_map _))]
    at kLast
  have v (i : Nat) (hi : i ≤ xs.length) :
      valueAt c (image c pad xs ++ tail) i = valuePos c xs i := by
    have hvi : i ≤ (vals xs).length := by rw [vals, List.length_map]; exact hi
    have eq := boundary_eq hv hvi (head ++ kt) rest
    rw [headLen] at eq
    unfold valueAt
    rw [n, kLast, image_eq]
    simp only [rest, List.append_assoc] at eq ⊢
    exact eq
  refine ⟨n, ?_, ?_, fun i hi => ⟨k i hi, v i hi⟩⟩
  · unfold total
    rw [n, v _ (Nat.le_refl _), valuePos, bytePos,
      List.take_of_length_le (Nat.le_of_eq (List.length_map _)), size_eq]
    rfl
  · rw [List.length_append, Tree.image_length]
    exact Nat.le_add_right _ _

-- The original count fixes both slot addresses. Each update preserves
-- the count (update_slot). Absent tables impose no four-byte read.
theorem table_bounds {c : Config} {s : Store} {p : Page} {page : Bytes}
    {xs : List Entry} {i : Nat} (h : leaf c s p xs) (hp : s p = some page)
    (hi : i < count page) :
    let n := count page
    let a := 4 + 4 * i
    let b := valueTable c n + 4 * i
    4 ≤ a ∧ 4 ≤ b ∧ valueTable c n ≤ keyStart c n ∧
      keyStart c n ≤ total c page ∧ total c page ≤ page.length ∧
      (c.keyWidth = none → a + 4 ≤ valueTable c n ∧
        keyAt c page (i + 1) = readNat 4 (page.drop a)) ∧
      (c.valueWidth = none → b + 4 ≤ keyStart c n ∧
        valueAt c page (i + 1) = readNat 4 (page.drop b)) := by
  intro n a b
  let ⟨num, used, cap, _⟩ := positions h hp
  have room (base : Nat) : base + 4 * i + 4 ≤ base + 4 * n := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  have start : keyStart c n ≤ total c page := by
    unfold n
    rw [num, used, leafSize]
    exact Nat.le_add_right _ _
  refine ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _), Nat.le_add_right _ _, start, ?_, ?_, ?_⟩
  · rw [used]
    exact cap
  · intro var
    unfold valueTable keyAt
    rw [var, boundary]
    exact ⟨room 4, rfl⟩
  · intro var
    unfold keyStart valueAt
    rw [var, boundary]
    exact ⟨room (valueTable c n), rfl⟩

theorem value_start (c : Config) (l r : List Entry) :
    valuePos c (l ++ r) l.length =
      valueBase c (l ++ r) + (vals l).flatten.length := by
  unfold valuePos bytePos
  rw [List.map_append (f := Prod.snd), List.take_left' (List.length_map _)]
  rfl

private theorem take_sum {α : Type} {xs : List α} {i j : Nat} :
    xs.take (i + j) = xs.take i ++ (xs.drop i).take j := by
  have split := List.take_append_drop i (xs.take (i + j))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at split
  rw [List.take_drop]
  exact split.symm

theorem value_stop (c : Config) (l r : List Entry) (k v : Bytes) :
    let xs := l ++ (k, v) :: r
    valuePos c xs (l.length + 1) = valuePos c xs l.length + v.length ∧
    leafSize c xs = valuePos c xs l.length + v.length +
      (vals r).flatten.length := by
  dsimp only
  rw [value_start, size_eq]
  constructor
  · unfold valuePos bytePos
    rw [List.map_append (f := Prod.snd), take_sum,
      List.take_left' (List.length_map _), List.drop_left' (List.length_map _),
      List.flatten_append]
    simp only [valueBase, keys, vals, List.map_cons, List.take_succ_cons,
      List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, Nat.add_assoc]
  · unfold vals
    rw [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]

private theorem cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

private theorem add_delta (pos old new : Nat) :
    Int.ofNat (pos + old) + delta old new = Int.ofNat (pos + new) := by
  simp only [delta, cast, Int.natCast_add]
  rw [← Int.add_sub_assoc, Int.add_right_comm, Int.add_sub_cancel]

theorem replace_guard {used capacity old new : Nat}
    (cap : used ≤ capacity) (present : old ≤ used) :
    (used - old + new < 4294967296 ∧
      delta old new ≤ Int.ofNat (capacity - used)) ↔
    used + new ≤ capacity + old ∧ used + new < 4294967296 + old := by
  have size : used - old + new + old = used + new := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel present]
  have room : delta old new ≤ Int.ofNat (capacity - used) ↔
      used + new ≤ capacity + old := by
    simp only [delta, cast]
    rw [← Int.add_le_add_iff_right (↑old), Int.sub_add_cancel,
      ← Int.natCast_add, Int.ofNat_le, ← Nat.add_le_add_iff_left (n := used),
      ← Nat.add_assoc, Nat.add_sub_of_le cap]
  rw [room, ← Nat.add_lt_add_iff_right (k := old), size, and_comm]

theorem space_law : SpaceLaw := by
  constructor
  · intro c s p page l r k old v xs h hp
    let ⟨_, used, cap, cut⟩ := positions h hp
    have hi : l.length + 1 ≤ xs.length := by
      rw [show xs = l ++ (k, old) :: r from rfl, List.length_append,
        List.length_cons]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
    have start := (cut l.length (Nat.le_of_succ_le hi)).2
    have stop := (cut _ hi).2
    let ⟨step, last⟩ := value_stop c l r k old
    unfold sufficientReplace replaceSpace
    rw [used, start, stop, step, Nat.add_sub_cancel_left]
    apply replace_guard cap
    rw [last]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · intro c s p page l r k v xs h hp
    let ⟨n, used, cap, _⟩ := positions h hp
    unfold sufficientInsert insertSpace
    rw [n, used]
    have len : xs.length = l.length + r.length := List.length_append
    have large : xs.length ≤ l.length ↔ r = [] := by
      rw [len, ← List.length_eq_zero_iff]
      exact ⟨fun hle => Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hle),
        fun eq => by rw [eq, Nat.add_zero]; exact Nat.le_refl _⟩
    have need : leafSize c xs + (k.length + v.length + extra c) =
        leafSize c xs + extra c + k.length + v.length := by
      rw [Nat.add_comm (k.length + v.length), ← Nat.add_assoc, ← Nat.add_assoc]
    dsimp only
    rw [Nat.le_sub_iff_add_le cap, Nat.add_comm _ (leafSize c xs), need]
    simp only [large]
    exact ⟨fun ⟨limit, policy, small, fits⟩ => ⟨⟨limit, fits, small⟩, policy⟩,
      fun ⟨⟨limit, fits, small⟩, policy⟩ => ⟨limit, policy, small, fits⟩⟩

-- A target whose signed range covers the page can represent the lengths,
-- the delta and the sum. Setting old to zero covers insertion increments.
theorem delta_in_page {old new x used capacity : Nat}
    (lo : old ≤ x) (hi : x ≤ used) (cap : used ≤ capacity)
    (room : used + new ≤ capacity + old) :
    let d := delta old new
    let y := Int.ofNat x + d
    old ≤ capacity ∧ new ≤ capacity ∧ x ≤ capacity ∧
    -Int.ofNat capacity ≤ d ∧ d ≤ Int.ofNat capacity ∧
    0 ≤ y ∧ y ≤ Int.ofNat capacity ∧ y.toNat = x - old + new := by
  have sum := add_delta (x - old) old new
  rw [Nat.sub_add_cancel lo] at sum
  have bound : x - old + new ≤ capacity := by
    apply Nat.le_of_add_le_add_right (b := old)
    rw [Nat.add_right_comm, Nat.sub_add_cancel lo]
    exact Nat.le_trans (Nat.add_le_add_right hi _) room
  have present := Nat.le_trans hi cap
  have oldFits := Nat.le_trans lo present
  have newFits := Nat.le_trans (Nat.le_add_left _ _) bound
  dsimp only
  rw [sum]
  refine ⟨oldFits, newFits, present, ?_, ?_, Int.natCast_nonneg _,
    Int.ofNat_le.mpr bound, rfl⟩
  · exact Int.le_trans (Int.neg_le_neg (Int.ofNat_le.mpr oldFits))
      (Int.le_add_of_nonneg_left (Int.natCast_nonneg _))
  · exact Int.le_trans (Int.sub_le_self _ (Int.natCast_nonneg _))
      (Int.ofNat_le.mpr newFits)

-- The u32 bound holds separately from the machine's signed range.
theorem signed_delta {old new x used : Nat}
    (lo : old ≤ x) (hi : x ≤ used) (fits : used < 4294967296)
    (room : used + new < 4294967296 + old) :
    let d := delta old new
    let y := Int.ofNat x + d
    (-4294967296 : Int) < d ∧ d < 4294967296 ∧ 0 ≤ y ∧ y < 4294967296 ∧
    y.toNat = x - old + new ∧
    (BitVec.ofNat 32 y.toNat).toNat = x - old + new := by
  have cap : used ≤ 4294967295 := Nat.le_of_lt_succ fits
  have space : used + new ≤ 4294967295 + old := by
    apply Nat.le_of_lt_succ
    rw [← Nat.succ_add]
    exact room
  let ⟨_, _, _, down, up, pos, last, same⟩ := delta_in_page lo hi cap space
  have limit : Int.ofNat 4294967295 < (4294967296 : Int) := by decide
  have small := Int.lt_of_le_of_lt last limit
  refine ⟨Int.lt_of_lt_of_le (Int.neg_lt_neg limit) down,
    Int.lt_of_le_of_lt up limit, pos, small, same, ?_⟩
  exact (Nat.mod_eq_of_lt ((Int.toNat_lt pos).mpr small)).trans same

theorem write_segment (pre old new rest : Bytes)
    (same : new.length = old.length) :
    write (pre ++ old ++ rest) pre.length new = pre ++ new ++ rest := by
  unfold write
  rw [List.append_assoc pre old rest, List.take_left, ← List.drop_drop,
    List.drop_left, same, List.drop_left]

private theorem take_prefix {pre rest : Bytes} {n : Nat}
    (le : n ≤ pre.length) : (pre ++ rest).take n = pre.take n := by
  have same := List.take_take (i := n) (j := pre.length) (l := pre ++ rest)
  rw [List.take_left, Nat.min_eq_left le] at same
  exact same.symm

theorem read_take (w : Nat) (bs : Bytes) :
    readNat w (bs.take w) = readNat w bs := by
  induction w generalizing bs with
  | zero => rfl
  | succ w ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.take_succ_cons, readNat, readNat, ih]

-- update_value_end rereads the count after earlier writes. A slot stays
-- in bounds and its signed sum reads back exactly, even on a page whose
-- other slots have already changed. The end lemmas supply the sum bounds.
theorem update_slot {page : Bytes} {pos : Nat} {d : Int}
    (lo : 4 ≤ pos) (hi : pos + 4 ≤ page.length)
    (ok : let y := Int.ofNat (readNat 4 (page.drop pos)) + d
          0 ≤ y ∧ y < 4294967296) :
    let y := Int.ofNat (readNat 4 (page.drop pos)) + d
    let out := write page pos (little 4 y.toNat)
    updateEnd none pos d page = some out ∧ out.length = page.length ∧
      count out = count page ∧ readNat 4 (out.drop pos) = y.toNat := by
  intro y out
  have size : (page.take pos).length = pos :=
    List.length_take.trans (Nat.min_eq_left
      (Nat.le_trans (Nat.le_add_right _ _) hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have valid : pos + 4 ≤ page.length ∧ 0 ≤ y ∧ y < 4294967296 := ⟨hi, ok⟩
    unfold updateEnd
    dsimp only
    rw [ite_eq_left valid]
    rfl
  · unfold out write
    rw [List.length_append, List.length_append, List.length_drop, size,
      Tree.little_length, Nat.add_sub_of_le hi]
  · have before : 4 ≤ (page.take pos).length := by rw [size]; exact lo
    have same : out.take 4 = page.take 4 := by
      unfold out write
      rw [List.append_assoc, take_prefix before, List.take_take,
        Nat.min_eq_left lo]
    unfold count
    rw [← read_take 2 (out.drop 2), ← read_take 2 (page.drop 2),
      List.take_drop, List.take_drop, same]
  · unfold out write
    rw [List.append_assoc, List.drop_left' size]
    exact Decode.number (w := 4) ((Int.toNat_lt ok.1).mpr ok.2) _

theorem pointer_length (w : Option Nat) (x : Nat) :
    (pointer w x).length = slot w := by
  cases w <;> rfl

-- This relation records the old read and the exact new u32 for every
-- slot. A fixed-width column has no memory or arithmetic obligations.
inductive Shifted (w : Option Nat) (d : Int) : Nat → Bytes → Bytes → Prop
  | nil : Shifted w d 0 [] []
  | cons {x y n : Nat} {xs ys : Bytes}
      (safe : w = none → x < 4294967296 ∧ y < 4294967296 ∧
        Int.ofNat x + d = Int.ofNat y)
      (rest : Shifted w d n xs ys) :
      Shifted w d (n + 1) (pointer w x ++ xs) (pointer w y ++ ys)

theorem update_pointer {w : Option Nat} {x y : Nat} {d : Int}
    (safe : w = none → x < 4294967296 ∧ y < 4294967296 ∧
      Int.ofNat x + d = Int.ofNat y) (pre rest : Bytes) :
    updateEnd w pre.length d (pre ++ pointer w x ++ rest) =
      some (pre ++ pointer w y ++ rest) := by
  cases w with
  | some _ => rfl
  | none =>
    let ⟨old, new, sum⟩ := safe rfl
    change updateEnd none pre.length d (pre ++ little 4 x ++ rest) =
      some (pre ++ little 4 y ++ rest)
    have read :
        readNat 4 ((pre ++ little 4 x ++ rest).drop pre.length) = x := by
      rw [List.append_assoc, List.drop_left]
      exact Decode.number (w := 4) old _
    have ok : pre.length + 4 ≤ (pre ++ little 4 x ++ rest).length ∧
        0 ≤ Int.ofNat y ∧ Int.ofNat y < 4294967296 := by
      rw [List.length_append, List.length_append, Tree.little_length]
      exact ⟨Nat.le_add_right _ _, Int.natCast_nonneg _, Int.ofNat_lt.mpr new⟩
    unfold updateEnd
    dsimp only
    rw [read, sum, ite_eq_left ok]
    exact congrArg some (write_segment pre (little 4 x) (little 4 y) rest rfl)

theorem shift_tables {kw vw : Option Nat} {dk dv : Int} {n a b : Nat}
    {kt kt' vt vt' : Bytes} (hk : Shifted kw dk n kt kt')
    (hv : Shifted vw dv n vt vt') (pre mid rest : Bytes)
    (ha : pre.length = a) (hb : a + kt.length + mid.length = b) :
    shift kw vw dk dv n a b (pre ++ kt ++ mid ++ vt ++ rest) =
      some (pre ++ kt' ++ mid ++ vt' ++ rest) := by
  induction hk generalizing a b pre mid vt vt' with
  | nil =>
    cases hv
    rfl
  | @cons x y n xs ys ksafe _ ih =>
    cases hv with
    | @cons u v _ us vs vsafe vrest =>
      let p := pre ++ pointer kw y
      let m := mid ++ pointer vw v
      have hp : p.length = a + slot kw := by
        unfold p
        rw [List.length_append, pointer_length, ha]
      have hm : a + slot kw + xs.length + m.length = b + slot vw := by
        rw [List.length_append, pointer_length] at hb
        unfold m
        rw [List.length_append, pointer_length]
        rw [← Nat.add_assoc, Nat.add_assoc a, hb]
      have hvpos : (p ++ xs ++ mid).length = b := by
        rw [List.length_append, pointer_length] at hb
        rw [List.length_append, List.length_append, hp]
        rw [Nat.add_assoc a, hb]
      have k := update_pointer ksafe pre
        (xs ++ mid ++ (pointer vw u ++ us) ++ rest)
      have val := update_pointer vsafe (p ++ xs ++ mid) (us ++ rest)
      have next := ih vrest p m hp hm
      rw [ha] at k
      rw [hvpos] at val
      rw [shift]
      simp only [p, m, List.append_assoc] at k val next ⊢
      rw [k, Option.bind_some, val, Option.bind_some, next]

theorem offsets_cons (w : Option Nat) (base : Nat) (x : Bytes)
    (xs : List Bytes) :
    offsets w base (x :: xs) =
      pointer w (base + x.length) ++ offsets w (base + x.length) xs := by
  cases w <;> rfl

theorem offsets_append (w : Option Nat) (base : Nat) (xs ys : List Bytes) :
    offsets w base (xs ++ ys) =
      offsets w base xs ++ offsets w (base + xs.flatten.length) ys := by
  induction xs generalizing base with
  | nil => cases w <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, offsets_cons, ih, offsets_cons, List.append_assoc,
      List.flatten_cons, List.length_append, Nat.add_assoc]

theorem shifted_offsets (w : Option Nat) (xs : List Bytes)
    {base new : Nat} {d : Int}
    (bounds : w = none → base + xs.flatten.length < 4294967296 ∧
      new + xs.flatten.length < 4294967296)
    (sum : Int.ofNat base + d = Int.ofNat new) :
    Shifted w d xs.length (offsets w base xs) (offsets w new xs) := by
  induction xs generalizing base new with
  | nil => cases w <;> exact .nil
  | cons x xs ih =>
    rw [List.length_cons, offsets_cons, offsets_cons]
    have step : Int.ofNat (base + x.length) + d =
        Int.ofNat (new + x.length) := by
      simp only [cast, Int.natCast_add] at sum ⊢
      rw [Int.add_right_comm, sum]
    simp only [List.flatten_cons, List.length_append, ← Nat.add_assoc] at bounds
    refine .cons (fun var => ?_) (ih bounds step)
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds var).1,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds var).2, step⟩

private theorem disabled (n : Nat) : Shifted (some 0) 0 n [] [] := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact Shifted.cons (x := 0) (y := 0) (fun h => by cases h) ih

-- Only the replaced item changes length. The suffix then has the same
-- item lengths as before and a new absolute start.
theorem replace_offsets (w : Option Nat) (xs : List Bytes) (old v : Bytes)
    (base : Nat)
    (bounds : w = none → base + old.length + xs.flatten.length < 4294967296 ∧
      base + v.length + xs.flatten.length < 4294967296) :
    Shifted w (delta old.length v.length) (xs.length + 1)
      (offsets w base (old :: xs)) (offsets w base (v :: xs)) := by
  rw [offsets_cons, offsets_cons]
  have step : Int.ofNat (base + old.length) + delta old.length v.length =
      Int.ofNat (base + v.length) := by
    exact add_delta _ _ _
  refine .cons (fun var => ?_) (shifted_offsets w xs bounds step)
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds var).1,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds var).2, step⟩

-- The source may overlap either side of the destination. Only the
-- original page supplies the copied bytes.
theorem copy_block (pre block rest : Bytes) {start stop : Nat}
    (lo : pre.length = start) (hi : start + block.length = stop)
    (dest : Nat) :
    copyWithin (pre ++ block ++ rest) start stop dest =
      write (pre ++ block ++ rest) dest block := by
  unfold copyWithin
  rw [List.append_assoc pre block rest, List.drop_left' lo, ← hi,
    Nat.add_sub_cancel_left, List.take_left]

theorem move_block (pre block rest data : Bytes) {start stop dest : Nat}
    (lo : pre.length = start) (hi : start + block.length = stop)
    (left : data.length ≤ dest)
    (right : dest + block.length ≤ (pre ++ block ++ rest).length) :
    let page := pre ++ block ++ rest
    move start stop dest data page =
      some (page.take (dest - data.length) ++ data ++ block ++
        page.drop (dest + block.length)) := by
  intro page
  have size : page.length = stop + rest.length := by
    unfold page
    rw [List.length_append, List.length_append, lo, hi]
  have ok : start ≤ stop ∧ stop ≤ page.length ∧ data.length ≤ dest ∧
      dest + (stop - start) ≤ page.length := by
    rw [← hi, Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _, ?_, left, right⟩
    rw [size, hi]
    exact Nat.le_add_right _ _
  have len : (page.take dest).length = dest :=
    List.length_take.trans (Nat.min_eq_left
      (Nat.le_trans (Nat.le_add_right _ _) right))
  have front : dest - data.length ≤ (page.take dest).length := by
    rw [len]
    exact Nat.sub_le _ _
  have copied : copyWithin page start stop dest = write page dest block :=
    copy_block pre block rest lo hi _
  unfold move
  rw [ite_eq_left ok, copied]
  unfold write
  rw [List.append_assoc (page.take dest) block, Nat.sub_add_cancel left,
    List.drop_left' len, take_prefix front,
    List.take_take, Nat.min_eq_left (Nat.sub_le _ _),
    List.append_assoc _ block]

theorem move_replace (pre pre' old v block tail : Bytes) {start : Nat}
    (a : pre.length = start) (b : pre'.length = start)
    (room : v.length ≤ old.length + tail.length) :
    let stop := start + old.length
    let dest := start + v.length
    move stop (stop + block.length) dest v (pre' ++ old ++ block ++ tail) =
      some (pre' ++ v ++ block ++
        (pre ++ old ++ block ++ tail).drop (dest + block.length)) := by
  intro stop dest
  have hi : dest + block.length ≤ (pre' ++ old ++ block ++ tail).length := by
    simp only [List.length_append, dest, b]
    rw [Nat.add_right_comm (start + old.length), Nat.add_assoc start old.length]
    exact Nat.add_le_add_right (Nat.add_le_add_left room _) _
  rw [move_block (pre' ++ old) block tail v
    (by rw [List.length_append, b]) rfl (Nat.le_add_left _ _) hi]
  simp only [dest, Nat.add_sub_cancel_right, List.append_assoc,
    List.take_left' b, ← List.drop_drop, List.drop_left' a, List.drop_left' b]

-- The only bytes beyond the new image are the old bytes at the same
-- addresses. In particular, shrinking need not zero the discarded bytes.
noncomputable def result (c : Config) (pad : BitVec 8) (ys : List Entry)
    (page : Bytes) := image c pad ys ++ page.drop (leafSize c ys)

noncomputable def valuePrefix (c : Config) (pad : BitVec 8)
    (xs l : List Entry) :=
  header pad xs.length ++ offsets c.keyWidth (keyStart c xs.length) (keys xs) ++
    offsets c.valueWidth (valueBase c xs) (vals xs) ++ (keys xs).flatten ++
    (vals l).flatten

theorem valuePrefix_length (c : Config) (pad : BitVec 8) (l r : List Entry) :
    (valuePrefix c pad (l ++ r) l).length = valuePos c (l ++ r) l.length := by
  rw [value_start]
  unfold valuePrefix valueBase
  simp only [List.length_append, header_length, Tree.offset_length, keys, vals,
    List.length_map]
  rfl

theorem image_at (c : Config) (pad : BitVec 8) (l r : List Entry)
    (k v : Bytes) :
    let xs := l ++ (k, v) :: r
    image c pad xs = valuePrefix c pad xs l ++ v ++ (vals r).flatten := by
  intro xs
  rw [image_eq]
  unfold valuePrefix
  rw [vals_append, vals_cons, List.flatten_append, List.flatten_cons]
  simp only [List.append_assoc]

private theorem leaf_result {c : Config} {p : Page} {page : Bytes}
    {s : Store} {xs : List Entry} {pad : BitVec 8}
    {l r : List Entry} {k v : Bytes}
    (stored : storedPage c s p (image c pad xs)) (hp : s p = some page)
    (ys : List Entry) (rows : ys = l ++ (k, v) :: r)
    (hn : ys.length < 65536) (ho : ordered c ys)
    (hk : fitsColumn c.keyWidth (keyStart c ys.length) (keys ys))
    (hv : fitsColumn c.valueWidth (valueBase c ys) (vals ys))
    (fits : leafSize c ys ≤ page.length) :
    Edited c p page (result c pad ys page) xs ys l.length v := by
  let ⟨valid, positive, tail, data, capacity, small⟩ := stored
  have orig := Option.some.inj (hp.symm.trans data)
  have size : (result c pad ys page).length = page.length := by
    rw [result, List.length_append, Tree.image_length, List.length_drop,
      Nat.add_sub_of_le fits]
  refine ⟨size, ?_, ?_, read_count _ _ _ hn, ?_, ?_, ?_⟩
  · rw [orig]
    rfl
  · have le := Nat.le_max_right (leafSize c xs) (leafSize c ys)
    rw [result, ← Nat.add_sub_of_le le, ← List.drop_drop,
      List.drop_left' (Tree.image_length c pad ys), List.drop_drop]
  · subst ys
    rw [size]
    exact Nat.le_trans (Nat.le_add_right _ (vals r).flatten.length)
      (by rw [← (value_stop c l r k v).2]; exact fits)
  · subst ys
    rw [result, image_at]
    simp only [List.append_assoc,
      List.drop_left' (valuePrefix_length c pad l _), List.take_left]
  · intro next updated
    have good : leaf c next p ys := by
      refine ⟨?_, hn, ho, hk, hv, pad, valid, positive,
        page.drop (leafSize c ys), updated, ?_, ?_⟩
      · rw [rows]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · exact size.trans ((congrArg List.length orig).trans capacity)
      · exact Nat.lt_of_le_of_lt
          (Nat.le_of_eq (size.trans (congrArg List.length orig))) small
    exact ⟨good, Decode.leaf good⟩

private theorem fits_edit {w : Option Nat} {base new : Nat}
    {l r removed : List Bytes} {x : Bytes}
    (h : fitsColumn w base (l ++ removed ++ r)) (hw : accepts w x)
    (bound : w = none → new + (l ++ x :: r).flatten.length < 4294967296) :
    fitsColumn w new (l ++ x :: r) := by
  cases w with
  | none => exact bound rfl
  | some size =>
    intro y hy
    cases List.mem_append.mp hy with
    | inl before =>
      exact h y (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl before))))
    | inr after =>
      cases List.mem_cons.mp after with
      | inl eq => exact (congrArg List.length eq).trans (hw size rfl)
      | inr rest => exact h y (List.mem_append.mpr (.inr rest))

private theorem same_keys (c : Config) (l r : List Entry) (k old v : Bytes) :
    let xs := l ++ (k, old) :: r
    let ys := l ++ (k, v) :: r
    ys.length = xs.length ∧ keys ys = keys xs ∧
    valueBase c ys = valueBase c xs ∧
    valuePos c ys l.length = valuePos c xs l.length := by
  dsimp only
  rw [value_start, value_start]
  simp only [valueBase, keys, List.map_append, List.map_cons,
    List.length_append, List.length_cons, and_self]

-- The loop can change the prefix before the old value. That value and
-- all following bytes still occupy their old addresses.
theorem replace_table (c : Config) (pad : BitVec 8) (l r : List Entry)
    (k old v tail : Bytes)
    (bounds : c.valueWidth = none →
      leafSize c (l ++ (k, old) :: r) < 4294967296 ∧
      leafSize c (l ++ (k, v) :: r) < 4294967296) :
    let xs := l ++ (k, old) :: r
    let ys := l ++ (k, v) :: r
    let b := valueTable c xs.length + offsetBytes l.length c.valueWidth.isSome
    shift (some 0) c.valueWidth 0 (delta old.length v.length)
      (r.length + 1) 4 b (image c pad xs ++ tail) =
      some (valuePrefix c pad ys l ++ old ++ (vals r).flatten ++ tail) := by
  intro xs ys b
  let ⟨hn, hk, hb, hp⟩ := same_keys c l r k old v
  have ok : c.valueWidth = none →
      valuePos c xs l.length + old.length + (vals r).flatten.length <
        4294967296 ∧
      valuePos c xs l.length + v.length + (vals r).flatten.length <
        4294967296 := by
    rw [← (value_stop c l r k old).2, ← hp,
      ← (value_stop c l r k v).2]
    exact bounds
  have hv := replace_offsets c.valueWidth (vals r) old v _ ok
  rw [show (vals r).length = r.length from List.length_map _, value_start] at hv
  let mid := offsets c.keyWidth (keyStart c xs.length) (keys xs) ++
    offsets c.valueWidth (valueBase c xs) (vals l)
  have hm : 4 + ([] : Bytes).length + mid.length = b := by
    unfold mid keys vals
    rw [List.length_append, Tree.offset_length, Tree.offset_length,
      List.length_map, List.length_map, ← Nat.add_assoc]
    rfl
  have step := shift_tables (disabled (r.length + 1)) hv (header pad xs.length)
    mid ((keys xs).flatten ++ (vals l).flatten ++ old ++
      (vals r).flatten ++ tail) rfl hm
  rw [image_at]
  simp only [ys, valuePrefix, hn, hk, hb, vals_append, vals_cons,
    offsets_append, List.append_assoc]
  simp only [mid, List.append_assoc, List.nil_append] at step
  exact step

private theorem replace_order {c : Config} {k old v : Bytes}
    {l r : List Entry} (h : ordered c (l ++ (k, old) :: r)) :
    ordered c (l ++ (k, v) :: r) := by
  induction l with
  | nil =>
    let ⟨head, rest⟩ := List.pairwise_cons.mp h
    exact .cons head rest
  | cons e l ih =>
    let ⟨head, rest⟩ := List.pairwise_cons.mp h
    refine .cons ?_ (ih rest)
    intro x hx
    cases List.mem_append.mp hx with
    | inl left => exact head x (List.mem_append.mpr (.inl left))
    | inr right =>
      cases List.mem_cons.mp right with
      | inl eq =>
        subst x
        exact head (k, old) (List.mem_append.mpr (.inr (.head _)))
      | inr mem => exact head x (List.mem_append.mpr (.inr (.tail _ mem)))

theorem replace_exact {c : Config} {s : Store} {p : Page} {page : Bytes}
    {l r : List Entry} {k old v : Bytes}
    (h : leaf c s p (l ++ (k, old) :: r)) (hp : s p = some page)
    (hw : accepts c.valueWidth v)
    (cap : leafSize c (l ++ (k, old) :: r) + v.length ≤
      page.length + old.length)
    (enc : c.valueWidth = none →
      leafSize c (l ++ (k, old) :: r) + v.length < 4294967296 + old.length) :
    let xs := l ++ (k, old) :: r
    let ys := l ++ (k, v) :: r
    ∃ pad tail, page = image c pad xs ++ tail ∧
      replace c l.length v page = some (result c pad ys page) ∧
      Edited c p page (result c pad ys page) xs ys l.length v := by
  intro xs ys
  have input : leaf c s p xs := h
  let ⟨_, hn, ho, hk, hv, pad, stored⟩ := input
  let ⟨tail, data, _⟩ := stored.2.2
  have orig := Option.some.inj (hp.symm.trans data)
  let ⟨n, used, _, cut⟩ := positions input hp
  let ⟨size, same, _, atByte⟩ := same_keys c l r k old v
  have len : xs.length = l.length + (r.length + 1) := by
    rw [show xs = l ++ (k, old) :: r from rfl, List.length_append,
      List.length_cons]
  have hi : l.length + 1 ≤ xs.length := by
    rw [len]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
  have start := (cut l.length (Nat.le_of_succ_le hi)).2
  have stop := (cut _ hi).2
  let ⟨next, endOld⟩ := value_stop c l r k old
  have endNew := (value_stop c l r k v).2
  rw [atByte] at endNew
  have balance : leafSize c xs + v.length = leafSize c ys + old.length := by
    rw [endOld, endNew]
    simp only [Nat.add_comm, Nat.add_left_comm]
  have fits : leafSize c ys ≤ page.length := by
    rw [balance] at cap
    exact Nat.le_of_add_le_add_right cap
  have bounds : c.valueWidth = none →
      leafSize c xs < 4294967296 ∧ leafSize c ys < 4294967296 := by
    intro var
    have oldFits : fitsColumn c.valueWidth (valueBase c xs) (vals xs) := hv
    rw [var] at oldFits
    refine ⟨by rw [size_eq]; exact oldFits, ?_⟩
    have e := enc var
    rw [balance] at e
    exact Nat.lt_of_add_lt_add_right e
  refine ⟨pad, tail, orig, ?_, ?_⟩
  · let d := delta old.length v.length
    let pos := valuePos c xs l.length
    have dest : Int.ofNat (pos + old.length) + d =
        Int.ofNat (pos + v.length) := by
      exact add_delta _ _ _
    have space : v.length ≤ old.length + tail.length := by
      rw [orig, List.length_append, Tree.image_length, Nat.add_assoc,
        Nat.add_comm tail.length old.length] at cap
      exact Nat.le_of_add_le_add_left cap
    have prefixLen : (valuePrefix c pad ys l).length = pos :=
      (valuePrefix_length _ _ _ _).trans atByte
    have moved := move_replace (valuePrefix c pad xs l)
      (valuePrefix c pad ys l) old v (vals r).flatten tail
      (valuePrefix_length _ _ _ _) prefixLen space
    unfold replace
    dsimp only
    rw [n, used, start, stop, next, Nat.add_sub_cancel_left, dest,
      ite_eq_left ⟨hi, Nat.le_add_right _ _, Int.natCast_nonneg _⟩,
      show xs.length - l.length = r.length + 1 by
        rw [len, Nat.add_sub_cancel_left], orig,
      replace_table c pad l r k old v tail bounds, Option.bind_some,
      endOld, result, endNew, image_at c pad l r k old, image_at c pad l r k v]
    exact moved
  · apply leaf_result stored hp ys rfl (size ▸ hn) _ _ _ fits
    · exact replace_order ho
    · rw [size, same]
      exact hk
    · have oldFits : fitsColumn c.valueWidth (valueBase c xs)
          (vals l ++ [old] ++ vals r) := by
        rw [List.append_assoc]
        change fitsColumn _ _ (vals l ++ old :: vals r)
        rw [← vals_cons k old, ← vals_append]
        exact hv
      rw [vals_append, vals_cons]
      apply fits_edit oldFits hw
      intro var
      rw [← vals_cons k v, ← vals_append, ← size_eq]
      exact (bounds var).2

theorem replace_law : ReplaceLaw := by
  intro c s p page l r k old v ok
  let ⟨h, hp, width, cap, enc⟩ := ok
  let ⟨pad, _, _, step, good⟩ := replace_exact h hp width cap (fun _ => enc)
  exact ⟨result c pad (l ++ (k, v) :: r) page, step, good⟩

theorem patch_width {c : Config} {s : Store} {p : Page} {l r : List Entry}
    {k old v : Bytes} (h : leaf c s p (l ++ (k, old) :: r))
    (eq : v.length = old.length) : accepts c.valueWidth v := by
  let xs := l ++ (k, old) :: r
  have hv : fitsColumn c.valueWidth (valueBase c xs) (vals xs) := h.2.2.2.2.1
  intro w fixed
  rw [fixed] at hv
  have mem : old ∈ vals xs := by
    rw [vals, show xs = l ++ (k, old) :: r from rfl, List.map_append]
    exact List.mem_append.mpr (.inr (.head _))
  exact eq.trans (hv old mem)

-- With equal lengths the prefix (including every offset) is identical.
-- This also handles a fixed-width leaf whose allocation exceeds u32.
theorem patch_law : PatchLaw := by
  intro c s p page l r k old v xs h hp eq out
  let ys := l ++ (k, v) :: r
  have hv : fitsColumn c.valueWidth (valueBase c xs) (vals xs) := h.2.2.2.2.1
  have width := patch_width h eq
  have cap := (positions h hp).2.2.1
  have room : leafSize c xs + v.length ≤ page.length + old.length := by
    rw [eq]
    exact Nat.add_le_add_right cap _
  have enc : c.valueWidth = none →
      leafSize c xs + v.length < 4294967296 + old.length := by
    intro var
    rw [var] at hv
    rw [eq, size_eq]
    exact Nat.add_lt_add_right hv _
  let ⟨pad, tail, orig, step, good⟩ := replace_exact h hp width room enc
  let ⟨n, keysEq, base, atByte⟩ := same_keys c l r k old v
  have same : valuePrefix c pad ys l = valuePrefix c pad xs l := by
    unfold valuePrefix
    rw [n, keysEq, base]
    rw [vals_append, vals_append, vals_cons, vals_cons, offsets_append,
      offsets_append, offsets_cons, offsets_cons, eq]
  have size : leafSize c ys = leafSize c xs := by
    rw [(value_stop c l r k v).2, (value_stop c l r k old).2, atByte, eq]
  have writeEq : result c pad ys page = out := by
    unfold result out
    rw [size, orig, List.drop_left' (Tree.image_length c pad xs),
      image_at c pad l r k v, image_at c pad l r k old, same,
      ← valuePrefix_length c pad l ((k, old) :: r)]
    have patch := write_segment (valuePrefix c pad xs l) old v
      ((vals r).flatten ++ tail) eq
    simp only [List.append_assoc] at patch ⊢
    exact patch.symm
  rw [← writeEq]
  exact ⟨step, good⟩

-- Each right shift leaves exactly d unclaimed bytes to the left of
-- the new item. The next move can use them regardless of their contents.
theorem move_right (pre block gapBytes rest data : Bytes)
    {start stop d : Nat} (lo : pre.length = start)
    (hi : start + block.length = stop)
    (space : gapBytes.length = d + data.length) :
    ∃ hole : Bytes, hole.length = d ∧
      move start stop (start + d + data.length) data
        (pre ++ block ++ gapBytes ++ rest) =
        some (pre ++ hole ++ data ++ block ++ rest) := by
  let dest := start + d + data.length
  have size : (pre ++ block ++ gapBytes).length = dest + block.length := by
    simp only [List.length_append, lo, space, dest]
    rw [Nat.add_right_comm start, ← Nat.add_assoc start d]
  have room :
      dest + block.length ≤ (pre ++ block ++ (gapBytes ++ rest)).length := by
    rw [← List.append_assoc, List.length_append, size]
    exact Nat.le_add_right _ _
  refine ⟨(block ++ (gapBytes ++ rest)).take d, ?_, ?_⟩
  · rw [List.length_take, List.length_append, List.length_append, space,
      Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)))]
  · rw [List.append_assoc _ gapBytes rest,
      move_block pre block (gapBytes ++ rest) data lo hi
        (Nat.le_add_left _ _) room, Nat.add_sub_cancel_right,
      ← List.append_assoc _ gapBytes rest, List.drop_left' size,
      List.append_assoc _ gapBytes rest, List.append_assoc pre block,
      take_sum, List.take_left' lo, List.drop_left' lo]

theorem insert_moves (c : Config) (pre ab bk kv vr tail k v : Bytes)
    {a b key value last : Nat}
    (ha : pre.length = a) (hb : a + ab.length = b)
    (hk : b + bk.length = key) (hv : key + kv.length = value)
    (he : value + vr.length = last)
    (room : extra c + k.length + v.length ≤ tail.length)
    (fits : last + extra c + k.length + v.length < 4294967296) :
    let ke := key + extra c + k.length
    let ve := value + extra c + k.length + v.length
    insertMoves c a b key value last k v
      (pre ++ ab ++ bk ++ kv ++ vr ++ tail) =
      some (pre ++ pointer c.keyWidth ke ++ ab ++ pointer c.valueWidth ve ++
        bk ++ k ++ kv ++ v ++ vr ++
        tail.drop (extra c + k.length + v.length)) := by
  intro ke ve
  let growth := extra c + k.length + v.length
  let rest := tail.drop growth
  have bounds : ve < 4294967296 ∧ ke < 4294967296 := by
    have vEnd : ve < 4294967296 := by
      unfold ve
      simp only [Nat.add_assoc] at fits ⊢
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le.intro he) _) fits
    have order : ke ≤ ve := by
      unfold ke ve
      rw [Nat.add_assoc key, Nat.add_assoc value (extra c)]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le.intro hv) _)
        (Nat.le_add_right _ _)
    exact ⟨vEnd, Nat.lt_of_le_of_lt order vEnd⟩
  have lenB : (pre ++ ab).length = b := by
    rw [List.length_append, ha, hb]
  have lenK : (pre ++ ab ++ bk).length = key := by
    rw [List.length_append, lenB, hk]
  have lenV : (pre ++ ab ++ bk ++ kv).length = value := by
    rw [List.length_append, lenK, hv]
  let ⟨gapValue, lenValue, moveValue⟩ := move_right
    (pre ++ ab ++ bk ++ kv) vr (tail.take growth) rest v
    (d := extra c + k.length) lenV he
    (List.length_take.trans (Nat.min_eq_left room))
  let ⟨gapKey, lenKey, moveKey⟩ := move_right (pre ++ ab ++ bk) kv gapValue
    (v ++ vr ++ rest) k lenK hv lenValue
  have szV :
      gapKey.length = slot c.keyWidth + (pointer c.valueWidth ve).length := by
    rw [pointer_length]
    exact lenKey
  let ⟨gapValueEnd, lenValueEnd, moveValueEnd⟩ := move_right
    (pre ++ ab) bk gapKey (k ++ kv ++ v ++ vr ++ rest)
    (pointer c.valueWidth ve) lenB hk szV
  have szK : gapValueEnd.length = 0 + (pointer c.keyWidth ke).length := by
    rw [pointer_length, Nat.zero_add]
    exact lenValueEnd
  let ⟨gapKeyEnd, lenKeyEnd, moveKeyEnd⟩ := move_right pre ab gapValueEnd
    (pointer c.valueWidth ve ++ bk ++ k ++ kv ++ v ++ vr ++ rest)
    (pointer c.keyWidth ke) ha hb szK
  rw [List.append_assoc _ (tail.take growth), show tail.take growth ++ rest =
    tail from List.take_append_drop _ _] at moveValue
  rw [pointer_length, Nat.add_assoc b,
    show slot c.keyWidth + slot c.valueWidth = extra c from rfl] at moveValueEnd
  rw [pointer_length, Nat.add_zero, List.length_eq_zero_iff.mp lenKeyEnd,
    List.append_nil] at moveKeyEnd
  unfold insertMoves
  dsimp only
  rw [← Nat.add_assoc value] at moveValue
  simp only [List.append_assoc] at moveValue moveKey moveValueEnd moveKeyEnd ⊢
  rw [ite_eq_left bounds, moveValue, Option.bind_some, moveKey,
    Option.bind_some, moveValueEnd, Option.bind_some, moveKeyEnd]

theorem offset_add (m n : Nat) (fixed : Bool) :
    offsetBytes (m + n) fixed = offsetBytes m fixed + offsetBytes n fixed := by
  cases fixed with
  | true => rfl
  | false => exact Nat.mul_add _ _ _

theorem keyStart_step (c : Config) (n : Nat) :
    keyStart c (n + 1) = keyStart c n + extra c := by
  unfold keyStart extra
  rw [offset_add, offset_add, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
    Nat.add_right_comm (4 + offsetBytes n c.keyWidth.isSome)
      (offsetBytes 1 c.keyWidth.isSome)]

theorem Shifted.lengths {w : Option Nat} {d : Int} {n : Nat} {xs ys : Bytes}
    (h : Shifted w d n xs ys) :
    xs.length = offsetBytes n w.isSome ∧
    ys.length = offsetBytes n w.isSome := by
  induction h with
  | nil => cases w <;> exact ⟨rfl, rfl⟩
  | cons _ _ ih =>
    rw [offset_add, Nat.add_comm, List.length_append, List.length_append,
      pointer_length, pointer_length, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem write_count (pad : BitVec 8) (n : Nat) (rest : Bytes) :
    write (header pad n ++ rest) 2 (little 2 (n + 1)) =
      header pad (n + 1) ++ rest :=
  write_segment [1, pad] (little 2 n) (little 2 (n + 1)) rest rfl

-- Redb keeps the old count until both loops finish. The table addresses
-- and the bytes of the other half are invariant during each loop.
theorem shift_parts {c : Config} {i j n : Nat} {x y z : Int}
    {kl kr vl vr kl' kr' vl' vr' : Bytes}
    (leftK : Shifted c.keyWidth x i kl kl')
    (leftV : Shifted c.valueWidth y i vl vl')
    (rightK : Shifted c.keyWidth y j kr kr')
    (rightV : Shifted c.valueWidth z j vr vr')
    (len : n = i + j) (pad : BitVec 8) (rest : Bytes) :
    let a := 4 + offsetBytes i c.keyWidth.isSome
    let b := valueTable c n + offsetBytes i c.valueWidth.isSome
    let both := shift c.keyWidth c.valueWidth
    (((both x y i 4 (valueTable c n)
      (header pad n ++ kl ++ kr ++ vl ++ vr ++ rest)).bind
      (both y z j a b)).map (fun bs => write bs 2 (little 2 (n + 1)))) =
      some (header pad (n + 1) ++ kl' ++ kr' ++ vl' ++ vr' ++ rest) := by
  intro a b both
  have lenV : 4 + kl.length + kr.length = valueTable c n := by
    rw [leftK.lengths.1, rightK.lengths.1, Nat.add_assoc, ← offset_add, ← len]
    rfl
  have lenK : (header pad n ++ kl').length = a := by
    rw [List.length_append, header_length, leftK.lengths.2]
  have right : a + kr.length + vl'.length = b := by
    unfold a b
    rw [leftV.lengths.2, ← leftK.lengths.1, lenV]
  have first := shift_tables leftK leftV (header pad n) kr
    (vr ++ rest) (header_length pad n) lenV
  have second := shift_tables rightK rightV (header pad n ++ kl') vl' rest
    lenK right
  simp only [both, List.append_assoc] at first second ⊢
  rw [first, Option.bind_some, second, Option.map_some, write_count]

private theorem cuts (c : Config) (l r : List Entry) :
    let xs := l ++ r
    keyStart c xs.length + (keys l).flatten.length + (keys r).flatten.length =
      valueBase c xs ∧
    valueBase c xs + (vals l).flatten.length + (vals r).flatten.length =
      leafSize c xs := by
  intro xs
  constructor
  · rw [valueBase, keys_append, List.flatten_append,
      List.length_append (as := (keys l).flatten), Nat.add_assoc]
  · rw [size_eq, vals_append, List.flatten_append, List.length_append,
      Nat.add_assoc]

theorem insert_sizes (c : Config) (l r : List Entry) (k v : Bytes) :
    let xs := l ++ r
    let ys := l ++ (k, v) :: r
    ys.length = xs.length + 1 ∧
    keyStart c ys.length = keyStart c xs.length + extra c ∧
    valueBase c ys = valueBase c xs + extra c + k.length ∧
    leafSize c ys = leafSize c xs + extra c + k.length + v.length := by
  intro xs ys
  have n : ys.length = xs.length + 1 := by
    simp only [xs, ys, List.length_append, List.length_cons, Nat.add_assoc]
  have sectionStart := (congrArg (keyStart c) n).trans (keyStart_step c _)
  have before : valueBase c ys = valueBase c xs + extra c + k.length := by
    unfold valueBase
    rw [sectionStart]
    simp only [xs, ys, keys_append, keys_cons, List.flatten_append,
      List.flatten_cons, List.length_append, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
  refine ⟨n, sectionStart, before, ?_⟩
  rw [size_eq, size_eq, before]
  simp only [xs, ys, vals_append, vals_cons, List.flatten_append,
    List.flatten_cons, List.length_append, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

private theorem shifted_add (w : Option Nat) (xs : List Bytes)
    {base d n : Nat} (len : xs.length = n)
    (ok : base + d + xs.flatten.length < 4294967296) :
    Shifted w (Int.ofNat d) n (offsets w base xs)
      (offsets w (base + d) xs) := by
  rw [← len]
  apply shifted_offsets
  · intro _
    exact ⟨Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_add_right _ _) _) ok, ok⟩
  · exact (Int.natCast_add _ _).symm

-- Before the holes are opened, the old tables already contain the final
-- ends. Left keys move by the extra slots, right keys and left values also
-- move by the new key, and right values move by the entire growth.
theorem insert_tables (c : Config) (pad : BitVec 8) (l r : List Entry)
    (k v tail : Bytes)
    (fits : leafSize c (l ++ r) + extra c + k.length + v.length < 4294967296) :
    let xs := l ++ r
    let n := xs.length
    let key := keyStart c n + (keys l).flatten.length
    let value := valueBase c xs + (vals l).flatten.length
    let a := 4 + offsetBytes l.length c.keyWidth.isSome
    let b := valueTable c n + offsetBytes l.length c.valueWidth.isSome
    let both := shift c.keyWidth c.valueWidth
    let d := extra c + k.length
    (((both (Int.ofNat (extra c)) (Int.ofNat d) l.length 4 (valueTable c n)
      (image c pad xs ++ tail)).bind (both (Int.ofNat d)
        (Int.ofNat (d + v.length)) r.length a b)).map
          (fun bs => write bs 2 (little 2 (n + 1)))) =
      some (header pad (n + 1) ++
        offsets c.keyWidth (keyStart c n + extra c) (keys l) ++
        offsets c.keyWidth (key + extra c + k.length) (keys r) ++
        offsets c.valueWidth (valueBase c xs + extra c + k.length) (vals l) ++
        offsets c.valueWidth (value + extra c + k.length + v.length) (vals r) ++
        (keys l).flatten ++ (keys r).flatten ++
        (vals l).flatten ++ (vals r).flatten ++ tail) := by
  intro xs n key value a b both d
  let ⟨kend, vend⟩ := cuts c l r
  have used : leafSize c xs + (d + v.length) < 4294967296 := by
    rw [← Nat.add_assoc, show d = extra c + k.length from rfl,
      ← Nat.add_assoc]
    exact fits
  have keyBytes : valueBase c xs ≤ value := Nat.le_add_right _ _
  have valueEnd : value ≤ leafSize c xs := Nat.le.intro vend
  have keyEnd : key ≤ valueBase c xs := Nat.le.intro kend
  have front : value + d < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add valueEnd (Nat.le_add_right _ _)) used
  have middle : valueBase c xs + d < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right keyBytes _) front
  have leftKey :
      keyStart c n + extra c + (keys l).flatten.length < 4294967296 := by
    rw [Nat.add_right_comm]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add keyEnd (Nat.le_add_right _ _)) middle
  have rightKey :
      key + d + (keys r).flatten.length < 4294967296 := by
    rw [Nat.add_right_comm, kend]
    exact middle
  have leftValue :
      valueBase c xs + d + (vals l).flatten.length < 4294967296 := by
    rw [Nat.add_right_comm]
    exact front
  have rightValue :
      value + (d + v.length) + (vals r).flatten.length < 4294967296 := by
    rw [Nat.add_right_comm, vend]
    exact used
  have step := shift_parts (c := c)
    (shifted_add c.keyWidth (keys l) (List.length_map _) leftKey)
    (shifted_add c.valueWidth (vals l) (List.length_map _) leftValue)
    (shifted_add c.keyWidth (keys r) (List.length_map _) rightKey)
    (shifted_add c.valueWidth (vals r) (List.length_map _) rightValue)
    (show n = l.length + r.length from List.length_append) pad
    ((keys l).flatten ++ (keys r).flatten ++
      (vals l).flatten ++ (vals r).flatten ++ tail)
  rw [image_eq]
  simp only [xs, keys_append, vals_append, offsets_append,
    List.flatten_append, List.append_assoc]
  simp only [d, ← Nat.add_assoc, List.append_assoc] at step
  exact step

-- The cuts split the page into the four source blocks, from low to high.
-- These equalities also give the range order when a block is empty.
theorem insert_geometry (c : Config) (l r : List Entry) :
    let xs := l ++ r
    let n := xs.length
    let a := 4 + offsetBytes l.length c.keyWidth.isSome
    let b := valueTable c n + offsetBytes l.length c.valueWidth.isSome
    let key := keyStart c n + (keys l).flatten.length
    let value := valueBase c xs + (vals l).flatten.length
    a + (offsetBytes r.length c.keyWidth.isSome +
      offsetBytes l.length c.valueWidth.isSome) = b ∧
    b + (offsetBytes r.length c.valueWidth.isSome +
      (keys l).flatten.length) = key ∧
    key + ((keys r).flatten.length + (vals l).flatten.length) = value ∧
    value + (vals r).flatten.length = leafSize c xs := by
  intro xs n a b key value
  have len : l.length + r.length = n := List.length_append.symm
  let ⟨kEnd, vEnd⟩ := cuts c l r
  refine ⟨?_, ?_, ?_, vEnd⟩
  · unfold a b valueTable
    rw [← Nat.add_assoc, Nat.add_assoc 4, ← offset_add, len]
  · unfold b key
    rw [← Nat.add_assoc, Nat.add_assoc (valueTable c n), ← offset_add, len]
    rfl
  · rw [← Nat.add_assoc, kEnd]

private theorem insert_image (c : Config) (pad : BitVec 8) (l r : List Entry)
    (k v tail : Bytes)
    (space : extra c + k.length + v.length ≤ tail.length)
    (fits : leafSize c (l ++ r) + extra c + k.length + v.length < 4294967296) :
    let xs := l ++ r
    let n := xs.length
    let key := keyStart c n + (keys l).flatten.length
    let value := valueBase c xs + (vals l).flatten.length
    let a := 4 + offsetBytes l.length c.keyWidth.isSome
    let b := valueTable c n + offsetBytes l.length c.valueWidth.isSome
    insertMoves c a b key value (leafSize c xs) k v
      (header pad (n + 1) ++
        offsets c.keyWidth (keyStart c n + extra c) (keys l) ++
        offsets c.keyWidth (key + extra c + k.length) (keys r) ++
        offsets c.valueWidth (valueBase c xs + extra c + k.length) (vals l) ++
        offsets c.valueWidth (value + extra c + k.length + v.length) (vals r) ++
        (keys l).flatten ++ (keys r).flatten ++
        (vals l).flatten ++ (vals r).flatten ++ tail) =
      some (image c pad (l ++ (k, v) :: r) ++
        tail.drop (extra c + k.length + v.length)) := by
  intro xs n key value a b
  let pre := header pad (n + 1) ++
    offsets c.keyWidth (keyStart c n + extra c) (keys l)
  let ab := offsets c.keyWidth (key + extra c + k.length) (keys r) ++
    offsets c.valueWidth (valueBase c xs + extra c + k.length) (vals l)
  let bk := offsets c.valueWidth
    (value + extra c + k.length + v.length) (vals r) ++ (keys l).flatten
  let kv := (keys r).flatten ++ (vals l).flatten
  let ⟨toB, toK, toV, toEnd⟩ := insert_geometry c l r
  have ha : pre.length = a := by
    unfold pre
    rw [List.length_append, header_length, Tree.offset_length,
      show (keys l).length = l.length from List.length_map _]
  have hb : a + ab.length = b := by
    unfold ab
    rw [List.length_append, Tree.offset_length, Tree.offset_length,
      show (keys r).length = r.length from List.length_map _,
      show (vals l).length = l.length from List.length_map _]
    exact toB
  have hk : b + bk.length = key := by
    unfold bk
    rw [List.length_append, Tree.offset_length,
      show (vals r).length = r.length from List.length_map _]
    exact toK
  have hv : key + kv.length = value := by
    unfold kv
    rw [List.length_append]
    exact toV
  have moved := insert_moves c pre ab bk kv (vals r).flatten tail k v
    ha hb hk hv toEnd space fits
  let ⟨num, kb, vb, _⟩ := insert_sizes c l r k v
  have keyEq : keyStart c n + extra c + (keys l).flatten.length =
      key + extra c := Nat.add_right_comm _ _ _
  have valEq : valueBase c xs + extra c + k.length + (vals l).flatten.length =
      value + extra c + k.length := by
    rw [Nat.add_right_comm _ k.length, Nat.add_right_comm _ (extra c)]
  rw [image_eq, kb, vb, num, keys_append, vals_append, keys_cons, vals_cons,
    offsets_append, offsets_append, offsets_cons, offsets_cons, keyEq, valEq,
    List.flatten_append, List.flatten_append,
    List.flatten_cons, List.flatten_cons]
  simp only [pre, ab, bk, kv, List.append_assoc] at moved ⊢
  exact moved

private theorem insert_order {c : Config} {k v : Bytes} {l r : List Entry}
    (h : ordered c (l ++ r)) (whereKey : gap c l r k) :
    ordered c (l ++ (k, v) :: r) := by
  induction l with
  | nil => exact .cons whereKey.2 h
  | cons e l ih =>
    let ⟨head, rest⟩ := List.pairwise_cons.mp h
    refine .cons ?_
      (ih rest ⟨fun x hx => whereKey.1 x (.tail _ hx), whereKey.2⟩)
    intro x hx
    cases List.mem_append.mp hx with
    | inl left => exact head x (List.mem_append.mpr (.inl left))
    | inr right =>
      cases List.mem_cons.mp right with
      | inl eq =>
        subst x
        exact whereKey.1 e (.head _)
      | inr mem => exact head x (List.mem_append.mpr (.inr mem))

theorem insert_exact {c : Config} {s : Store} {p : Page} {page : Bytes}
    {l r : List Entry} {k v : Bytes}
    (ok : CanInsert c s p page l r k v) :
    let xs := l ++ r
    let ys := l ++ (k, v) :: r
    ∃ pad tail, page = image c pad xs ++ tail ∧
      insert c l.length k v page = some (result c pad ys page) ∧
      Edited c p page (result c pad ys page) xs ys l.length v := by
  intro xs ys
  let ⟨h, hp, whereKey, kw, vw, limit, cap, fits⟩ := ok
  let ⟨_, _, ho, hk, hv, pad, stored⟩ := h
  let ⟨tail, data, _⟩ := stored.2.2
  have orig := Option.some.inj (hp.symm.trans data)
  let ⟨n, used, _, cut⟩ := positions h hp
  let ⟨num, _, _, newSize⟩ := insert_sizes c l r k v
  have countOK : ys.length < 65536 := by
    rw [num]
    exact Nat.succ_lt_succ limit
  have small : leafSize c ys < 4294967296 := by rw [newSize]; exact fits
  have enough : leafSize c ys ≤ page.length := by rw [newSize]; exact cap
  refine ⟨pad, tail, orig, ?_, ?_⟩
  · have countRoom : 4 ≤ page.length := by
      rw [orig, image_eq]
      simp only [List.append_assoc, List.length_append, header_length]
      exact Nat.le_add_right _ _
    have room : extra c + k.length + v.length ≤ tail.length := by
      rw [orig, List.length_append, Tree.image_length,
        Nat.add_assoc (leafSize c _) (extra c), Nat.add_assoc] at cap
      exact Nat.le_of_add_le_add_left cap
    have beyond : page.drop (leafSize c ys) =
        tail.drop (extra c + k.length + v.length) := by
      rw [newSize, orig, Nat.add_assoc (leafSize c _) (extra c), Nat.add_assoc,
        ← List.drop_drop, List.drop_left' (Tree.image_length c pad xs)]
    have hi : l.length ≤ xs.length := by
      rw [show xs = l ++ r from rfl, List.length_append]
      exact Nat.le_add_right _ _
    have remaining : xs.length - l.length = r.length := by
      rw [show xs = l ++ r from rfl, List.length_append,
        Nat.add_sub_cancel_left]
    let ⟨key, value⟩ := cut _ hi
    rw [bytePos, keys_append, List.take_left' (show (keys l).length = l.length
      from List.length_map _)] at key
    rw [value_start] at value
    unfold insert
    dsimp only
    rw [n, ite_eq_left ⟨hi, Nat.succ_lt_succ limit, countRoom⟩, remaining,
      used, key, value, result, beyond, orig,
      insert_tables c pad l r k v tail fits, Option.bind_some]
    exact insert_image c pad l r k v tail room fits
  · apply leaf_result stored hp ys rfl countOK (insert_order ho whereKey) _ _
      enough
    · have old : fitsColumn c.keyWidth (keyStart c xs.length)
          (keys l ++ [] ++ keys r) := by
        rw [List.append_nil, ← keys_append]
        exact hk
      rw [keys_append, keys_cons]
      apply fits_edit old kw
      intro _
      rw [← keys_cons k v, ← keys_append]
      rw [size_eq] at small
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small
    · have old : fitsColumn c.valueWidth (valueBase c xs)
          (vals l ++ [] ++ vals r) := by
        rw [List.append_nil, ← vals_append]
        exact hv
      rw [vals_append, vals_cons]
      apply fits_edit old vw
      intro _
      rw [← vals_cons k v, ← vals_append, ← size_eq]
      exact small

theorem insert_law : InsertLaw := by
  intro c s p page l r k v ok
  let ⟨pad, _, _, step, good⟩ := insert_exact ok
  exact ⟨result c pad (l ++ (k, v) :: r) page, step, good⟩

-- Writing the next destination as an exact sum discharges both checked
-- subtractions in the right-to-left insertion loop.
theorem cursor_sub {cur item block dest : Nat}
    (h : cur = block + dest + item) :
    item ≤ cur ∧ block ≤ cur - item ∧ cur - item - block = dest := by
  rw [h, Nat.add_sub_cancel_right, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_left _ _, Nat.le_add_right _ _, rfl⟩

private theorem cursor_eq {lo hi : Nat} (h : lo ≤ hi) (d : Nat) :
    hi + d = hi - lo + (lo + d) := by
  rw [← Nat.add_assoc, Nat.sub_add_cancel h]

theorem slot_bytes (w : Option Nat) (n : Nat) :
    slot w * n = offsetBytes n w.isSome := by
  cases w with
  | some _ => exact Nat.zero_mul _
  | none => rfl

theorem insert_cursors {c : Config} {s : Store} {p : Page} {page : Bytes}
    {l r : List Entry} (h : leaf c s p (l ++ r)) (hp : s p = some page)
    (k v : Bytes) :
    let n := count page
    let a := 4 + offsetBytes l.length c.keyWidth.isSome
    let b := valueTable c n + offsetBytes l.length c.valueWidth.isSome
    let key := keyAt c page l.length
    let value := valueAt c page l.length
    let ke := key + extra c + k.length
    let ve := value + extra c + k.length + v.length
    a ≤ b ∧ b ≤ key ∧ key ≤ value ∧ value ≤ total c page ∧
    ve = value - key + ke + v.length ∧
    ke = key - b + (b + extra c) + k.length ∧
    b + extra c = b - a + (a + slot c.keyWidth) + slot c.valueWidth ∧
    b + extra c = valueTable c (n + 1) +
      offsetBytes (l.length + 1) c.valueWidth.isSome ∧
    a + slot c.keyWidth = 4 + offsetBytes (l.length + 1) c.keyWidth.isSome := by
  intro n a b key value ke ve
  let ⟨num, used, _, cut⟩ := positions h hp
  have hi : l.length ≤ (l ++ r).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  let ⟨keyEq, valEq⟩ := cut _ hi
  rw [bytePos, keys_append, List.take_left' (show (keys l).length = l.length
    from List.length_map _)] at keyEq
  rw [value_start] at valEq
  let ⟨toB, toK, toV, toEnd⟩ := insert_geometry c l r
  have leB : a ≤ b := by
    unfold b n
    rw [num]
    exact Nat.le.intro toB
  have leK : b ≤ key := by
    unfold b n key
    rw [num, keyEq]
    exact Nat.le.intro toK
  have leV : key ≤ value := by
    unfold key value
    rw [keyEq, valEq]
    exact Nat.le.intro toV
  have leEnd : value ≤ total c page := by
    unfold value
    rw [valEq, used]
    exact Nat.le.intro toEnd
  refine ⟨leB, leK, leV, leEnd, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ve ke
    rw [cursor_eq leV (extra c), Nat.add_assoc (value - key)]
  · unfold ke
    rw [cursor_eq leK (extra c)]
  · change b + (slot c.keyWidth + slot c.valueWidth) = _
    rw [← Nat.add_assoc, cursor_eq leB (slot c.keyWidth)]
  · unfold b valueTable extra
    rw [offset_add, offset_add]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  · unfold a slot
    rw [offset_add, Nat.add_assoc]

private theorem pos_mono (xs : List Bytes) (base : Nat) {i j : Nat}
    (le : i ≤ j) : bytePos base xs i ≤ bytePos base xs j := by
  let ⟨n, h⟩ := Nat.exists_eq_add_of_le le
  unfold bytePos
  rw [h, take_sum, List.flatten_append, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem cuts_le {c : Config} {s : Store} {p : Page} {page : Bytes}
    {xs : List Entry} (h : leaf c s p xs) (hp : s p = some page)
    {i j : Nat} (lo : i ≤ j) (hi : j ≤ count page) :
    keyAt c page i ≤ keyAt c page j ∧
    keyAt c page j ≤ valueAt c page i ∧
    valueAt c page i ≤ valueAt c page j ∧
    valueAt c page j ≤ total c page ∧ total c page ≤ page.length := by
  let ⟨n, used, cap, cut⟩ := positions h hp
  rw [n] at hi
  let ⟨ka, va⟩ := cut i (Nat.le_trans lo hi)
  let ⟨kb, vb⟩ := cut j hi
  rw [ka, kb, va, vb, used]
  have last (ys : List Bytes) (len : ys.length = xs.length) (base : Nat) :
      bytePos base ys j ≤ base + ys.flatten.length := by
    have endPos := pos_mono ys base hi
    rw [← len] at endPos
    unfold bytePos at endPos
    rw [List.take_length] at endPos
    exact endPos
  exact ⟨pos_mono _ _ lo,
    Nat.le_trans (last (keys xs) (List.length_map _) _) (Nat.le_add_right _ _),
    pos_mono _ _ lo,
    by rw [size_eq]; exact last (vals xs) (List.length_map _) _, cap⟩

-- Any insertion increment (the slots, slots plus key, or full growth)
-- is safe for every key and value end bounded by cuts_le.
theorem insert_end {c : Config} {p : Page} {i x d : Nat} {k v page : Bytes}
    (room : sufficientInsert c p i k v page)
    (atEnd : x ≤ total c page) (amount : d ≤ extra c + k.length + v.length) :
    let y := Int.ofNat x + Int.ofNat d
    d < 4294967296 ∧ 0 ≤ y ∧ y < 4294967296 ∧
      (BitVec.ofNat 32 y.toNat).toNat = x + d := by
  have bound := room.2.2.1
  rw [Nat.add_comm (k.length + v.length), ← Nat.add_assoc (extra c)] at bound
  have small := Nat.lt_of_le_of_lt (Nat.add_le_add atEnd amount) bound
  dsimp only [cast]
  rw [← Int.natCast_add]
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr small, Nat.mod_eq_of_lt small⟩

-- For a variable value column, this covers every j in the loop, including
-- j = i for the destination of the trailing move and j = n - 1 for its end.
theorem replace_end {c : Config} {s : Store} {p : Page} {page v : Bytes}
    {xs : List Entry} {i j : Nat} (h : leaf c s p xs) (hp : s p = some page)
    (var : c.valueWidth = none) (room : sufficientReplace c i v page)
    (lo : i ≤ j) (hi : j < count page) :
    let old := valueAt c page (i + 1) - valueAt c page i
    let x := valueAt c page (j + 1)
    let d := delta old v.length
    let y := Int.ofNat x + d
    (-4294967296 : Int) < d ∧ d < 4294967296 ∧
      0 ≤ y ∧ y < 4294967296 ∧ y.toNat = x - old + v.length ∧
      (BitVec.ofNat 32 y.toNat).toNat = x - old + v.length := by
  intro old x
  let ⟨_, _, step, last, _⟩ := cuts_le h hp (Nat.succ_le_succ lo) hi
  have low : old ≤ x := Nat.le_trans (Nat.sub_le _ _) step
  have small : total c page < 4294967296 := by
    have hv := h.2.2.2.2.1
    rw [var] at hv
    rw [(positions h hp).2.1, size_eq]
    exact hv
  have bound := Nat.add_lt_add_right room.1 old
  rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_trans low last)] at bound
  exact signed_delta low last small bound

theorem replace_bounds {c : Config} {s : Store} {p : Page} {page v : Bytes}
    {xs : List Entry} {i : Nat} (h : leaf c s p xs) (hp : s p = some page)
    (hi : i < count page) (room : sufficientReplace c i v page) :
    let start := valueAt c page i
    let stop := valueAt c page (i + 1)
    let used := total c page
    let d := delta (stop - start) v.length
    let dest := start + v.length
    let last := dest + (used - stop)
    start ≤ stop ∧ stop ≤ used ∧ used ≤ page.length ∧
    Int.ofNat stop + d = Int.ofNat dest ∧
    Int.ofNat used + d = Int.ofNat last ∧
    dest - v.length = start ∧ last ≤ page.length ∧ last < 4294967296 := by
  intro start stop used d dest last
  let ⟨_, _, order, suffix, cap⟩ := cuts_le h hp (Nat.le_add_right i 1) hi
  have width : stop - start ≤ used := Nat.le_trans (Nat.sub_le _ _) suffix
  have back : start + (stop - start) = stop := Nat.add_sub_of_le order
  have size : start + (used - stop) + (stop - start) = used := by
    rw [Nat.add_right_comm, back, Nat.add_sub_of_le suffix]
  have first := add_delta start (stop - start) v.length
  have endPos := add_delta (start + (used - stop)) (stop - start) v.length
  rw [back] at first
  rw [size, Nat.add_right_comm] at endPos
  have endEq : last + (stop - start) = used + v.length := by
    unfold last dest
    rw [Nat.add_right_comm start v.length, Nat.add_right_comm _ v.length, size]
  let ⟨fits, enc⟩ := (replace_guard cap width).mp room
  rw [← endEq] at fits enc
  exact ⟨order, suffix, cap, first, endPos, Nat.add_sub_cancel_right _ _,
    Nat.le_of_add_le_add_right fits, Nat.lt_of_add_lt_add_right enc⟩

theorem insert_bounds {c : Config} {s : Store} {p : Page} {page k v : Bytes}
    {xs : List Entry} {i : Nat} (h : leaf c s p xs) (hp : s p = some page)
    (hi : i ≤ count page) (room : sufficientInsert c p i k v page) :
    let used := total c page
    let start := valueAt c page i
    let dest := start + extra c + k.length + v.length
    let last := used + extra c + k.length + v.length
    0 < count page ∧ count page + 1 < 65536 ∧ start ≤ used ∧
      dest + (used - start) = last ∧ last ≤ page.length ∧
      last < 4294967296 := by
  intro used start dest last
  let ⟨_, _, _, suffix, cap⟩ := cuts_le h hp (Nat.le_refl i) hi
  let ⟨limit, _, small, space⟩ := room
  have grown := (Nat.le_sub_iff_add_le cap).mp space
  have size : k.length + v.length + extra c + used = last := by
    unfold last
    rw [Nat.add_comm _ used, Nat.add_comm (k.length + v.length),
      ← Nat.add_assoc, ← Nat.add_assoc]
  have positive : 0 < count page := by
    rw [(positions h hp).1]
    exact List.length_pos_iff.mpr h.1
  refine ⟨positive, Nat.succ_lt_succ limit, suffix, ?_, ?_, ?_⟩
  · unfold dest last
    rw [Nat.add_right_comm _ v.length, Nat.add_right_comm _ k.length,
      Nat.add_right_comm start, Nat.add_sub_of_le suffix]
  · rw [← size]
    exact grown
  · rw [← size, Nat.add_comm _ used]
    exact small

private theorem gap_at {c : Config} {xs : List Entry} {i : Nat} {k : Bytes}
    (whereKey : Located c (keys xs) k i false) :
    gap c (xs.take i) (xs.drop i) k := by
  let ⟨_, hit, before, after⟩ := whereKey
  constructor
  · intro e mem
    let ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have lt := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
    have row := List.getElem?_eq_getElem hj
    rw [eq, List.getElem?_take_of_lt lt] at row
    apply before j e.1 _ lt
    rw [keys, List.getElem?_map, row]
    rfl
  · intro e mem
    let ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have row := List.getElem?_eq_getElem hj
    rw [eq, List.getElem?_drop] at row
    have atKey : (keys xs)[i + j]? = some e.1 := by
      rw [keys, List.getElem?_map, row]
      rfl
    cases after (i + j) e.1 atKey (Nat.le_add_right _ _) with
    | inl same =>
      rw [← same.2, same.1] at atKey
      cases hit.mpr atKey
    | inr gt => exact gt

-- A hit recovers the old value from the input list. Neither case takes a
-- witness for the edited rows, updated ends, moved bytes or operation success.
theorem splice_at {c : Config} {s : Store} {p : Page} {page k v : Bytes}
    {xs : List Entry} {i : Nat} {hit : Bool}
    (h : leaf c s p xs) (hp : s p = some page)
    (whereKey : Located c (keys xs) k i hit)
    (keyWidth : hit = false → accepts c.keyWidth k)
    (valueWidth : accepts c.valueWidth v)
    (space : if hit then sufficientReplace c i v page else
      sufficientInsert c p i k v page) :
    ∃ out,
      (if hit then replace c i v page else insert c i k v page) = some out ∧
      Edited c p page out xs (splice k (some v) xs i hit) i v := by
  have hi := whereKey.1
  rw [keys, List.length_map] at hi
  have len : (xs.take i).length = i :=
    List.length_take.trans (Nat.min_eq_left hi)
  cases hit with
  | false =>
    have split := List.take_append_drop i xs
    have input : leaf c s p (xs.take i ++ xs.drop i) := by rw [split]; exact h
    have enough := space_law.2 c s p page (xs.take i) (xs.drop i) k v input hp
    rw [len] at enough
    have step := insert_law c s p page (xs.take i) (xs.drop i) k v
      ⟨input, hp, gap_at whereKey, keyWidth rfl, valueWidth,
        (enough.mp space).1⟩
    rw [len, split] at step
    exact step
  | true =>
    have found := whereKey.2.1.mp rfl
    rw [keys, List.getElem?_map] at found
    cases row : xs[i]? with
    | none => rw [row] at found; cases found
    | some e =>
      cases e with
      | mk key old =>
        rw [row] at found
        have eq : key = k := Option.some.inj found
        subst key
        let ⟨lt, val⟩ := List.getElem?_eq_some_iff.mp row
        have split : xs.take i ++ (k, old) :: xs.drop (i + 1) = xs := by
          rw [← val, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
        have input : leaf c s p (xs.take i ++ (k, old) :: xs.drop (i + 1)) := by
          rw [split]
          exact h
        have enough := space_law.1 c s p page (xs.take i) (xs.drop (i + 1))
          k old v input hp
        rw [len] at enough
        have step := replace_law c s p page (xs.take i) (xs.drop (i + 1))
          k old v ⟨input, hp, valueWidth, enough.mp space⟩
        rw [len, split] at step
        exact step

end LeafEdit
