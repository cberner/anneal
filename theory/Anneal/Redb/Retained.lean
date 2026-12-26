-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.LeafCount

@[expose] public section

namespace Anneal.Redb.Retained

/-!
Raw leaf measurements for redb c64caaa41b960e0daa5bb3e06e91f88387c39dda,
src/tree_store/btree_base.rs:593-697,1136-1150. The decoder walks two
columns. The accessors instead compute absolute offsets at particular
indices. Relate these algorithms, including omitted tables, empty fields,
and a final value ending before the end of the allocation.

The final theorem connects a checked left fold over the removed indices
to the row edit used by deletion planning. It specifies the measurements
independently of the MIR memory and borrowing obligations.
-/

/-- Enumerate rows from left to right. Erasing one charges its key
and value bytes and advances the cursor. Every index in the removal
slice must be in bounds, distinct, and strictly increasing. -/
inductive Erases : Nat → List Entry → List Nat → List Entry → Nat → Prop where
  | done (i) : Erases i [] [] [] 0
  | keep {i xs ids kept cut} (e : Entry) (r : Erases (i + 1) xs ids kept cut) :
      Erases i (e :: xs) ids (e :: kept) cut
  | erase {i xs ids kept cut} (e : Entry) (r : Erases (i + 1) xs ids kept cut) :
      Erases i (e :: xs) (i :: ids) kept (e.1.length + e.2.length + cut)

variable {start cut : Nat} {xs kept : List Entry} {ids : List Nat}
  {fmt : Layout} {raw : Bytes}

theorem Erases.bounds (e : Erases start xs ids kept cut) :
    ∀ i, i ∈ ids → start ≤ i ∧ i < start + xs.length := by
  induction e with
  | done _ => intro i h; cases h
  | @keep j xs ids kept cut x r ih =>
    intro i hi
    let ⟨lo, upper⟩ := ih i hi
    rw [Nat.succ_add] at upper
    exact ⟨Nat.le_of_succ_le lo, upper⟩
  | @erase j xs ids kept cut x r ih =>
    intro i hi
    cases hi with
    | head => exact ⟨Nat.le_refl _, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    | tail _ h =>
      let ⟨lo, upper⟩ := ih i h
      rw [Nat.succ_add] at upper
      exact ⟨Nat.le_of_succ_le lo, upper⟩

theorem Erases.count (e : Erases start xs ids kept cut) :
    xs.length = kept.length + ids.length := by
  induction e with
  | done _ => rfl
  | keep _ _ ih =>
    rw [List.length_cons, List.length_cons, Nat.succ_add, ih]
  | erase _ _ ih => exact congrArg Nat.succ ih

theorem Erases.bytes (e : Erases start xs ids kept cut) :
    payloadBytes xs = payloadBytes kept + cut := by
  induction e with
  | done _ => rfl
  | @keep i xs ids kept cut x r ih =>
    change x.1.length + x.2.length + payloadBytes xs =
      x.1.length + x.2.length + payloadBytes kept + cut
    rw [ih, Nat.add_assoc (x.1.length + x.2.length)]
  | @erase i xs ids kept cut x r ih =>
    change x.1.length + x.2.length + payloadBytes xs =
      payloadBytes kept + (x.1.length + x.2.length + cut)
    rw [ih, Nat.add_left_comm (x.1.length + x.2.length)]

theorem Erases.summary (e : Erases 0 xs ids kept cut) :
    ids.length ≤ xs.length ∧ cut ≤ payloadBytes xs ∧
      xs.length - ids.length = kept.length ∧ payloadBytes xs - cut = payloadBytes kept := by
  rw [e.count, e.bytes]
  exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.add_sub_cancel _ _,
    Nat.add_sub_cancel _ _⟩

theorem offsets_le (w : Option Nat) {n m : Nat} (h : n ≤ m) :
    offsets w n ≤ offsets w m := by
  cases w with
  | none => exact Nat.mul_le_mul_left _ h
  | some _ => exact Nat.le_refl _

-- No intermediate subtractions underflow, and all retained occupancy
-- calculations are bounded by the size of the original allocation.
theorem Erases.fits (e : Erases 0 xs ids kept cut) (fit : LeafFits fmt raw xs) :
    leafBytes fmt kept.length (payloadBytes kept) ≤ raw.length := by
  have le : kept.length ≤ xs.length := by rw [e.count]; exact Nat.le_add_right _ _
  have lb : payloadBytes kept ≤ payloadBytes xs := by rw [e.bytes]; exact Nat.le_add_right _ _
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_refl 4) (offsets_le fmt.keyWidth le)) (offsets_le fmt.valueWidth le)) lb)
    fit.2.2.2

/-- Address just after the first i entries of one column. For a
variable width, positions after zero come from the absolute end table.
For a fixed width, the same position uses the column base. -/
def boundary (raw : Bytes) (width : Option Nat) (table base i : Nat) : Option Nat :=
  match width with
  | some w => some (base + w * i)
  | none =>
    match i with
    | 0 => some base
    | j + 1 => readWord raw (table + 4 * j) 4

def distance (limit : Nat) (atPos : Nat → Option Nat) (i j : Nat) : Option Nat :=
  match atPos i, atPos j with
  | some a, some b => if a ≤ b ∧ b ≤ limit then some (b - a) else none
  | _, _ => none

def keyPositions (fmt : Layout) (raw : Bytes) (n : Nat) : Nat → Option Nat :=
  boundary raw fmt.keyWidth 4 (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n)

def valuePositions (fmt : Layout) (raw : Bytes) (n base : Nat) : Nat → Option Nat :=
  boundary raw fmt.valueWidth (4 + offsets fmt.keyWidth n) base

def combineLengths (v k : Option Nat) : Option Nat :=
  match v, k with
  | some a, some b => some (a + b)
  | _, _ => none

/-- As in LeafAccessor, the upper bound is exclusive, and an upper
bound of zero returns immediately. For positive bounds, position zero
of the value column is the last key end. -/
def lengthOfPairs (fmt : Layout) (raw : Bytes) (n i j : Nat) : Option Nat :=
  if j = 0 then some 0
  else if i < n ∧ j ≤ n then
    let keys := keyPositions fmt raw n
    match keys n with
    | some base =>
      combineLengths (distance raw.length (valuePositions fmt raw n base) i j)
        (distance raw.length keys i j)
    | none => none
  else none

/-- A per-position result, independent of the order of probes. -/
inductive Measures {α : Type} (size : α → Nat) (f : Nat → Option Nat) :
    Nat → List α → Prop where
  | nil (i) : Measures size f i []
  | cons {i x rest} (measured : f i = some (size x)) (tail : Measures size f (i + 1) rest) :
      Measures size f i (x :: rest)

private def columnSize (fields : List Bytes) : Nat :=
  fields.foldr (fun x total => x.length + total) 0

private theorem slice_size {a b : Nat} (h : b ≤ raw.length) :
    ((raw.drop a).take (b - a)).length = b - a := by
  have take (xs : Bytes) (i : Nat) (hi : i ≤ xs.length) : (xs.take i).length = i := by
    induction i generalizing xs with
    | zero => rfl
    | succ i ih =>
      cases xs with
      | nil => cases hi
      | cons x xs => exact congrArg Nat.succ (ih xs (Nat.le_of_succ_le_succ hi))
  have drop (xs : Bytes) (i : Nat) : (xs.drop i).length = xs.length - i := by
    induction i generalizing xs with
    | zero => rfl
    | succ i ih =>
      cases xs with
      | nil => exact (Nat.zero_sub _).symm
      | cons x xs => exact (ih xs).trans (Nat.succ_sub_succ_eq_sub _ _).symm
  apply take
  rw [drop]
  exact Nat.sub_le_sub_right h _

private theorem initial (raw : Bytes) (w : Option Nat) (table base : Nat) :
    boundary raw w table base 0 = some base := by
  cases w <;> rfl

private def nextPosition (raw : Bytes) (w : Option Nat) (table i a : Nat) : Option Nat :=
  match w with
  | some d => some (a + d)
  | none => readWord raw (table + 4 * i) 4

private theorem successor {w : Option Nat} {table base i a b : Nat}
    (current : boundary raw w table base i = some a)
    (stop : nextPosition raw w table i a = some b) :
    boundary raw w table base (i + 1) = some b := by
  cases w with
  | none => exact stop
  | some d =>
    change some (base + d * i) = some a at current
    change some (base + d * Nat.succ i) = some b
    rw [Nat.mul_succ, ← Nat.add_assoc, Option.some.inj current]
    exact stop

private theorem segment {limit i j a b : Nat} {positions : Nat → Option Nat}
    (lo : positions i = some a) (hi : positions j = some b) (ok : a ≤ b ∧ b ≤ limit) :
    distance limit positions i j = some (b - a) := by
  unfold distance
  rw [lo, hi]
  exact ite_eq_left ok

/-- Cursor invariant at any row of a partially decoded column. In
particular, fixed-width multiplication and addition land at a validated
offset, and every variable-width table access uses a checked read. -/
private theorem column {w : Option Nat} {table base i n a last : Nat}
    {fields : List Bytes} (origin : a ≤ raw.length)
    (atBase : boundary raw w table base i = some a)
    (read : readColumn raw w n (table + 4 * i) a = some (fields, last)) :
    boundary raw w table base (i + n) = some last ∧
    last = a + columnSize fields ∧ last ≤ raw.length ∧
    Measures List.length
      (fun j => distance raw.length (boundary raw w table base) j (j + 1)) i fields := by
  induction n generalizing i a fields with
  | zero =>
    cases read
    exact ⟨atBase, rfl, origin, .nil i⟩
  | succ n ih =>
    let stop := nextPosition raw w table i a
    change (match stop with
      | none => none
      | some b =>
        if a ≤ b ∧ b ≤ raw.length then
          match readColumn raw w n (table + 4 * i + 4) b with
          | none => none
          | some (rest, finish) =>
            some (((raw.drop a).take (b - a)) :: rest, finish)
        else none) = some (fields, last) at read
    cases step : stop with
    | none => rw [step] at read; cases read
    | some b =>
      have point := successor atBase step
      rw [step] at read
      dsimp only at read
      cases (inferInstance : Decidable (a ≤ b ∧ b ≤ raw.length)) with
      | isTrue ok =>
        rw [ite_eq_left ok] at read
        cases tail : readColumn raw w n (table + 4 * i + 4) b with
        | none => rw [tail] at read; cases read
        | some pair =>
          cases pair with
          | mk rest finish =>
            rw [tail] at read
            cases read
            have shifted : table + 4 * (i + 1) = table + 4 * i + 4 := by
              rw [Nat.mul_succ, Nat.add_assoc]
            rw [← shifted] at tail
            let ⟨endAt, size, bound, trace⟩ := ih ok.2 point tail
            have len := slice_size (a := a) ok.2
            refine ⟨?_, ?_, bound, .cons ?_ trace⟩
            · rw [Nat.succ_add] at endAt
              exact endAt
            · change _ = a + (((raw.drop a).take (b - a)).length + columnSize rest)
              rw [len, ← Nat.add_assoc, Nat.add_sub_of_le ok.1]
              exact size
            · rw [len]
              exact segment atBase point ok
      | isFalse bad => rw [ite_eq_right bad] at read; cases read

private theorem column_total {w : Option Nat} {table base n last : Nat}
    {fields : List Bytes} (origin : base ≤ raw.length)
    (read : readColumn raw w n table base = some (fields, last)) :
    boundary raw w table base n = some last ∧ last ≤ raw.length ∧
    distance raw.length (boundary raw w table base) 0 n = some (columnSize fields) ∧
    Measures List.length
      (fun j => distance raw.length (boundary raw w table base) j (j + 1)) 0 fields := by
  have first := initial raw w table base
  let ⟨point, size, bound, trace⟩ := column origin first read
  rw [Nat.zero_add] at point
  have le : base ≤ last := by rw [size]; exact Nat.le_add_right _ _
  refine ⟨point, bound, ?_, trace⟩
  rw [segment first point ⟨le, bound⟩, size, Nat.add_sub_cancel_left]

/-- The final boundary of the decoded key column is the start of the
value payload. This includes fixed-width and zero-width layouts. -/
theorem column_end {w : Option Nat} {table base n last : Nat} {fields : List Bytes}
    (origin : base ≤ raw.length) (read : readColumn raw w n table base = some (fields,last)) :
    boundary raw w table base n = some last :=
  (column_total origin read).1

def pairSize (e : Entry) : Nat := e.1.length + e.2.length

private theorem zip_total {ks vs : List Bytes} (length : ks.length = vs.length) :
    columnSize vs + columnSize ks = payloadBytes (ks.zip vs) := by
  induction ks generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => cases length
  | cons k ks ih =>
    cases vs with
    | nil => cases length
    | cons v vs =>
      change (v.length + columnSize vs) + (k.length + columnSize ks) =
        k.length + v.length + payloadBytes (ks.zip vs)
      rw [← ih (Nat.succ.inj length), Nat.add_assoc, Nat.add_left_comm (columnSize vs),
        ← Nat.add_assoc, Nat.add_comm v.length]

private theorem zip_measures {keys vals result : Nat → Option Nat} {n i : Nat}
    {ks vs : List Bytes} (bound : i + ks.length = n)
    (join : ∀ j, j < n → result j = combineLengths (vals j) (keys j))
    (left : Measures List.length keys i ks) (right : Measures List.length vals i vs) :
    Measures pairSize result i (ks.zip vs) := by
  induction left generalizing vs with
  | nil => exact .nil _
  | @cons j k ks key _ ih =>
    cases right with
    | nil => exact .nil _
    | @cons _ v vs val rest =>
      have lt : j < n := by
        rw [← bound]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      refine .cons ?_ (ih ?_ rest)
      · rw [join _ lt, key, val]
        exact congrArg some (Nat.add_comm v.length k.length)
      · rw [Nat.succ_add]
        exact bound

/-- Singleton probes used by the mapper agree with the corresponding
decoded rows. The independent all-pairs probe accounts for precisely
the payload and excludes both end tables and the unused page tail. -/
theorem measurements (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) :
    Measures pairSize (fun i => lengthOfPairs fmt raw xs.length i (i + 1)) 0 xs ∧
    lengthOfPairs fmt raw xs.length 0 xs.length = some (payloadBytes xs) := by
  let ⟨ks, vs, last, _, _, keys, vals, rows⟩ := leaf_columns decoded
  have startBound : 4 + offsets fmt.keyWidth xs.length + offsets fmt.valueWidth xs.length ≤
      raw.length := Nat.le_trans (Nat.le_add_right _ _) fit.2.2.2
  let ⟨keyEnd, bound, keySum, keyProbes⟩ := column_total startBound keys
  let ⟨_, _, valueSum, valueProbes⟩ := column_total bound vals
  change keyPositions fmt raw xs.length xs.length = some last at keyEnd
  have pos : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (fit.1 rfl)
    | cons _ _ => exact Nat.succ_pos _
  have combine (i j : Nat) (hj : j ≠ 0) (allowed : i < xs.length ∧ j ≤ xs.length) :
      lengthOfPairs fmt raw xs.length i j =
        combineLengths (distance raw.length (valuePositions fmt raw xs.length last) i j)
          (distance raw.length (keyPositions fmt raw xs.length) i j) := by
    unfold lengthOfPairs
    rw [ite_eq_right hj, ite_eq_left allowed]
    dsimp only
    rw [keyEnd]
  constructor
  · have count : 0 + ks.length = xs.length := by rw [Nat.zero_add, column_length keys]
    have all := zip_measures count
      (result := fun i => lengthOfPairs fmt raw xs.length i (i + 1))
      (fun i lt => combine i (i + 1) (Nat.succ_ne_zero _) ⟨lt, lt⟩)
      keyProbes valueProbes
    rw [← rows] at all
    exact all
  · rw [combine 0 xs.length (Nat.ne_of_gt pos) ⟨pos, Nat.le_refl _⟩]
    unfold keyPositions valuePositions
    rw [valueSum, keySum, rows]
    exact congrArg some (zip_total ((column_length keys).trans (column_length vals).symm))

/-- The removal slice is strictly increasing with all entries in
[start, limit). -/
def ValidIndices (limit : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, i :: more => lo ≤ i ∧ i < limit ∧ ValidIndices limit (i + 1) more

theorem erases_exist (valid : ValidIndices (start + xs.length) start ids) :
    ∃ kept cut, Erases start xs ids kept cut := by
  induction xs generalizing start ids with
  | nil =>
    cases ids with
    | nil => exact ⟨[], 0, .done _⟩
    | cons i more =>
      exact False.elim (Nat.not_lt_of_ge valid.1 valid.2.1)
  | cons x xs ih =>
    have step : start + 1 + xs.length = start + (x :: xs).length := Nat.succ_add _ _
    cases ids with
    | nil =>
      let ⟨kept, cut, tail⟩ := ih (start := start + 1) (ids := []) True.intro
      exact ⟨x :: kept, cut, .keep x tail⟩
    | cons i more =>
      rw [← step] at valid
      cases Nat.lt_or_eq_of_le valid.1 with
      | inl before =>
        let ⟨kept, cut, tail⟩ := ih (start := start + 1) (ids := i :: more) ⟨before, valid.2⟩
        exact ⟨x :: kept, cut, .keep x tail⟩
      | inr same =>
        subst i
        let ⟨kept, cut, tail⟩ := ih (start := start + 1) (ids := more) valid.2.2
        exact ⟨kept, pairSize x + cut, .erase x tail⟩

/-- usize modulus of the 64-bit target used for verification. -/
def limit : Nat := 18446744073709551616

/-- Each mapper forms the exclusive upper index, then the sum folds
from zero in slice order. Check both additions before proceeding. -/
def removedBytes (f : Nat → Option Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | i :: more, acc =>
    if i + 1 < limit then
      match f i with
      | none => none
      | some amount =>
        if acc + amount < limit then removedBytes f more (acc + amount)
        else none
    else none

theorem Erases.fold {f : Nat → Option Nat} {acc : Nat}
    (e : Erases start xs ids kept cut) (points : Measures pairSize f start xs)
    (count : start + xs.length < limit) (budget : acc + cut < limit) :
    removedBytes f ids acc = some (acc + cut) := by
  induction e generalizing acc with
  | done _ => rfl
  | @keep i xs ids kept cut x _ ih =>
    cases points with
    | cons _ rest =>
      refine ih rest ?_ budget
      rw [Nat.succ_add]
      exact count
  | @erase i xs ids kept cut x _ ih =>
    cases points with
    | cons size rest =>
      have tail : i + 1 + xs.length < limit := by
        rw [Nat.succ_add]
        exact count
      have index : i + 1 < limit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) tail
      have remaining : acc + pairSize x + cut < limit := by
        rw [Nat.add_assoc]
        exact budget
      have partialBound : acc + pairSize x < limit :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) remaining
      rw [removedBytes, ite_eq_left index, size]
      dsimp only
      rw [ite_eq_left partialBound, ih rest tail remaining, Nat.add_assoc]
      rfl

/-- The pair measured by the page helper before planning a deletion.
None rejects a missing offset, a backward span, an out-of-bounds read,
or an invalid intermediate sum or subtraction. -/
def retainedAfterRemovals (fmt : Layout) (raw : Bytes) (ids : List Nat) :
    Option (Nat × Nat) :=
  match readWord raw 2 2 with
  | none => none
  | some n =>
    match removedBytes (fun i => lengthOfPairs fmt raw n i (i + 1)) ids 0,
        lengthOfPairs fmt raw n 0 n with
    | some cut, some total =>
      if ids.length ≤ n ∧ cut ≤ total ∧ total < limit then
        some (n - ids.length, total - cut)
      else none
    | _, _ => none

theorem Erases.retained (e : Erases 0 xs ids kept cut)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) (size : raw.length < limit) :
    retainedAfterRemovals fmt raw ids = some (kept.length, payloadBytes kept) := by
  let ⟨points, all⟩ := measurements decoded fit
  let ⟨le, sub, count, bytes⟩ := e.summary
  have valid : payloadBytes xs < limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fit.2.2.2) size
  have bound : xs.length < limit := Nat.lt_of_le_of_lt fit.2.1 (by decide)
  have fold := e.fold (acc := 0) points (by rw [Nat.zero_add]; exact bound)
    (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt sub valid)
  rw [Nat.zero_add] at fold
  unfold retainedAfterRemovals
  rw [leaf_count decoded]
  dsimp only
  rw [fold, all]
  dsimp only
  rw [ite_eq_left (show ids.length ≤ xs.length ∧ cut ≤ payloadBytes xs ∧
    payloadBytes xs < limit from ⟨le, sub, valid⟩), count, bytes]

theorem retained_all (valid : ValidIndices xs.length 0 ids)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) (size : raw.length < limit) :
    ∃ kept cut, Erases 0 xs ids kept cut ∧
      retainedAfterRemovals fmt raw ids = some (kept.length, payloadBytes kept) := by
  let ⟨kept, cut, e⟩ := erases_exist (xs := xs) (start := 0) (ids := ids)
    (by rw [Nat.zero_add]; exact valid)
  exact ⟨kept, cut, e, e.retained decoded fit size⟩

/-- A variable-width page with an empty first value. The two rows
weigh one and three bytes. Deleting the second excludes both tables. -/
theorem remove_variable :
    retainedAfterRemovals variableWidth
      [1,0,2,0, 21,0,0,0, 23,0,0,0, 23,0,0,0, 24,0,0,0, 3,5,6,9] [1] =
        some (1, 1) := rfl

/-- With a fixed key width, the value table starts at byte four. -/
theorem remove_mixed :
    retainedAfterRemovals ⟨4096, by decide, some 1, none⟩
      [1,0,2,0, 14,0,0,0, 16,0,0,0, 3,5,6,9] [0] = some (1, 3) := rfl

theorem remove_all :
    retainedAfterRemovals fixed [1,0,2,0, 3,5, 7,8,9,10, 0] [0, 1] = some (0, 0) := rfl

end Anneal.Redb.Retained
