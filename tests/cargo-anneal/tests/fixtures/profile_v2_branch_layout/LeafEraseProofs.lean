-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafEraseSpec
import Decode
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Sublist

namespace LeafErase
open Spec

-- erase establishes EraseLaw for either header write order. Rows relates
-- the input indices to surviving entries. Packs then joins the two tables
-- and two payloads into one stream so a single move can span regions.
-- remove_index_ranges, remove_indices and remove specialize this result.
-- The proofs concern byte operations, independent of MIR execution.

-- Prefix and suffix framing of an in-place write.
theorem write_middle {pre old data : Bytes} {pos : Nat}
    (atPos : pre.length = pos) (size : old.length = data.length) (tail : Bytes) :
    write (pre ++ old ++ tail) pos data = pre ++ data ++ tail := by
  have stop : (pre ++ old).length = pos + data.length := by
    rw [List.length_append, atPos, size]
  unfold write
  rw [List.drop_left' stop, List.append_assoc pre old, List.take_left' atPos]

theorem write_safe {page data : Bytes} {pos : Nat}
    (room : pos + data.length ≤ page.length) :
    let out := write page pos data
    out.length = page.length ∧ out.take pos = page.take pos ∧
    read out pos data.length = data ∧
    out.take (pos + data.length) = page.take pos ++ data ∧
    out.drop (pos + data.length) = page.drop (pos + data.length) := by
  have start := List.length_take_of_le
    (Nat.le_trans (Nat.le_add_right _ _) room)
  have stop : (page.take pos ++ data).length = pos + data.length := by
    rw [List.length_append, start]
  dsimp only [write, read]
  refine ⟨?_, ?_, ?_, List.take_left' stop, List.drop_left' stop⟩
  · rw [List.length_append, stop, List.length_drop, Nat.add_sub_of_le room]
  · rw [List.append_assoc, List.take_left' start]
  · rw [List.append_assoc, List.drop_left' start, List.take_left]

theorem take_earlier {a b : Bytes} {i j : Nat} (eq : a.take i = b.take i)
    (earlier : j ≤ i) : a.take j = b.take j := by
  have e := congrArg (List.take j) eq
  rw [List.take_take, List.take_take, Nat.min_eq_left earlier] at e
  exact e

theorem drop_later {a b : Bytes} {i j : Nat} (eq : a.drop i = b.drop i)
    (later : i ≤ j) : a.drop j = b.drop j := by
  have e := congrArg (List.drop (j - i)) eq
  rw [List.drop_drop, List.drop_drop, Nat.add_sub_of_le later] at e
  exact e

theorem read_length {page : Bytes} {src stop : Nat}
    (bound : stop ≤ page.length) :
    (read page src (stop - src)).length = stop - src := by
  apply List.length_take_of_le
  rw [List.length_drop]
  exact Nat.sub_le_sub_right bound _

-- Both helpers may omit the copy for an empty interval or equal cursors.
theorem move_empty (page : Bytes) (src dst : Nat) :
    move page src dst src = page := by
  unfold move read write
  rw [Nat.sub_self, List.take_zero, List.append_nil]
  exact List.take_append_drop _ _

private theorem take_two {α : Type} {xs : List α} {i j : Nat} :
    xs.take (i + j) = xs.take i ++ (xs.drop i).take j := by
  have split := List.take_append_drop i (xs.take (i + j))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right i j)] at split
  rw [List.take_drop]
  exact split.symm

theorem move_self {page : Bytes} {src stop : Nat} (bound : stop ≤ page.length) :
    move page src src stop = page := by
  have size := read_length (src := src) bound
  unfold move write
  rw [size]
  unfold read
  rw [← take_two, List.take_append_drop]

theorem move_safe {page : Bytes} {src dst stop : Nat}
    (left : dst ≤ src) (order : src ≤ stop) (bound : stop ≤ page.length) :
    Copied page (move page src dst stop) src dst stop ∧
    (move page src dst stop).take (dst + (stop - src)) =
      page.take dst ++ read page src (stop - src) := by
  have last : dst + (stop - src) ≤ stop := by
    exact Nat.le_trans (Nat.add_le_add_right left _)
      (Nat.le_of_eq (Nat.add_sub_of_le order))
  have size := read_length (src := src) bound
  have room : dst + (read page src (stop - src)).length ≤ page.length := by
    rw [size]
    exact Nat.le_trans last bound
  have h := write_safe room
  dsimp only at h
  rw [size] at h
  let ⟨len, pre, data, endEq, rest⟩ := h
  exact ⟨⟨⟨left, order, bound, last⟩, len, pre, data, rest,
    drop_later rest last⟩, endEq⟩

-- A description of the input stream by contiguous live and deleted chunks.
-- Live chunks can cross region boundaries. The compactors see just the holes.
inductive Packs : Nat → Bytes → List Span → Bytes → Prop where
  | done (pos : Nat) : Packs pos [] [] []
  | keep {pos data hs out} (chunk : Bytes)
      (rest : Packs (pos + chunk.length) data hs out) :
      Packs pos (chunk ++ data) hs (chunk ++ out)
  | skip {pos data hs out} (chunk : Bytes)
      (rest : Packs (pos + chunk.length) data hs out) :
      Packs pos (chunk ++ data) (⟨pos, pos + chunk.length⟩ :: hs) out

theorem Packs.append {pos a ah x b bh y}
    (first : Packs pos a ah x) (second : Packs (pos + a.length) b bh y) :
    Packs pos (a ++ b) (ah ++ bh) (x ++ y) := by
  induction first with
  | done pos => exact second
  | keep chunk _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at second
    rw [List.append_assoc, List.append_assoc]
    exact .keep chunk (ih second)
  | skip chunk _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at second
    rw [List.append_assoc]
    exact .skip chunk (ih second)

-- Waiting bytes are the start of the current live run. They are read in
-- one copy at the next hole or at the end of the used part of the page.
theorem Packs.execute {pos data hs out} (h : Packs pos data hs out)
    (page waiting tail : Bytes) {src dst limit : Nat} (left : dst ≤ src)
    (here : src + waiting.length = pos)
    (unread : page.drop src = waiting ++ data ++ tail)
    (finish : pos + data.length = limit) (space : limit ≤ page.length) :
    let result := sweep limit page src dst hs
    SweepSafe limit page src dst hs ∧
    result.1.length = page.length ∧
    result.2 = dst + waiting.length + out.length ∧
    result.1.take result.2 = page.take dst ++ waiting ++ out ∧
    result.1.drop limit = page.drop limit := by
  induction h generalizing page waiting src dst with
  | done pos =>
    change pos = limit at finish
    subst pos
    subst limit
    rw [List.append_nil] at unread
    have gap := Nat.le_add_right src waiting.length
    let ⟨safe, pre⟩ := move_safe left gap space
    rw [Nat.add_sub_cancel_left, read, unread, List.take_left] at pre
    dsimp only [sweep, SweepSafe]
    rw [Nat.add_sub_cancel_left, List.append_nil]
    exact ⟨safe, safe.2.1, rfl, pre, safe.2.2.2.2.2⟩
  | keep chunk _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at finish
    rw [← List.append_assoc waiting] at unread
    have next := ih page (waiting ++ chunk) left
      (by rw [List.length_append, ← Nat.add_assoc, here]) unread finish space
    dsimp only at next ⊢
    rw [List.length_append, ← Nat.add_assoc] at next
    rw [List.length_append, ← Nat.add_assoc]
    simp only [List.append_assoc] at next ⊢
    exact next
  | @skip pos data hs out chunk _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at finish
    have gap : src ≤ pos := by rw [← here]; exact Nat.le_add_right _ _
    have skip := Nat.le_add_right pos chunk.length
    have stop : pos + chunk.length ≤ limit := by
      rw [← finish]
      exact Nat.le_add_right _ _
    have bound := Nat.le_trans (Nat.le_trans skip stop) space
    let ⟨safe, pre⟩ := move_safe left gap bound
    let after := move page src dst pos
    have delta : pos - src = waiting.length := by
      rw [← here, Nat.add_sub_cancel_left]
    rw [delta, read, unread, List.append_assoc, List.take_left] at pre
    have later := safe.2.2.2.2.2
    have rest : after.drop (pos + chunk.length) = [] ++ data ++ tail := by
      rw [← List.drop_drop, later]
      rw [← here, ← List.drop_drop, unread, List.append_assoc,
        List.drop_left, List.append_assoc, List.drop_left]
      rfl
    have step := ih after [] (Nat.le_trans safe.1.2.2.2 skip) rfl rest finish
      (by rw [safe.2.1]; exact space)
    dsimp only at step ⊢
    let ⟨ok, len, dest, bytes, frame⟩ := step
    have copied : after.take (dst + (pos - src)) = page.take dst ++ waiting := by
      rw [delta]
      exact pre
    rw [List.append_nil, copied] at bytes
    have endEq := dest.trans (congrArg (fun n => dst + n + out.length) delta)
    exact ⟨⟨safe, skip, stop, ok⟩, len.trans safe.2.1, endEq, bytes,
      frame.trans (drop_later later (Nat.le_trans skip stop))⟩

-- The order is non-strict on bytes. Two distinct removed indices may
-- denote identical empty fields, or their ranges may meet at a boundary.
theorem SweepSafe.ordered {limit page src dst hs}
    (h : SweepSafe limit page src dst hs) :
    hs.Pairwise (fun a b => a.stop ≤ b.start) ∧
    ∀ r, r ∈ hs → src ≤ r.start ∧ r.start ≤ r.stop ∧ r.stop ≤ limit := by
  induction hs generalizing page src dst with
  | nil => exact ⟨.nil, fun _ mem => nomatch mem⟩
  | cons r rs ih =>
    let ⟨copy, lo, hi, rest⟩ := h
    let ⟨order, bounds⟩ := ih rest
    refine ⟨.cons (fun a ha => (bounds a ha).1) order, ?_⟩
    intro t ht
    cases List.mem_cons.mp ht with
    | inl e => subst t; exact ⟨copy.1.2.1, lo, hi⟩
    | inr mem =>
      let ⟨after, valid⟩ := bounds t mem
      exact ⟨Nat.le_trans copy.1.2.1 (Nat.le_trans lo after), valid⟩

-- The index scan carries the next key and value starts. A skip consumes
-- exactly one range pair. A keep cannot consume a pending deletion.
inductive Rows : Nat → Nat → Nat → List Entry → List Removal → List Entry →
    Prop where
  | done (i k v : Nat) : Rows i k v [] [] []
  | keep {i k v xs ds ys} (x : Entry) (live : nextRemoval i ds = none)
      (rest : Rows (i + 1) (k + x.1.length) (v + x.2.length) xs ds ys) :
      Rows i k v (x :: xs) ds (x :: ys)
  | skip {i k v xs ds ys} (x : Entry)
      (rest : Rows (i + 1) (k + x.1.length) (v + x.2.length) xs ds ys) :
      Rows i k v (x :: xs)
        (⟨i, ⟨k, k + x.1.length⟩, ⟨v, v + x.2.length⟩⟩ :: ds) ys

theorem bytePos_succ (base i : Nat) (x : Bytes) (xs : List Bytes) :
    bytePos base (x :: xs) (i + 1) = bytePos (base + x.length) xs i := by
  unfold bytePos
  rw [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc]

theorem field_zero (a : Nat) (b : Bytes) (bs : List Bytes) :
    field a (b :: bs) 0 = ⟨a, a + b.length⟩ := by
  simp only [field, bytePos, List.take_zero, List.take_succ_cons,
    List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_nil, Nat.add_zero]

private theorem ranges_later {i : Nat} {indices : List Nat}
    (later : ∀ j, j ∈ indices → i < j)
    (k v : Nat) (x : Entry) (xs : List Entry) :
    ranges k v i (x :: xs) indices =
      ranges (k + x.1.length) (v + x.2.length) (i + 1) xs indices := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    have step : j - i = j - (i + 1) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt (later j (.head _)))]
    have tail := ih (fun n mem => later n (.tail _ mem))
    unfold ranges at tail ⊢
    rw [List.map_cons, tail]
    simp only [List.map_cons, field, step, bytePos_succ]

-- Nat.beq_eq gives the comparison law directly without importing the
-- quotient-dependent generic Decidable instance for list membership.
theorem selected {i : Nat} {indices : List Nat} :
    indices.contains i = true ↔ i ∈ indices := by
  induction indices with
  | nil => exact ⟨(fun h => nomatch h), fun h => nomatch h⟩
  | cons j js ih =>
    rw [List.contains_cons, Bool.or_eq_true,
      show ((i == j) = true) = (i = j) from Nat.beq_eq, ih, List.mem_cons]

private theorem survivors_later {i j : Nat} (earlier : j < i)
    (indices : List Nat) (xs : List Entry) :
    survivors (j :: indices) i xs = survivors indices i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have skip : (i == j) = false := by
      cases h : (i == j) with
      | false => rfl
      | true => exact False.elim (Nat.ne_of_gt earlier (Nat.eq_of_beq_eq_true h))
    simp only [survivors, List.contains_cons, skip, Bool.false_or,
      ih (Nat.lt_succ_of_lt earlier)]

private theorem rows_from {xs : List Entry} {indices : List Nat} {i : Nat}
    (sorted : indices.Pairwise (fun a b => a < b))
    (bounds : ∀ j, j ∈ indices → i ≤ j ∧ j < i + xs.length)
    (k v : Nat) :
    Rows i k v xs (ranges k v i xs indices) (survivors indices i xs) := by
  induction xs generalizing i indices k v with
  | nil =>
    cases indices with
    | nil => exact .done _ _ _
    | cons j js =>
      let ⟨lo, hi⟩ := bounds j (.head _)
      exact False.elim (Nat.not_lt_of_le lo hi)
  | cons x xs ih =>
    have endEq : i + (x :: xs).length = i + 1 + xs.length := by
      rw [List.length_cons, Nat.add_succ, Nat.succ_add]
    cases Decidable.em (indices.contains i = true) with
    | inl found =>
      have mem := selected.mp found
      cases indices with
      | nil => exact False.elim (List.not_mem_nil mem)
      | cons j js =>
        have eq : i = j := by
          cases List.mem_cons.mp mem with
          | inl e => exact e
          | inr h =>
            exact False.elim (Nat.not_lt_of_le (bounds j (.head _)).1
              ((List.pairwise_cons.mp sorted).1 i h))
        subst j
        let ⟨later, rest⟩ := List.pairwise_cons.mp sorted
        have next := ih rest (i := i + 1) (fun j h =>
          ⟨later j h, endEq ▸ (bounds j (.tail _ h)).2⟩)
          (k + x.1.length) (v + x.2.length)
        rw [survivors, ite_eq_left found,
          survivors_later (Nat.lt_succ_self i)]
        rw [← ranges_later later k v x xs] at next
        rw [ranges, List.map_cons, Nat.sub_self, List.map_cons, List.map_cons,
          field_zero, field_zero]
        exact .skip x next
    | inr notMem =>
      have later : ∀ j, j ∈ indices → i < j := fun j h =>
        Nat.lt_of_le_of_ne (bounds j h).1 (fun eq => notMem (selected.mpr (eq ▸ h)))
      have live : nextRemoval i (ranges k v i (x :: xs) indices) = none := by
        cases indices with
        | nil => rfl
        | cons j js =>
          rw [ranges, List.map_cons, nextRemoval]
          exact ite_eq_right (Nat.ne_of_gt (later j (.head _)))
      have keep := ih sorted (i := i + 1) (fun j h =>
        ⟨later j h, endEq ▸ (bounds j h).2⟩)
        (k + x.1.length) (v + x.2.length)
      rw [survivors, ite_eq_right notMem]
      apply Rows.keep x live
      rw [ranges_later later]
      exact keep

theorem rows {xs : List Entry} {indices : List Nat}
    (legal : Legal xs.length indices) (c : Config) :
    Rows 0 (keyStart c xs.length) (valueStart c xs) xs (plan c xs indices)
      (survivors indices 0 xs) := by
  apply rows_from legal.1
  intro j h
  rw [Nat.zero_add]
  exact ⟨Nat.zero_le _, legal.2 j h⟩

theorem plan_length (c : Config) (xs : List Entry) (indices : List Nat) :
    (plan c xs indices).length = indices.length := List.length_map _

-- Projection recovers the two vectors that remove_indices builds from
-- entry_ranges, in exactly the input order (including empty fields).
theorem plan_ranges (c : Config) (xs : List Entry) (indices : List Nat) :
    let ds := plan c xs indices
    ds.map Removal.index = indices ∧
    ds.map Removal.key =
      indices.map (field (keyStart c xs.length) (xs.map Prod.fst)) ∧
    ds.map Removal.value =
      indices.map (field (valueStart c xs) (xs.map Prod.snd)) := by
  dsimp only [plan, ranges]
  induction indices with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i is ih =>
    exact ⟨congrArg (List.cons i) ih.1,
      congrArg (List.cons (field (keyStart c xs.length) (xs.map Prod.fst) i))
        ih.2.1,
      congrArg (List.cons (field (valueStart c xs) (xs.map Prod.snd) i))
        ih.2.2⟩

theorem legal_single {n i : Nat} (lt : i < n) : Legal n [i] := by
  refine ⟨.cons (fun _ h => nomatch h) .nil, ?_⟩
  intro j h
  rw [List.mem_singleton.mp h]
  exact lt

-- remove_indices checks windows(2) and the last index. These two checks
-- imply the all-pairs order and the bound on every element used by rows.
theorem legal_of_windows {n : Nat} {indices : List Nat}
    (adjacent : ∀ i a b, indices[i]? = some a → indices[i + 1]? = some b → a < b)
    (last : ∀ a, indices.getLast? = some a → a < n) : Legal n indices := by
  induction indices with
  | nil => exact ⟨.nil, fun _ h => nomatch h⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact legal_single (last x rfl)
    | cons y ys =>
      have tail := ih (fun i a b l r => adjacent (i + 1) a b l r)
        (fun a h => last a (List.getLast?_cons_cons.trans h))
      have next := adjacent 0 x y rfl rfl
      have later : ∀ j, j ∈ y :: ys → x < j := by
        intro j mem
        cases List.mem_cons.mp mem with
        | inl eq => subst j; exact next
        | inr rest =>
          exact Nat.lt_trans next ((List.pairwise_cons.mp tail.1).1 j rest)
      refine ⟨.cons later tail.1, ?_⟩
      intro j mem
      cases List.mem_cons.mp mem with
      | inl eq =>
        subst j
        exact Nat.lt_trans next (tail.2 y (.head _))
      | inr rest => exact tail.2 _ rest

theorem Rows.count {i k v xs ds ys} (h : Rows i k v xs ds ys) :
    ys.length + ds.length = xs.length := by
  induction h with
  | done => rfl
  | keep x _ _ ih => rw [List.length_cons, List.length_cons, Nat.succ_add, ih]
  | skip x _ ih => rw [List.length_cons, List.length_cons, Nat.add_succ, ih]

-- Split update_removed_indices after j original rows. pre.length is the
-- number of indices consumed, and the totals over pre are precisely the
-- two byte counters. At the end, Rows on the empty suffix forces post = [].
theorem Rows.scan_prefix {i k v xs ds ys} (h : Rows i k v xs ds ys)
    (c : Config) (vt dk dv j : Nat) (bound : j ≤ xs.length) :
    ∃ pre post, ds = pre ++ post ∧
      (∀ d, d ∈ pre → d.index < i + j) ∧
      (∃ k' v' rest, Rows (i + j) k' v' (xs.drop j) post rest) ∧
      adjustments c vt xs.length i ds dk dv =
        adjustments c vt j i ds dk dv ++
        adjustments c vt (xs.length - j) (i + j) post
          (dk + total Removal.key pre) (dv + total Removal.value pre) := by
  induction j generalizing i k v xs ds ys dk dv with
  | zero =>
    exact ⟨[], ds, rfl, (fun _ mem => nomatch mem), ⟨k, v, ys, h⟩, rfl⟩
  | succ j ih =>
    cases h with
    | done => exact False.elim (Nat.not_succ_le_zero _ bound)
    | @keep i k v xs ds ys x live rest =>
      let ⟨pre, post, cut, earlier, later, eq⟩ :=
        ih rest dk dv (Nat.le_of_succ_le_succ bound)
      rw [Nat.add_succ, ← Nat.succ_add]
      refine ⟨pre, post, cut, earlier, later, ?_⟩
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub, adjustments.eq_2, live,
        adjustments.eq_2 c vt i ds dk dv j, live]
      dsimp only
      simp only [eq, List.append_assoc]
    | @skip i k v xs ds ys x rest =>
      let ⟨pre, post, cut, earlier, later, eq⟩ :=
        ih rest (dk + x.1.length) (dv + x.2.length)
          (Nat.le_of_succ_le_succ bound)
      rw [Nat.add_succ, ← Nat.succ_add]
      let d : Removal := ⟨i, ⟨k, k + x.1.length⟩, ⟨v, v + x.2.length⟩⟩
      refine ⟨d :: pre, post, congrArg (List.cons d) cut, ?_, later, ?_⟩
      · intro r mem
        cases List.mem_cons.mp mem with
        | inl e => subst r; exact Nat.le_add_right _ _
        | inr mem => exact earlier _ mem
      · simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, adjustments,
          nextRemoval, ite_true, List.tail_cons, total, d, Span.len,
          Nat.add_sub_cancel_left, ← Nat.add_assoc]
        exact eq

theorem Rows.sublist {i k v xs ds ys} (h : Rows i k v xs ds ys) :
    ys.Sublist xs := by
  induction h with
  | done => exact .refl _
  | keep x _ _ ih => exact .cons_cons x ih
  | skip x _ ih => exact .cons x ih

theorem Rows.payloads {i k v xs ds ys} (h : Rows i k v xs ds ys) :
    Packs k (xs.map Prod.fst).flatten (ds.map Removal.key)
      (ys.map Prod.fst).flatten ∧
    Packs v (xs.map Prod.snd).flatten (ds.map Removal.value)
      (ys.map Prod.snd).flatten := by
  induction h with
  | done => exact ⟨.done _, .done _⟩
  | keep x _ _ ih => exact ⟨.keep x.1 ih.1, .keep x.2 ih.2⟩
  | skip x _ ih => exact ⟨.skip x.1 ih.1, .skip x.2 ih.2⟩

theorem Rows.bytes {i k v xs ds ys} (h : Rows i k v xs ds ys) :
    (ys.map Prod.fst).flatten.length + total Removal.key ds =
      (xs.map Prod.fst).flatten.length ∧
    (ys.map Prod.snd).flatten.length + total Removal.value ds =
      (xs.map Prod.snd).flatten.length := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | keep x _ _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append,
      Nat.add_assoc, ih.1, ih.2, and_self]
  | skip x _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append,
      total, Span.len, Nat.add_sub_cancel_left]
    constructor
    · rw [Nat.add_left_comm, ih.1]
    · rw [Nat.add_left_comm, ih.2]

theorem slot_eq (w : Option Nat) (base n : Nat) :
    slot w base n = base + offsetBytes n w.isSome := by
  cases w with
  | none => rfl
  | some _ => simp only [slot, stride, offsetBytes, Option.isSome_some,
      ite_true, Nat.zero_mul]

theorem keyStart_eq (c : Config) (n : Nat) :
    keyStart c n = 4 + ptrBytes c n := by
  unfold keyStart ptrBytes
  rw [Nat.add_mul, ← Nat.add_assoc, ← slot_eq, ← slot_eq]
  rfl

theorem keyStart_slot (c : Config) (n : Nat) :
    slot c.valueWidth (valueTable c n) n = keyStart c n := by
  rw [slot_eq, valueTable, slot_eq]
  rfl

theorem end_eq (c : Config) (xs : List Entry) :
    valueStart c xs + (xs.map Prod.snd).flatten.length = leafSize c xs :=
  Nat.add_assoc _ _ _

-- These equalities avoid using truncated subtraction for the new starts.
-- They also identify the cumulative shifts before either scan has seen a row.
theorem Rows.starts {i k v xs ds ys} (h : Rows i k v xs ds ys) (c : Config) :
    keyStart c ys.length + ptrBytes c ds.length = keyStart c xs.length ∧
    valueStart c ys + (ptrBytes c ds.length + total Removal.key ds) =
      valueStart c xs ∧
    leafSize c ys + ptrBytes c ds.length + total Removal.key ds +
      total Removal.value ds = leafSize c xs := by
  have keys : keyStart c ys.length + ptrBytes c ds.length =
      keyStart c xs.length := by
    rw [keyStart_eq, keyStart_eq, ← h.count, ptrBytes, ptrBytes, ptrBytes,
      Nat.mul_add, Nat.add_assoc]
  have vals : valueStart c ys + (ptrBytes c ds.length + total Removal.key ds) =
      valueStart c xs := by
    unfold valueStart
    rw [← Nat.add_assoc, Nat.add_right_comm _ _ (ptrBytes c ds.length), keys,
      Nat.add_assoc, h.bytes.1]
  refine ⟨keys, vals, ?_⟩
  rw [← end_eq, ← end_eq, Nat.add_assoc _ (ptrBytes c ds.length),
    Nat.add_right_comm _ _ (ptrBytes c ds.length + total Removal.key ds),
    vals, Nat.add_assoc, h.bytes.2]

-- retained_after_removals subtracts the removed payload separately from
-- the count. A zero payload may still leave live entries.
theorem retained_after_removals {xs : List Entry} {indices : List Nat}
    (legal : Legal xs.length indices) (c : Config) :
    let ds := plan c xs indices
    let ys := survivors indices 0 xs
    let removed := total Removal.key ds + total Removal.value ds
    indices.length ≤ xs.length ∧ xs.length - indices.length = ys.length ∧
    removed ≤ payload xs ∧ payload xs - removed = payload ys := by
  have h := rows legal c
  have count := h.count
  rw [plan_length] at count
  have remain {a b c : Nat} (e : a + b = c) : b ≤ c ∧ c - b = a := by
    rw [← e, Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _, rfl⟩
  have bytes : payload (survivors indices 0 xs) +
      (total Removal.key (plan c xs indices) +
        total Removal.value (plan c xs indices)) = payload xs := by
    unfold payload
    rw [Nat.add_add_add_comm, h.bytes.1, h.bytes.2]
  exact ⟨(remain count).1, (remain count).2, remain bytes⟩

-- A pointer update reads its current slot. Both representability and the
-- subtraction guard follow from the old end and the amount being removed.
theorem shift_safe {pos old amount : Nat} {pre : Bytes}
    (atSlot : pre.length = pos) (fits : old < 4294967296) (le : amount ≤ old)
    (tail : Bytes) :
    let page := pre ++ little 4 old ++ tail
    ShiftSafe page ⟨pos, amount⟩ ∧
    shiftEnd page ⟨pos, amount⟩ = pre ++ little 4 (old - amount) ++ tail := by
  have readSlot {n} (valid : n < 4294967296) :
      readNat 4 ((pre ++ little 4 n ++ tail).drop pos) = n := by
    rw [List.append_assoc, List.drop_left' atSlot]
    exact Decode.number (w := 4) valid _
  let page := pre ++ little 4 old ++ tail
  have room : pos + 4 ≤ page.length := by
    unfold page
    rw [List.length_append, List.length_append, atSlot, Tree.little_length]
    exact Nat.le_add_right _ _
  have written : shiftEnd page ⟨pos, amount⟩ =
      pre ++ little 4 (old - amount) ++ tail := by
    dsimp only [shiftEnd, page]
    rw [readSlot fits]
    exact write_middle atSlot (by rw [Tree.little_length, Tree.little_length]) _
  have frame := write_safe (page := page) (data := little 4 (old - amount))
    (pos := pos) (by rw [Tree.little_length]; exact room)
  dsimp only at frame
  rw [Tree.little_length] at frame
  have data : readNat 4 (page.drop pos) = old := readSlot fits
  refine ⟨?_, written⟩
  change ShiftSafe page ⟨pos, amount⟩
  dsimp only [ShiftSafe]
  rw [data]
  refine ⟨room, le, fits, ?_, ?_⟩
  · rw [written, readSlot (Nat.lt_of_le_of_lt (Nat.sub_le old amount) fits),
      Nat.sub_add_cancel le]
  · dsimp only [shiftEnd]
    rw [data]
    exact ⟨frame.1, frame.2.1, frame.2.2.2.2⟩

private def Changes (page : Bytes) (steps : List Shift) (out : Bytes) : Prop :=
  UpdatesSafe page steps ∧ patch page steps = out

private theorem Changes.thenDo {a b c first second}
    (h : Changes a first b) (k : Changes b second c) :
    Changes a (first ++ second) c := by
  induction first generalizing a with
  | nil =>
    have e : a = b := h.2
    subst a
    exact k
  | cons s ss ih =>
    have next := ih (a := shiftEnd a s) ⟨h.1.2, h.2⟩
    exact ⟨⟨h.1.1, next.1⟩, next.2⟩

private def cell (w : Option Nat) (n : Nat) : Bytes :=
  if w.isSome then [] else little 4 n

private theorem cell_len (w : Option Nat) (n : Nat) :
    (cell w n).length = stride w := by
  cases w with
  | none => exact Tree.little_length _ _
  | some _ => rfl

private theorem offsets_cons (w : Option Nat) (pos : Nat)
    (x : Bytes) (xs : List Bytes) :
    offsets w pos (x :: xs) =
      cell w (pos + x.length) ++ offsets w (pos + x.length) xs := by
  cases w <;> rfl

private theorem fits_tail {w : Option Nat} {pos x xs}
    (h : fitsColumn w pos (x :: xs)) :
    fitsColumn w (pos + x.length) xs := by
  cases w with
  | none =>
    change pos + (x :: xs).flatten.length < _ at h
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at h
    exact h
  | some _ => exact fun y hy => h y (.tail _ hy)

private theorem slot_next (w : Option Nat) (base i : Nat) :
    slot w base (i + 1) = slot w base i + stride w := by
  unfold slot
  rw [Nat.mul_succ, Nat.add_assoc]

-- The unexamined key slots precede the already examined value slots.
-- A cell transformation works under any prefix and suffix, including
-- both of those pieces and all the untouched payload.
private def CellEdit (pos width : Nat) (old new : Bytes)
    (steps : List Shift) : Prop :=
  old.length = width ∧ new.length = width ∧
  ∀ pre tail : Bytes, pre.length = pos →
    Changes (pre ++ old ++ tail) steps (pre ++ new ++ tail)

private theorem cell_live {w : Option Nat} {base next delta x xs}
    (h : fitsColumn w base (x :: xs)) (shift : next + delta = base)
    (table i : Nat) :
    CellEdit (slot w table i) (stride w) (cell w (base + x.length))
      (cell w (next + x.length)) (shifts w table i delta) := by
  refine ⟨cell_len _ _, cell_len _ _, ?_⟩
  intro pre tail loc
  cases w with
  | some _ => exact ⟨True.intro, rfl⟩
  | none =>
    have fits : base + x.length < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fits_tail h)
    have old : base + x.length = next + x.length + delta := by
      rw [← shift, Nat.add_right_comm]
    have le : delta ≤ base + x.length := by rw [old]; exact Nat.le_add_left _ _
    let ⟨safe, result⟩ := shift_safe loc fits le tail
    rw [(Nat.sub_eq_iff_eq_add le).mpr old] at result
    exact ⟨⟨safe, True.intro⟩, result⟩

private theorem cell_dead (w : Option Nat) (table i n : Nat) :
    CellEdit (slot w table i) (stride w) (cell w n) (cell w n) [] :=
  ⟨cell_len _ _, cell_len _ _, fun _ _ _ => ⟨True.intro, rfl⟩⟩

private def TableEdit (c : Config) (vt i : Nat) (keys vals kt vt' : Bytes)
    (steps : List Shift) : Prop :=
  ∀ pre mid tail : Bytes, pre.length = slot c.keyWidth 4 i →
    (pre ++ keys ++ mid).length = slot c.valueWidth vt i →
    Changes (pre ++ keys ++ mid ++ vals ++ tail) steps
      (pre ++ kt ++ mid ++ vt' ++ tail)

-- Update the two cells for one row in scan order. The new cells have
-- exactly their old widths, so neither write changes the next addresses.
private theorem table_step {c : Config} {vt i k k' v v' ks vs kt vt' a b rest}
    (key : CellEdit (slot c.keyWidth 4 i) (stride c.keyWidth) k k' a)
    (val : CellEdit (slot c.valueWidth vt i) (stride c.valueWidth) v v' b)
    (later : TableEdit c vt (i + 1) ks vs kt vt' rest) :
    TableEdit c vt i (k ++ ks) (v ++ vs) (k' ++ kt) (v' ++ vt')
      (a ++ b ++ rest) := by
  intro pre mid tail hk hv
  have old : (pre ++ k' ++ ks ++ mid).length = slot c.valueWidth vt i := by
    rw [← hv]
    simp only [List.length_append, key.1, key.2.1, Nat.add_assoc]
  have first := key.2.2 pre (ks ++ mid ++ v ++ vs ++ tail) hk
  have second := val.2.2 (pre ++ k' ++ ks ++ mid) (vs ++ tail) old
  have next := later (pre ++ k') (mid ++ v') tail
    (by rw [List.length_append, hk, key.2.1, slot_next])
    (by rw [← List.append_assoc, List.length_append, old, val.2.1, slot_next])
  simp only [List.append_assoc] at first second next ⊢
  exact first.thenDo (second.thenDo next)

-- The table still has a slot for every original row. After its holes are
-- deleted it must contain precisely the absolute ends for the live rows.
private def Rebased (one : Bool) (w : Option Nat) (table i : Nat)
    (ds : List Removal) (xs : List Bytes) (next : Nat) (ys : List Bytes)
    (data : Bytes) : Prop :=
  data.length = stride w * xs.length ∧
  Packs (slot w table i) data (slots one w table ds) (offsets w next ys)

private theorem rebase_done (one : Bool) (w : Option Nat) (table i next : Nat) :
    Rebased one w table i [] [] next [] [] := by
  refine ⟨(Nat.mul_zero _).symm, ?_⟩
  cases w <;> cases one <;> exact .done _

private theorem rebase_keep {one w table i ds xs next ys data} {x : Bytes}
    (h : Rebased one w table (i + 1) ds xs (next + x.length) ys data) :
    Rebased one w table i ds (x :: xs) next (x :: ys)
      (cell w (next + x.length) ++ data) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append, cell_len, h.1, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
  · rw [offsets_cons]
    apply Packs.keep
    rw [cell_len, ← slot_next]
    exact h.2

private theorem rebase_skip {one w table i ds xs next ys data}
    (h : Rebased one w table (i + 1) ds xs next ys data)
    (x : Bytes) (n : Nat) (k v : Span) :
    Rebased one w table i (⟨i, k, v⟩ :: ds) (x :: xs) next ys
      (cell w n ++ data) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append, cell_len, h.1, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
  · have skip := Packs.skip (cell w n) (pos := slot w table i)
      (show Packs (slot w table i + (cell w n).length) data
        (slots one w table ds) (offsets w next ys) from
        by rw [cell_len, ← slot_next]; exact h.2)
    rw [cell_len] at skip
    cases w with
    | none => exact skip
    | some width =>
      cases one with
      | true => exact skip
      | false =>
        have rest := h.2
        rw [slot_next, show stride (some width) = 0 from rfl] at rest
        exact rest

private theorem Rows.rebase {i k v xs ds ys} (h : Rows i k v xs ds ys)
    {c : Config} (one : Bool) (vt : Nat)
    (hk : fitsColumn c.keyWidth k (xs.map Prod.fst))
    (hv : fitsColumn c.valueWidth v (xs.map Prod.snd))
    {kn vn dk dv} (key : kn + dk = k) (val : vn + dv = v) :
    ∃ kt vt',
      Rebased one c.keyWidth 4 i ds (xs.map Prod.fst) kn (ys.map Prod.fst) kt ∧
      Rebased one c.valueWidth vt i ds (xs.map Prod.snd) vn (ys.map Prod.snd) vt' ∧
      TableEdit c vt i (offsets c.keyWidth k (xs.map Prod.fst))
        (offsets c.valueWidth v (xs.map Prod.snd)) kt vt'
        (adjustments c vt xs.length i ds dk dv) := by
  induction h generalizing kn vn dk dv with
  | done =>
    refine ⟨[], [], rebase_done _ _ _ _ _, rebase_done _ _ _ _ _, ?_⟩
    intro pre mid tail _ _
    have empty (w : Option Nat) (b : Nat) : offsets w b [] = [] := by
      cases w <;> rfl
    simp only [List.map_nil, empty]
    exact ⟨True.intro, rfl⟩
  | @keep i k v xs ds ys x live _ ih =>
    rw [List.map_cons] at hk hv
    let ⟨kt, vt', keyPack, valPack, later⟩ :=
      ih (fits_tail hk) (fits_tail hv)
        (kn := kn + x.1.length) (vn := vn + x.2.length) (dk := dk) (dv := dv)
        (by rw [Nat.add_right_comm, key]) (by rw [Nat.add_right_comm, val])
    have step := table_step (cell_live hk key 4 i) (cell_live hv val vt i) later
    refine ⟨_, _, rebase_keep (x := x.1) keyPack,
      rebase_keep (x := x.2) valPack, ?_⟩
    rw [List.map_cons, List.map_cons, offsets_cons, offsets_cons,
      List.length_cons, adjustments, live]
    exact step
  | @skip i k v xs ds ys x _ ih =>
    rw [List.map_cons] at hk hv
    let ⟨kt, vt', keyPack, valPack, later⟩ :=
      ih (fits_tail hk) (fits_tail hv)
        (kn := kn) (vn := vn) (dk := dk + x.1.length) (dv := dv + x.2.length)
        (by rw [← Nat.add_assoc, key]) (by rw [← Nat.add_assoc, val])
    have step := table_step (cell_dead c.keyWidth 4 i (k + x.1.length))
      (cell_dead c.valueWidth vt i (v + x.2.length)) later
    refine ⟨_, _, rebase_skip keyPack x.1 (k + x.1.length) _ _,
      rebase_skip valPack x.2 (v + x.2.length) _ _, ?_⟩
    simp only [List.map_cons, offsets_cons, List.length_cons, adjustments,
      nextRemoval, ite_true, List.tail_cons, Span.len, Nat.add_sub_cancel_left]
    exact step

private def header (pad : BitVec 8) (n : Nat) : Bytes :=
  [1, pad] ++ little 2 n

private noncomputable def body (c : Config) (xs : List Entry) : Bytes :=
  offsets c.keyWidth (keyStart c xs.length) (xs.map Prod.fst) ++
    offsets c.valueWidth (valueStart c xs) (xs.map Prod.snd) ++
    (xs.map Prod.fst).flatten ++ (xs.map Prod.snd).flatten

private theorem image_eq (c : Config) (pad : BitVec 8) (xs : List Entry) :
    image c pad xs = header pad xs.length ++ body c xs := by
  simp only [image, header, body, valueStart, List.append_assoc]

private theorem body_len (c : Config) (xs : List Entry) :
    4 + (body c xs).length = leafSize c xs := by
  have size := Tree.image_length c 0 xs
  rw [image_eq, List.length_append] at size
  exact size

-- Stitch the four region proofs together in their physical order. The
-- mid argument to TableEdit is empty at the start of the scan.
private theorem Rows.patch_body {c : Config} {xs ds ys} (one : Bool)
    (h : Rows 0 (keyStart c xs.length) (valueStart c xs) xs ds ys)
    (hk : fitsColumn c.keyWidth (keyStart c xs.length) (xs.map Prod.fst))
    (hv : fitsColumn c.valueWidth (valueStart c xs) (xs.map Prod.snd))
    (pad : BitVec 8) (tail : Bytes) :
    let page := image c pad xs ++ tail
    ∃ data : Bytes,
      Changes page (updates c xs.length ds) (header pad xs.length ++ data ++ tail) ∧
      4 + data.length = leafSize c xs ∧
      Packs 4 data (holes one c xs.length ds) (body c ys) := by
  let ⟨key, val, _⟩ := h.starts c
  let ⟨kt, vt', rk, rv, patchTables⟩ :=
    h.rebase one (valueTable c xs.length) hk hv key val
  have endK : 4 + kt.length = valueTable c xs.length := by
    rw [rk.1, List.length_map]
    rfl
  have endV : 4 + (kt ++ vt').length = keyStart c xs.length := by
    rw [List.length_append, ← Nat.add_assoc, endK, rv.1, List.length_map]
    exact keyStart_slot _ _
  have endData : 4 + (kt ++ vt' ++ (xs.map Prod.fst).flatten).length =
      valueStart c xs := by
    rw [List.length_append, ← Nat.add_assoc, endV]
    rfl
  have start (w : Option Nat) (b : Nat) : slot w b 0 = b := rfl
  have keys := rk.2
  have vals := rv.2
  rw [start] at keys vals
  rw [← endK] at vals
  let ⟨kp, vp⟩ := h.payloads
  rw [← endV] at kp
  rw [← endData] at vp
  have packs := ((keys.append vals).append kp).append vp
  rw [endK] at packs
  refine ⟨_, ?_, ?_, packs⟩
  · have loc : (header pad xs.length ++
        offsets c.keyWidth (keyStart c xs.length) (xs.map Prod.fst) ++
        ([] : Bytes)).length = slot c.valueWidth (valueTable c xs.length) 0 := by
      rw [List.append_nil, List.length_append, Tree.offset_length,
        List.length_map, start, valueTable, slot_eq]
      rfl
    have action := patchTables (header pad xs.length) []
      ((xs.map Prod.fst).flatten ++ (xs.map Prod.snd).flatten ++ tail) rfl loc
    simp only [List.append_nil, List.append_assoc] at action
    simp only [image_eq, body, List.append_assoc]
    exact action
  · rw [List.length_append, ← Nat.add_assoc, endData, end_eq]

private theorem count_header (pad : BitVec 8) (n m : Nat) (data : Bytes) :
    countWrite (header pad n ++ data) m = header pad m ++ data := rfl

private theorem compact_body {data : Bytes} {hs : List Span} {c ys}
    (h : Packs 4 data hs (body c ys)) {limit : Nat}
    (size : 4 + data.length = limit)
    (one : Bool) (pad : BitVec 8) (n : Nat) (tail : Bytes) :
    let n' := if one then ys.length else n
    let page := header pad n' ++ data ++ tail
    let result := sweep limit page 4 4 hs
    let out := if one then result.1 else countWrite result.1 ys.length
    SweepSafe limit page 4 4 hs ∧ result.2 = leafSize c ys ∧
    out.length = limit + tail.length ∧ out.drop limit = tail ∧
    ∃ rest, out = image c pad ys ++ rest := by
  let n' := if one then ys.length else n
  let page := header pad n' ++ data ++ tail
  have pre : (header pad n').length = 4 := rfl
  have block : (header pad n' ++ data).length = limit := by
    rw [List.length_append, pre, size]
  have len : page.length = limit + tail.length := by
    unfold page
    rw [List.length_append, block]
  have space : limit ≤ page.length := by rw [len]; exact Nat.le_add_right _ _
  have unread : page.drop 4 = [] ++ data ++ tail := by
    unfold page
    rw [List.append_assoc, List.drop_left' pre]
    rfl
  have run := h.execute page [] tail (src := 4) (dst := 4)
    (Nat.le_refl _) rfl unread size space
  dsimp only at run ⊢
  let ⟨safe, length, pos, upto, frame⟩ := run
  have last := pos.trans (body_len c ys)
  have before : page.take 4 = header pad n' := by
    unfold page
    rw [List.append_assoc, List.take_left' pre]
  let moved := (sweep limit page 4 4 hs).1
  have movedLen : moved.length = limit + tail.length := length.trans len
  have movedTail : moved.drop limit = tail := frame.trans (List.drop_left' block)
  have prefixEq : moved =
      header pad n' ++ body c ys ++ moved.drop (leafSize c ys) := by
    rw [before, List.append_nil, last] at upto
    rw [← upto]
    exact (List.take_append_drop _ _).symm
  refine ⟨safe, last, ?_⟩
  have wrote : (if one then moved else countWrite moved ys.length) =
      image c pad ys ++ moved.drop (leafSize c ys) := by
    rw [image_eq, List.append_assoc]
    have e := prefixEq
    rw [List.append_assoc] at e
    cases one with
    | true => exact e
    | false =>
      exact (congrArg (fun bs => countWrite bs ys.length) e).trans
        (count_header pad _ _ _)
  refine ⟨?_, ?_, ⟨_, wrote⟩⟩
  · rw [wrote, image_eq]
    have eq := congrArg List.length prefixEq
    simp only [List.length_append] at eq ⊢
    exact eq.symm.trans movedLen
  · have same : (image c pad ys ++ moved.drop (leafSize c ys)).drop 4 =
        moved.drop 4 := by
      have eq := congrArg (List.drop 4) prefixEq
      rw [List.append_assoc, List.drop_left' pre] at eq
      rw [image_eq, List.append_assoc,
        List.drop_left' (show (header pad ys.length).length = 4 from rfl)]
      exact eq.symm
    rw [wrote]
    exact (drop_later same (by rw [← size]; exact Nat.le_add_right _ _)).trans
      movedTail

theorem Rows.applied {c : Config} {xs ds ys}
    (h : Rows 0 (keyStart c xs.length) (valueStart c xs) xs ds ys)
    (count : xs.length < 65536)
    (hk : fitsColumn c.keyWidth (keyStart c xs.length) (xs.map Prod.fst))
    (hv : fitsColumn c.valueWidth (valueStart c xs) (xs.map Prod.snd))
    (one : Bool) (pad : BitVec 8) (tail : Bytes) :
    let page := image c pad xs ++ tail
    let limit := leafSize c xs
    let out := removeRanges one c xs.length limit ds page
    Safe one c xs.length limit ds page ∧
    (compact one c xs.length limit ds page).2 = leafSize c ys ∧
    out.length = page.length ∧ out.drop limit = tail ∧
    ∃ rest, out = image c pad ys ++ rest := by
  let ⟨data, change, size, pack⟩ := h.patch_body one hk hv pad tail
  have countEq : xs.length - ds.length = ys.length := by
    rw [← h.count, Nat.add_sub_cancel]
  have start : prepared one c xs.length ds (image c pad xs ++ tail) =
      header pad (if one then ys.length else xs.length) ++ data ++ tail := by
    unfold prepared
    rw [change.2, countEq]
    cases one <;> rfl
  have totalLen : (image c pad xs ++ tail).length =
      leafSize c xs + tail.length := by
    rw [List.length_append, Tree.image_length]
  have beginLe : 4 ≤ leafSize c xs := by
    rw [← size]
    exact Nat.le_add_right _ _
  have endLe : leafSize c xs ≤ (image c pad xs ++ tail).length := by
    rw [totalLen]
    exact Nat.le_add_right _ _
  have legal : ds.length ≤ xs.length := by
    rw [← h.count]
    exact Nat.le_add_left _ _
  let ⟨safe, dest, len, frame, exactData⟩ :=
    compact_body pack size one pad xs.length tail
  dsimp only [Safe, removeRanges, compact]
  rw [start, countEq, dest]
  exact ⟨⟨legal, count, beginLe, endLe, change.1, safe, (h.starts c).2.2⟩,
    rfl, len.trans totalLen.symm, frame, exactData⟩

private theorem fits_after {w : Option Nat} {base old shift removed : Nat}
    {xs ys : List Bytes} (fits : fitsColumn w old xs)
    (sub : ys.Sublist xs) (start : base + shift = old)
    (bytes : ys.flatten.length + removed = xs.flatten.length) :
    fitsColumn w base ys := by
  cases w with
  | some _ => exact fun _ mem => fits _ (sub.subset mem)
  | none =>
    have le : base ≤ old := by rw [← start]; exact Nat.le_add_right _ _
    have size : ys.flatten.length ≤ xs.flatten.length := by
      rw [← bytes]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add le size) fits

-- The byte model covers the empty and all-removed selections as well as
-- the in-place cases. Positivity enters only when constructing Spec.leaf.
theorem erase {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} {indices : List Nat} (one : Bool) (valid : leaf c s p xs)
    (stored : s p = some page) (legal : Legal xs.length indices) :
    EraseLaw one c p xs indices page := by
  let ⟨_, count, order, hk, hv, pad, pv, capacity, tail, data, size, bound⟩ :=
    valid
  have eq := Option.some.inj (stored.symm.trans data)
  subst page
  have h := rows legal c
  have keyFit := fits_after hk (h.sublist.map Prod.fst) (h.starts c).1 h.bytes.1
  have valFit := fits_after hv (h.sublist.map Prod.snd) (h.starts c).2.1 h.bytes.2
  let ⟨safe, _, len, frame, rest, imageOut⟩ := h.applied count hk hv one pad tail
  have n := h.count
  rw [plan_length] at n
  have small := Nat.lt_of_le_of_lt h.sublist.length_le count
  refine ⟨safe, n, len, ?_, ?_, ?_, ?_⟩
  · rw [imageOut, image_eq, image_eq]
    rfl
  · rw [frame, List.drop_left' (Tree.image_length c pad xs)]
  · rw [imageOut, image_eq, List.append_assoc]
    exact Decode.number (w := 2) small _
  · intro next pageEq
    rw [imageOut] at pageEq len
    have good : placed c next p (survivors indices 0 xs) :=
      ⟨keyFit, valFit, pad, pv, capacity, rest, pageEq, len.trans size,
        Nat.lt_of_le_of_lt (Nat.le_of_eq len) bound⟩
    refine ⟨good, ?_⟩
    intro fewer
    have nonempty : survivors indices 0 xs ≠ [] := by
      intro empty
      rw [empty, List.length_nil, Nat.zero_add] at n
      exact Nat.ne_of_lt fewer n
    have live : leaf c next p (survivors indices 0 xs) :=
      ⟨nonempty, small, List.Pairwise.sublist h.sublist order, good⟩
    exact ⟨live, Decode.leaf live⟩

theorem bytePos_mono (base : Nat) (xs : List Bytes) {i j : Nat} (le : i ≤ j) :
    bytePos base xs i ≤ bytePos base xs j := by
  have eq := Nat.add_sub_of_le le
  unfold bytePos
  rw [← eq, take_two, List.flatten_append, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem bytePos_last (base : Nat) (xs : List Bytes) :
    bytePos base xs xs.length = base + xs.flatten.length := by
  rw [bytePos, List.take_length]

private theorem slot_advance (w : Option Nat) (base i : Nat) :
    slot w base (i + 1) = slot w (base + stride w) i := by
  rw [slot_next, slot, Nat.add_right_comm]
  rfl

private theorem column_readable {page : Bytes} {w : Option Nat}
    {table base : Nat} {xs : List Bytes} (fits : fitsColumn w base xs)
    {more tail : Bytes} (ptr : page.drop table = offsets w base xs ++ more)
    (data : page.drop base = xs.flatten ++ tail)
    (room : base + xs.flatten.length ≤ page.length) :
    Readable page w table base xs := by
  refine ⟨fun _ _ => bytePos_mono _ _, ?_⟩
  induction xs generalizing base table with
  | nil =>
    intro i x eq
    rw [List.getElem?_nil] at eq
    nomatch eq
  | cons x xs ih =>
    rw [offsets_cons, List.append_assoc] at ptr
    rw [List.flatten_cons, List.append_assoc] at data
    have rest : page.drop (base + x.length) = xs.flatten ++ tail := by
      rw [← List.drop_drop, data, List.drop_left]
    have next : page.drop (table + stride w) =
        offsets w (base + x.length) xs ++ more := by
      rw [← List.drop_drop, ptr, List.drop_left' (cell_len w _)]
    have hf := fits_tail fits
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at room
    intro i y eq
    cases i with
    | zero =>
      have e : x = y := Option.some.inj eq
      subst y
      have bound := Nat.le_trans (Nat.le_add_right _ _) room
      dsimp only
      rw [field_zero]
      refine ⟨rfl, bound, ?_, ?_⟩
      · dsimp only [read, Span.len]
        rw [data, Nat.add_sub_cancel_left, List.take_left]
      · cases w with
        | some width =>
          change base + x.length = base + width * 1
          rw [Nat.mul_one, fits x (.head _)]
        | none =>
          have small : base + x.length < 4294967296 :=
            Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf
          refine ⟨?_, small, ?_⟩
          · rw [List.length_cons, slot_next]
            exact Nat.add_le_add_right (Nat.le_add_right _ _) _
          · change readNat 4 (page.drop table) = base + x.length
            rw [ptr]
            exact Decode.number (w := 4) small _
    | succ i =>
      have h := ih hf next rest room i y eq
      dsimp only at h ⊢
      rw [show field base (x :: xs) (i + 1) =
          field (base + x.length) xs i from by
            rw [field, bytePos_succ, bytePos_succ]; rfl]
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      have endEq := h.2.2.2
      cases w with
      | some width =>
        dsimp only at endEq ⊢
        rw [endEq, fits x (.head _), Nat.mul_succ width (i + 1),
          ← Nat.add_assoc, Nat.add_right_comm]
      | none =>
        dsimp only at endEq ⊢
        rw [slot_advance, List.length_cons, slot_advance]
        exact endEq

-- The same accessor bounds hold on the input and output pages. A bound
-- on the full column matters even for an empty final field, since dropping
-- past the end of a Lean list would also return the empty list.
theorem layout {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} (h : placed c s p xs) (stored : s p = some page) :
    Layout c xs page := by
  let ⟨hk, hv, pad, _, _, tail, data, _, _⟩ := h
  have eq := Option.some.inj (stored.symm.trans data)
  let ks := xs.map Prod.fst
  let vs := xs.map Prod.snd
  let k := keyStart c xs.length
  let v := valueStart c xs
  let vt := valueTable c xs.length
  let kt := offsets c.keyWidth k ks
  let vals := offsets c.valueWidth v vs
  have fit : leafSize c xs ≤ page.length := by
    rw [eq, List.length_append, Tree.image_length]
    exact Nat.le_add_right _ _
  have room : v + vs.flatten.length ≤ page.length :=
    Nat.le_trans (Nat.le_of_eq (end_eq c xs)) fit
  have endK := Nat.le_trans (Nat.le_add_right _ _) room
  have raw : page.drop 4 =
      kt ++ (vals ++ (ks.flatten ++ (vs.flatten ++ tail))) := by
    rw [eq, image_eq]
    simp only [body, List.append_assoc]
    rfl
  have vk : page.drop vt = vals ++ (ks.flatten ++ (vs.flatten ++ tail)) := by
    have b : vt = 4 + kt.length := by
      unfold vt valueTable kt ks
      rw [slot_eq, Tree.offset_length, List.length_map]
    rw [b, ← List.drop_drop, raw, List.drop_left]
  have keyData : page.drop k = ks.flatten ++ (vs.flatten ++ tail) := by
    have b : k = vt + vals.length := by
      unfold k vals vs vt
      rw [← keyStart_slot, slot_eq, Tree.offset_length, List.length_map]
    rw [b, ← List.drop_drop, vk, List.drop_left]
  have valData : page.drop v = vs.flatten ++ tail := by
    change page.drop (k + ks.flatten.length) = _
    rw [← List.drop_drop, keyData, List.drop_left]
  refine ⟨Nat.le_add_right _ _, keyStart_slot _ _, Nat.le_add_right _ _, ?_,
    fit, column_readable hk raw keyData endK,
    column_readable hv vk valData room⟩
  rw [← end_eq]
  exact Nat.le_add_right _ _

theorem Erased.layout {c p xs indices page out}
    (h : Erased c p xs indices page out) :
    Layout c (survivors indices 0 xs) out := by
  let next : Store := fun _ => some out
  exact LeafErase.layout (h.2.2.2.2.2 next rfl).1 rfl

theorem Layout.entry {c xs page} (h : Layout c xs page)
    {i : Nat} {e : Entry} (atRow : xs[i]? = some e) :
    let k := keyStart c xs.length
    let v := valueStart c xs
    let key := field k (xs.map Prod.fst) i
    let val := field v (xs.map Prod.snd) i
    k ≤ key.start ∧ key.start + e.1.length = key.stop ∧ key.stop ≤ v ∧
    v ≤ val.start ∧ val.start + e.2.length = val.stop ∧ val.stop ≤ leafSize c xs ∧
    read page key.start key.len = e.1 ∧ read page val.start val.len = e.2 := by
  let ⟨_, _, _, _, _, keys, vals⟩ := h
  have a := keys.2 i e.1 (by rw [List.getElem?_map, atRow]; rfl)
  have b := vals.2 i e.2 (by rw [List.getElem?_map, atRow]; rfl)
  have last (f : Entry → Bytes) (base : Nat) :
      (field base (xs.map f) i).stop ≤ base + (xs.map f).flatten.length := by
    rw [← bytePos_last]
    apply bytePos_mono
    rw [List.length_map]
    let ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atRow
    exact bound
  refine ⟨Nat.le_add_right _ _, a.1, last _ _, Nat.le_add_right _ _, b.1,
    ?_, a.2.2.1, b.2.2.1⟩
  rw [← end_eq]
  exact last _ _

-- The last value end is total_length for every nonempty leaf, including
-- leaves with zero-length final keys or values.
theorem last_ends (c : Config) {xs : List Entry} (pos : 0 < xs.length) :
    let last := xs.length - 1
    (field (keyStart c xs.length) (xs.map Prod.fst) last).stop =
      valueStart c xs ∧
    (field (valueStart c xs) (xs.map Prod.snd) last).stop = leafSize c xs := by
  have last (f : Entry → Bytes) (base : Nat) :
      (field base (xs.map f) (xs.length - 1)).stop =
        base + (xs.map f).flatten.length := by
    dsimp only [field]
    rw [Nat.sub_add_cancel pos]
    have eq := bytePos_last base (xs.map f)
    rw [List.length_map] at eq
    exact eq
  exact ⟨last _ _, (last _ _).trans (end_eq c xs)⟩

theorem Safe.final_cursor {one c n limit ds page}
    (h : Safe one c n limit ds page) :
    let ptr := ptrBytes c ds.length
    let keys := total Removal.key ds
    let vals := total Removal.value ds
    ptr ≤ limit ∧ keys ≤ limit - ptr ∧ vals ≤ limit - ptr - keys ∧
    (compact one c n limit ds page).2 = limit - ptr - keys - vals := by
  have sub {dst p k v top : Nat} (size : dst + p + k + v = top) :
      p ≤ top ∧ k ≤ top - p ∧ v ≤ top - p - k ∧ dst = top - p - k - v := by
    rw [← size, Nat.add_right_comm _ p k, Nat.add_right_comm _ p v,
      Nat.add_sub_cancel, Nat.add_right_comm _ k, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, rfl⟩
  exact sub h.2.2.2.2.2.2

-- Rust also computes the single-row deltas for fixed columns whose update
-- then returns immediately. The slice length bound covers these conversions
-- even when fitsColumn supplies no u32 bound on a fixed-width payload.
theorem Safe.shift_bound {one c n limit ds page} (h : Safe one c n limit ds page)
    {max : Nat} (slice : page.length ≤ max) :
    ptrBytes c ds.length + total Removal.key ds + total Removal.value ds ≤ max := by
  have room := Nat.le_trans h.2.2.2.1 slice
  let ⟨_, _, _, _, _, _, totalSize⟩ := h
  rw [← totalSize, Nat.add_assoc, Nat.add_assoc _ (ptrBytes c ds.length)] at room
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.le_add_left _ _) room

theorem total_append (f : Removal → Span) (a b : List Removal) :
    total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons d ds ih =>
    rw [List.cons_append, total, ih, total, Nat.add_assoc]

-- Prefix totals are the running byte counters in update_removed_indices.
theorem Safe.prefix_bound {one c n limit ds page} (h : Safe one c n limit ds page)
    {pre post : List Removal} (cut : ds = pre ++ post) :
    total Removal.key pre ≤ total Removal.key ds ∧
    total Removal.value pre ≤ total Removal.value ds ∧
    ptrBytes c ds.length + total Removal.key ds + total Removal.value ds ≤
      page.length := by
  refine ⟨?_, ?_, h.shift_bound (Nat.le_refl _)⟩
  · rw [cut, total_append]; exact Nat.le_add_right _ _
  · rw [cut, total_append]; exact Nat.le_add_right _ _

-- Pending writes occupy two shrinking intervals. Their order interleaves
-- the tables, so ordering every address by row alone would be incorrect.
private def Pending (k vt v stop : Nat) (work : List Shift) : Prop :=
  work.Pairwise (fun a b => a.pos + 4 ≤ b.pos ∨ b.pos + 4 ≤ a.pos) ∧
  ∀ s, s ∈ work → (k ≤ s.pos ∧ s.pos + 4 ≤ vt) ∨
    (v ≤ s.pos ∧ s.pos + 4 ≤ stop)

private theorem Pending.widen {k k' vt v v' stop work}
    (h : Pending k' vt v' stop work) (key : k ≤ k') (val : v ≤ v') :
    Pending k vt v stop work := by
  refine ⟨h.1, ?_⟩
  intro s mem
  cases h.2 s mem with
  | inl a => exact .inl ⟨Nat.le_trans key a.1, a.2⟩
  | inr a => exact .inr ⟨Nat.le_trans val a.1, a.2⟩

private theorem Pending.add_key {k vt v stop work} {w : Option Nat}
    (h : Pending (k + stride w) vt v stop work)
    (room : k + stride w ≤ vt) (sep : vt ≤ v) (amount : Nat) :
    Pending k vt v stop
      ((if w.isSome then [] else [Shift.mk k amount]) ++ work) := by
  cases w with
  | some _ => exact h
  | none =>
    refine ⟨.cons ?_ h.1, ?_⟩
    · intro s mem
      cases h.2 s mem with
      | inl a => exact .inl a.1
      | inr a => exact .inl (Nat.le_trans room (Nat.le_trans sep a.1))
    · intro s mem
      cases List.mem_cons.mp mem with
      | inl e => subst s; exact .inl ⟨Nat.le_refl _, room⟩
      | inr a => exact (h.widen (Nat.le_add_right _ _) (Nat.le_refl _)).2 s a

private theorem Pending.add_value {k vt v stop work} {w : Option Nat}
    (h : Pending k vt (v + stride w) stop work)
    (room : v + stride w ≤ stop) (sep : vt ≤ v) (amount : Nat) :
    Pending k vt v stop
      ((if w.isSome then [] else [Shift.mk v amount]) ++ work) := by
  cases w with
  | some _ => exact h
  | none =>
    refine ⟨.cons ?_ h.1, ?_⟩
    · intro s mem
      cases h.2 s mem with
      | inl a => exact .inr (Nat.le_trans a.2 sep)
      | inr a => exact .inl a.1
    · intro s mem
      cases List.mem_cons.mp mem with
      | inl e => subst s; exact .inr ⟨Nat.le_refl _, room⟩
      | inr a => exact (h.widen (Nat.le_refl _) (Nat.le_add_right _ _)).2 s a

private theorem slot_le {i j : Nat} (w : Option Nat) (base : Nat) (h : i ≤ j) :
    slot w base i ≤ slot w base j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

private theorem pending_scan (c : Config) (n i m : Nat) (ds : List Removal)
    (dk dv : Nat) (bound : i + m ≤ n) :
    Pending (slot c.keyWidth 4 i) (valueTable c n)
      (slot c.valueWidth (valueTable c n) i) (keyStart c n)
      (adjustments c (valueTable c n) m i ds dk dv) := by
  induction m generalizing i ds dk dv with
  | zero => exact ⟨.nil, fun _ h => nomatch h⟩
  | succ m ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at bound
    have atMost := Nat.le_trans (Nat.le_add_right _ _) bound
    rw [adjustments.eq_2]
    cases nextRemoval i ds with
    | some d =>
      exact (ih (i + 1) ds.tail (dk + d.key.len) (dv + d.value.len) bound).widen
        (slot_le _ _ (Nat.le_succ i)) (slot_le _ _ (Nat.le_succ i))
    | none =>
      have next := ih (i + 1) ds dk dv bound
      rw [slot_next, slot_next] at next
      have room := slot_le c.keyWidth 4 atMost
      have endV := slot_le c.valueWidth (valueTable c n) atMost
      rw [slot_next] at room
      rw [slot_next, keyStart_slot] at endV
      dsimp only
      rw [List.append_assoc]
      exact (next.add_value endV (Nat.le_add_right _ _) dv).add_key room
        (Nat.le_add_right _ _) dk

theorem updates_disjoint (c : Config) (n : Nat) (ds : List Removal) :
    (updates c n ds).Pairwise
      (fun a b => a.pos + 4 ≤ b.pos ∨ b.pos + 4 ≤ a.pos) ∧
    ∀ s, s ∈ updates c n ds →
      (4 ≤ s.pos ∧ s.pos + 4 ≤ valueTable c n) ∨
      (valueTable c n ≤ s.pos ∧ s.pos + 4 ≤ keyStart c n) :=
  pending_scan c n 0 n ds (ptrBytes c ds.length)
    (ptrBytes c ds.length + total Removal.key ds) (Nat.le_of_eq (Nat.zero_add _))

private theorem readNat_take (n : Nat) (bs : Bytes) :
    readNat n (bs.take n) = readNat n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs => rw [List.take_succ_cons, readNat, readNat, ih]

private theorem readNat_prefix {a b : Bytes} {i w : Nat}
    (eq : a.take (i + w) = b.take (i + w)) :
    readNat w (a.drop i) = readNat w (b.drop i) := by
  rw [← readNat_take w, List.take_drop, eq, ← List.take_drop, readNat_take]

-- update_value_end constructs a fresh accessor for the count. Even
-- partway through the patch loop the original header and payload are intact.
theorem Safe.patch_frame {one c n limit ds page} (h : Safe one c n limit ds page)
    {pre post : List Shift} (cut : updates c n ds = pre ++ post) :
    let buf := patch page pre
    buf.length = page.length ∧ buf.take 4 = page.take 4 ∧
    readNat 2 (buf.drop 2) = readNat 2 (page.drop 2) ∧
    buf.drop (keyStart c n) = page.drop (keyStart c n) ∧
    UpdatesSafe buf post := by
  have bounds := (updates_disjoint c n ds).2
  have checked := h.2.2.2.2.1
  rw [cut] at bounds checked
  have inside : ∀ s, s ∈ pre → 4 ≤ s.pos ∧ s.pos + 4 ≤ keyStart c n := by
    intro s mem
    have lo : 4 ≤ valueTable c n := Nat.le_add_right _ _
    have hi : valueTable c n ≤ keyStart c n := by
      rw [← keyStart_slot]; exact Nat.le_add_right _ _
    cases bounds s (List.mem_append_left post mem) with
    | inl a => exact ⟨a.1, Nat.le_trans a.2 hi⟩
    | inr a => exact ⟨Nat.le_trans lo a.1, a.2⟩
  clear h cut bounds
  induction pre generalizing page with
  | nil => exact ⟨rfl, rfl, rfl, rfl, checked⟩
  | cons s ss ih =>
    let ⟨ok, rest⟩ := checked
    let ⟨lo, hi⟩ := inside s (.head _)
    have hdr := take_earlier ok.2.2.2.2.2.1 lo
    have count := readNat_prefix (i := 2) (w := 2) hdr
    let ⟨size, headerEq, countEq, tailEq, safe⟩ :=
      ih rest (fun t mem => inside t (.tail _ mem))
    exact ⟨size.trans ok.2.2.2.2.1, headerEq.trans hdr, countEq.trans count,
      tailEq.trans (drop_later ok.2.2.2.2.2.2 hi), safe⟩

theorem ShiftSafe.read_other {page : Bytes} {s t : Shift}
    (h : ShiftSafe page s) (apart : s.pos + 4 ≤ t.pos ∨ t.pos + 4 ≤ s.pos) :
    readNat 4 ((shiftEnd page s).drop t.pos) = readNat 4 (page.drop t.pos) := by
  cases apart with
  | inl after => rw [drop_later h.2.2.2.2.2.2 after]
  | inr before =>
    exact readNat_prefix (take_earlier h.2.2.2.2.2.1 before)

-- Splitting the update loop anywhere gives a valid next write with its
-- original end. Earlier updates do not change even a single byte of it.
theorem Safe.slot_input {one c n limit ds page} (h : Safe one c n limit ds page)
    {pre post : List Shift} {s : Shift}
    (atSlot : updates c n ds = pre ++ s :: post) :
    ShiftSafe (patch page pre) s ∧
    readNat 4 ((patch page pre).drop s.pos) = readNat 4 (page.drop s.pos) := by
  have distinct := (updates_disjoint c n ds).1
  have checked := h.2.2.2.2.1
  rw [atSlot] at distinct checked
  have scan (ws : List Shift) (bytes : Bytes)
      (ok : UpdatesSafe bytes (ws ++ s :: post))
      (sep : (ws ++ s :: post).Pairwise
        (fun a b => a.pos + 4 ≤ b.pos ∨ b.pos + 4 ≤ a.pos)) :
      ShiftSafe (patch bytes ws) s ∧
      readNat 4 ((patch bytes ws).drop s.pos) = readNat 4 (bytes.drop s.pos) := by
    induction ws generalizing bytes with
    | nil => exact ⟨ok.1, rfl⟩
    | cons t ts ih =>
      let ⟨apart, rest⟩ := List.pairwise_cons.mp sep
      have next := ih (shiftEnd bytes t) ok.2 rest
      have outside := apart s (List.mem_append_right ts (.head _))
      exact ⟨next.1, next.2.trans (ok.1.read_other outside)⟩
  exact scan pre page checked distinct

-- Every scheduled read is an actual slot in a variable-width table.
-- The index matters because a u32 bound alone need not imply that the
-- old end converts to isize on a machine with narrow pointers.
private theorem shift_slot {s : Shift} {w table i amount}
    (h : s ∈ shifts w table i amount) :
    w = none ∧ s.pos = slot none table i := by
  cases w with
  | none =>
    have e : s = ⟨slot none table i, amount⟩ := List.mem_singleton.mp h
    subst s
    exact ⟨rfl, rfl⟩
  | some _ => nomatch h

theorem scan_slot {c vt n i ds dk dv} {s : Shift}
    (h : s ∈ adjustments c vt n i ds dk dv) :
    ∃ j, j < i + n ∧
      ((c.keyWidth = none ∧ s.pos = slot none 4 j) ∨
       (c.valueWidth = none ∧ s.pos = slot none vt j)) := by
  induction n generalizing i ds dk dv with
  | zero => nomatch h
  | succ n ih =>
    rw [adjustments.eq_2] at h
    rw [Nat.add_succ, ← Nat.succ_add]
    cases eq : nextRemoval i ds with
    | some d =>
      rw [eq] at h
      exact ih (i := i + 1) (ds := ds.tail) (dk := dk + d.key.len)
        (dv := dv + d.value.len) h
    | none =>
      rw [eq] at h
      cases List.mem_append.mp h with
      | inr later => exact ih later
      | inl current =>
        refine ⟨i, Nat.le_add_right _ _, ?_⟩
        cases List.mem_append.mp current with
        | inl key => exact .inl (shift_slot key)
        | inr val => exact .inr (shift_slot val)

private theorem Readable.end_bound {page table base xs}
    (h : Readable page none table base xs) {j : Nat} (lt : j < xs.length) :
    readNat 4 (page.drop (slot none table j)) ≤ base + xs.flatten.length := by
  let ⟨_, _, _, _, _, slotRead⟩ := h.2 j _ (List.getElem?_eq_getElem lt)
  change readNat 4 (page.drop (slot none table j)) =
      bytePos base xs (j + 1) at slotRead
  rw [slotRead, ← bytePos_last]
  exact bytePos_mono _ _ lt

theorem Layout.shift_bound {c xs page} (h : Layout c xs page)
    {ds : List Removal} {s : Shift} (step : s ∈ updates c xs.length ds) :
    readNat 4 (page.drop s.pos) ≤ leafSize c xs := by
  let ⟨_, _, _, middle, _, keys, vals⟩ := h
  unfold updates at step
  dsimp only at step
  let ⟨j, lt, either⟩ := scan_slot step
  rw [Nat.zero_add] at lt
  cases either with
  | inl key =>
    rw [key.1] at keys
    rw [key.2]
    exact Nat.le_trans (keys.end_bound (j := j) (by rw [List.length_map]; exact lt))
      middle
  | inr val =>
    rw [val.1] at vals
    rw [val.2, ← end_eq]
    exact vals.end_bound (j := j) (by rw [List.length_map]; exact lt)

theorem Erased.empty_iff {c p xs indices page out}
    (h : Erased c p xs indices page out) :
    survivors indices 0 xs = [] ↔ indices.length = xs.length := by
  rw [← h.1, ← List.length_eq_zero_iff]
  constructor
  · intro e
    rw [e, Nat.zero_add]
  · intro e
    exact Nat.add_right_cancel (e.symm.trans (Nat.zero_add _).symm)

theorem Erased.live {c p xs indices page out} (h : Erased c p xs indices page out)
    (fewer : indices.length < xs.length)
    {next : Store} (data : next p = some out) :
    leaf c next p (survivors indices 0 xs) ∧
    readPage c next p = some (.leaf (survivors indices 0 xs)) :=
  (h.2.2.2.2.2 next data).2 fewer

private theorem same_ranges {a b : List Removal}
    (indices : a.map Removal.index = b.map Removal.index)
    (keys : a.map Removal.key = b.map Removal.key)
    (values : a.map Removal.value = b.map Removal.value) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => nomatch indices
  | cons d ds ih =>
    cases b with
    | nil => nomatch indices
    | cons e es =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at indices keys values
      have eq : d = e := by
        have indexEq := indices.1
        have keyEq := keys.1
        have valEq := values.1
        cases d
        cases e
        dsimp only at indexEq keyEq valEq
        rw [indexEq, keyEq, valEq]
      rw [eq, ih indices.2 keys.2 values.2]

-- A caller can supply the collected ranges separately. Only their input
-- projections are needed, with no hypothesis about the patched tables.
theorem remove_index_ranges {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} {indices : List Nat} {ds : List Removal}
    (valid : leaf c s p xs) (stored : s p = some page)
    (legal : Legal xs.length indices) (ids : ds.map Removal.index = indices)
    (keys : ds.map Removal.key =
      indices.map (field (keyStart c xs.length) (xs.map Prod.fst)))
    (vals : ds.map Removal.value =
      indices.map (field (valueStart c xs) (xs.map Prod.snd))) :
    Safe false c xs.length (leafSize c xs) ds page ∧
    Erased c p xs indices page
      (removeRanges false c xs.length (leafSize c xs) ds page) := by
  let ⟨is, ks, vs⟩ := plan_ranges c xs indices
  have eq := same_ranges (ids.trans is.symm) (keys.trans ks.symm)
    (vals.trans vs.symm)
  subst ds
  exact erase false valid stored legal

-- This implication also holds for an empty selection in the byte model.
-- The Rust wrapper checks for a nonempty selection before calling the helper.
theorem remove_indices {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} {indices : List Nat} (valid : leaf c s p xs)
    (stored : s p = some page) (legal : Legal xs.length indices)
    (fewer : indices.length < xs.length) :
    let ds := plan c xs indices
    let out := removeRanges false c xs.length (leafSize c xs) ds page
    Safe false c xs.length (leafSize c xs) ds page ∧
    Layout c (survivors indices 0 xs) out ∧
    ∀ next : Store, next p = some out →
      leaf c next p (survivors indices 0 xs) ∧
      readPage c next p = some (.leaf (survivors indices 0 xs)) := by
  let ⟨safe, erased⟩ := erase false valid stored legal
  exact ⟨safe, erased.layout, fun _ data => erased.live fewer data⟩

private theorem survivors_nil (xs : List Entry) (i : Nat) :
    survivors [] i xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) (ih _)

theorem survivors_one (xs : List Entry) (i : Nat) :
    survivors [i] 0 xs = xs.take i ++ xs.drop (i + 1) := by
  have fromIndex (ys : List Entry) (base j : Nat) :
      survivors [base + j] base ys = ys.take j ++ ys.drop (j + 1) := by
    induction ys generalizing base j with
    | nil => rw [survivors, List.take_nil, List.drop_nil]; rfl
    | cons y ys ih =>
      cases j with
      | zero =>
        have here : [base + 0].contains base = true := selected.mpr (.head _)
        rw [survivors, ite_eq_left here, Nat.add_zero,
          survivors_later (Nat.lt_succ_self base),
          survivors_nil]
        rfl
      | succ j =>
        have later : ¬ [base + (j + 1)].contains base = true := fun h =>
          Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos j))
            (List.mem_singleton.mp (selected.mp h))
        rw [survivors, ite_eq_right later, Nat.add_succ, ← Nat.succ_add,
          ih (base + 1) j]
        rfl
  have fromZero := fromIndex xs 0 i
  rw [Nat.zero_add] at fromZero
  exact fromZero

theorem remove {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} {i : Nat} (valid : leaf c s p xs)
    (stored : s p = some page) (lt : i < xs.length) (many : 1 < xs.length) :
    let ys := xs.take i ++ xs.drop (i + 1)
    let ds := plan c xs [i]
    let out := removeRanges true c xs.length (leafSize c xs) ds page
    Safe true c xs.length (leafSize c xs) ds page ∧
    Layout c ys out ∧ ∀ next : Store, next p = some out →
      leaf c next p ys ∧ readPage c next p = some (.leaf ys) := by
  let ⟨safe, erased⟩ := erase true valid stored (legal_single lt)
  rw [← survivors_one]
  exact ⟨safe, erased.layout, fun _ data => erased.live many data⟩

-- Split the scan at the one skipped row. Each side has constant deltas,
-- so the two loops of remove are instances of adjustments with no holes.
private theorem split_adjustments (c : Config) (vt : Nat) (d : Removal)
    (first pre post dk dv : Nat) (atHole : d.index = first + pre) :
    adjustments c vt (pre + (post + 1)) first [d] dk dv =
      adjustments c vt pre first [] dk dv ++
      adjustments c vt post (d.index + 1) [] (dk + d.key.len)
        (dv + d.value.len) := by
  induction pre generalizing first with
  | zero =>
    rw [Nat.add_zero] at atHole
    rw [Nat.zero_add, adjustments.eq_2, nextRemoval, ite_eq_left atHole, atHole]
    rfl
  | succ pre ih =>
    have later : first < d.index := by
      rw [atHole]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos pre)
    have atNext : d.index = first + 1 + pre := by
      rw [atHole, Nat.add_succ, Nat.succ_add]
    rw [Nat.succ_add, adjustments.eq_2, nextRemoval,
      ite_eq_right (Nat.ne_of_gt later), adjustments.eq_2 c vt first [] dk dv pre]
    dsimp only [nextRemoval]
    rw [ih _ atNext]
    simp only [List.append_assoc]

theorem single_updates (c : Config) {n : Nat} (d : Removal) (valid : d.index < n) :
    TwoLoops c n d := by
  unfold TwoLoops
  let p := stride c.keyWidth + stride c.valueWidth
  have pos : d.index + (n - (d.index + 1) + 1) = n := by
    rw [← Nat.add_assoc, Nat.add_right_comm, Nat.add_sub_of_le valid]
  have split := split_adjustments c (valueTable c n) d 0 d.index
    (n - (d.index + 1)) p (p + d.key.len) (Nat.zero_add _).symm
  rw [pos] at split
  dsimp only [updates, total, List.length_singleton, ptrBytes]
  rw [Nat.mul_one]
  exact split

theorem single_holes (c : Config) (n : Nat) (d : Removal) :
    let vt := valueTable c n
    holes true c n [d] =
      [⟨slot c.keyWidth 4 d.index, slot c.keyWidth 4 (d.index + 1)⟩,
       ⟨slot c.valueWidth vt d.index, slot c.valueWidth vt (d.index + 1)⟩,
       d.key, d.value] := by
  have one (w : Option Nat) (base : Nat) :
      slots true w base [d] =
        [⟨slot w base d.index, slot w base (d.index + 1)⟩] := by
    rw [slot_next]
    cases w <;> rfl
  unfold holes
  rw [one, one]
  rfl

-- The initial prefix of key pointers stays in place. Removing the
-- identity copy from the generic sweep leaves exactly remove's four moves.
theorem single_moves {c n limit page} {d : Removal}
    (h : Safe true c n limit [d] page) :
    FourMoves c n limit page d := by
  unfold FourMoves
  let ⟨_, _, _, _, _, sw, _⟩ := h
  rw [single_holes] at sw
  dsimp only [SweepSafe] at sw
  have keyStartLe := sw.1.1.2.1
  have identity := move_self (src := 4) sw.1.1.2.2.1
  rw [identity, Nat.add_sub_of_le keyStartLe] at sw
  let one := sw.2.2.2
  let two := one.2.2.2
  let three := two.2.2.2
  refine ⟨one.1, two.1, three.1, three.2.2.2, ?_⟩
  dsimp only [removeRanges, compact]
  rw [ite_eq_left rfl, single_holes]
  dsimp only [sweep]
  rw [identity, Nat.add_sub_of_le keyStartLe]

private theorem destination {a b stop gap : Nat}
    (diff : a + gap = b) (order : b ≤ stop) :
    a + (stop - b) + gap = stop := by
  rw [Nat.add_right_comm, diff, Nat.add_sub_of_le order]

private theorem preceding {dst base pos old gap : Nat}
    (cursor : dst + gap = pos) (start : base + gap = old) (order : old ≤ pos) :
    dst = base + (pos - old) := by
  apply Nat.add_right_cancel (m := gap)
  rw [cursor, Nat.add_right_comm, start, Nat.add_sub_of_le order]

-- The three intermediate destination checks in remove. For a deletion
-- plan, begins follows from the definition of field at the key data base.
theorem single_destinations {c n limit page} {d : Removal}
    (h : Safe true c n limit [d] page) (begins : keyStart c n ≤ d.key.start) :
    Destinations c n d := by
  unfold Destinations
  let p := stride c.keyWidth + stride c.valueWidth
  have dec : n - 1 + 1 = n := Nat.sub_add_cancel h.1
  have oldKeys : keyStart c (n - 1) + p = keyStart c n := by
    rw [keyStart_eq, keyStart_eq, ptrBytes, ptrBytes, Nat.add_assoc,
      ← Nat.mul_succ, show (n - 1).succ = n from dec]
  have oldValues : valueTable c (n - 1) + stride c.keyWidth = valueTable c n := by
    rw [valueTable, ← slot_next, dec]
    rfl
  let ⟨_, _, _, _, _, sw, _⟩ := h
  rw [single_holes] at sw
  dsimp only [SweepSafe] at sw
  let key := sw.2.2.2
  let val := key.2.2.2
  let kd := val.2.2.2
  have first := destination (slot_next c.keyWidth 4 d.index).symm key.1.1.2.1
  have second := destination
    (gap := p) (by
      rw [show p = stride c.keyWidth + stride c.valueWidth from rfl,
        ← Nat.add_assoc, first, slot_next]) val.1.1.2.1
  have keyLen : d.key.start + d.key.len = d.key.stop :=
    Nat.add_sub_of_le val.2.1
  have third := destination
    (gap := p + d.key.len) (by rw [← Nat.add_assoc, second, keyLen]) kd.1.1.2.1
  have le : keyStart c n + d.key.len ≤ d.value.start := by
    have endLe := Nat.add_le_add_right begins d.key.len
    rw [keyLen] at endLe
    exact Nat.le_trans endLe kd.1.1.2.1
  refine ⟨?_, preceding second oldKeys begins, ?_, ?_⟩
  · apply Nat.add_right_cancel (m := stride c.keyWidth)
    rw [first, slot, slot, Nat.add_right_comm, oldValues]
  · rw [Nat.add_comm] at le
    exact Nat.le_sub_of_add_le le
  · rw [Nat.sub_sub]
    exact preceding third (by rw [← Nat.add_assoc, oldKeys]) le

end LeafErase
