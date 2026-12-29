-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocLayout

namespace Reloc
open Spec

-- The page has two parallel arrays. Track the processed prefix of each
-- separately. Seen numbers refer to the immutable input. The checksum
-- suffix and all unprocessed numbers still come from that input.
structure Window where
  seen : List Page
  sums : Bytes
  nums : Bytes
  rest : Bytes

namespace Window

def start (b : Branch) : Window := ⟨[], [], [], b.sums⟩

structure Ready (w : Window) (b : Branch) (ps : List Page) : Prop where
  split : b.ps = w.seen ++ ps
  sums : w.sums.length = 16 * w.seen.length
  nums : w.nums.length = 8 * w.seen.length
  rest : w.rest.length = 16 * ps.length

def form (w : Window) (b : Branch) (sums nums : Bytes) :=
  b.head ++ w.sums ++ sums ++ w.nums ++ nums ++ b.tail

def current (w : Window) (b : Branch) (ps : List Page) :=
  w.form b w.rest (ps.flatMap Page.encode)

def expected (w : Window) (b : Branch) (r : Plan) (m : Memory) (ps : List Page) :=
  w.form b (sumArray r m ps w.rest) ((ps.map (address r m)).flatMap Page.encode)

def push (w : Window) (p : Page) (dest : Option Page) : Window :=
  ⟨w.seen ++ [p],
    w.sums ++ (if dest.isSome then deferred else w.rest.take 16),
    w.nums ++ (dest.getD p).encode, w.rest.drop 16⟩

variable {w : Window} {b : Branch} {r : Plan} {p q : Page} {ps : List Page}

theorem ready (b : Branch) : (start b).Ready b b.ps :=
  ⟨rfl, rfl, rfl, b.sumSize⟩

theorem initial (b : Branch) : (start b).current b b.ps = b.raw := by
  simp only [current, form, start, Branch.raw, Branch.form, List.append_nil]

theorem final (b : Branch) (r : Plan) (m : Memory) :
    (start b).expected b r m b.ps = b.output r m := by
  simp only [expected, form, start, Branch.output, Branch.form, List.append_nil]

theorem pushed (w : Window) (p : Page) (dest : Option Page) :
    (w.push p dest).seen.length = w.seen.length + 1 :=
  List.length_append

theorem Ready.advance (h : w.Ready b (p :: ps)) (dest : Option Page) :
    (w.push p dest).Ready b ps := by
  have sizes := splitSums h.rest
  refine ⟨?_, ?_, ?_, sizes.2⟩
  · rw [h.split]
    unfold push
    exact (List.append_assoc w.seen [p] ps).symm
  · rw [pushed, Nat.mul_succ]
    unfold push
    dsimp only
    rw [List.length_append, h.sums]
    split
    · rfl
    · rw [sizes.1]
  · rw [pushed, Nat.mul_succ]
    unfold push
    dsimp only
    rw [List.length_append, h.nums, pageBytes]

theorem Ready.count (h : w.Ready b ps) :
    w.seen.length + ps.length = b.n + 1 := by
  rw [← List.length_append, ← h.split, b.arity]

theorem Ready.pos (h : w.Ready b (p :: ps)) : w.seen.length < b.n + 1 := by
  rw [← h.count]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem Ready.read (h : w.Ready b (p :: ps)) :
    Slice b.raw (numberAt (b.n + 1) w.seen.length)
      (numberAt (b.n + 1) w.seen.length + 8) p.encode := by
  refine ⟨b.head ++ b.sums ++ w.seen.flatMap Page.encode,
    ps.flatMap Page.encode ++ b.tail, ?_, ?_, ?_⟩
  · simp only [Branch.raw, Branch.form, h.split, List.flatMap_append,
      List.flatMap_cons, List.append_assoc]
  · rw [List.length_append, List.length_append, b.headSize, b.sumSize, b.arity,
      Tree.pages_length]
    rfl
  · rw [pageBytes]

theorem skip :
    (w.push p none).current b ps = w.current b (p :: ps) := by
  have eq : w.rest.take 16 ++ w.rest.drop 16 = w.rest :=
    List.take_append_drop _ _
  change (b.head ++ (w.sums ++ w.rest.take 16) ++ w.rest.drop 16 ++
    (w.nums ++ p.encode) ++ ps.flatMap Page.encode ++ b.tail) = _
  rw [List.append_assoc b.head, List.append_assoc w.sums, eq]
  simp only [current, form, List.flatMap_cons, List.append_assoc]

-- Write the checksum into the copied page. Rereading bytes 2..4 gives
-- the same key count. The second overwrite starts after all checksums,
-- including the *remaining* ones, followed by the number prefix.
theorem Ready.write {k : Kind} {m : Memory} {dest : Page}
    (h : w.Ready b (p :: ps)) (valid : dest.valid) :
    Run k r Input.writeChild unitVal writer
      (opened m q ((w.push p (some dest)).current b ps)) 0
      (init [writer, .num w.seen.length, .page dest, .num 999])
      (opened m q (w.current b (p :: ps))) := by
  let pre := b.head ++ w.sums
  let rest := w.rest.drop 16
  let middle := pre ++ deferred ++ rest ++ w.nums
  let tail := ps.flatMap Page.encode ++ b.tail
  have sizes := splitSums h.rest
  have len : middle.length = numberAt (b.n + 1) w.seen.length := by
    unfold middle pre rest numberAt
    rw [List.length_append, List.length_append, List.length_append,
      List.length_append, b.headSize, h.sums, h.nums, sizes.2, ← h.count,
      List.length_cons, Nat.mul_add, Nat.mul_succ,
      show deferred.length = 16 from rfl]
    simp only [Nat.add_assoc]
    rw [Nat.add_left_comm 16 (16 * ps.length)]
  refine writeChild (mid := middle ++ p.encode ++ tail) b.bound h.pos valid
    ⟨pre, w.rest.take 16, rest ++ w.nums ++ p.encode ++ tail, ?_, ?_, ?_, ?_, ?_⟩
    ?_ ⟨middle, p.encode, tail, rfl, len, ?_, ?_, ?_⟩
  · have eq : w.rest.take 16 ++ rest = w.rest := List.take_append_drop _ _
    unfold current form
    rw [← eq, List.flatMap_cons, List.take_left' sizes.1]
    simp only [pre, tail, List.append_assoc]
  · rw [show pre.length = _ from List.length_append, b.headSize, h.sums]
    rfl
  · rw [sizes.1]
  · rw [sizes.1]
    rfl
  · simp only [middle, List.append_assoc]
  · simp only [middle, pre, List.append_assoc]
    exact b.keys _
  · rw [pageBytes]
  · rw [pageBytes, pageBytes]
  · change b.head ++ (w.sums ++ deferred) ++ rest ++ (w.nums ++ dest.encode) ++
      ps.flatMap Page.encode ++ b.tail = _
    simp only [middle, pre, tail, List.append_assoc]

theorem pushExpected {m : Memory} (rd : (m p).reads = 1) :
    (w.push p (r.request p)).expected b r m ps =
      w.expected b r m (p :: ps) := by
  have e : selected r m p = r.request p := by
    rw [selected, ite_eq_left rd]
  simp only [expected, form, push, sumArray, sumSlot, address, e, List.map_cons,
    List.flatMap_cons, List.append_assoc]

end Window
end Reloc
