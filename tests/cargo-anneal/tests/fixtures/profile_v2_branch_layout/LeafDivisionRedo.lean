-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchRight
import LeafDivisionSpec
import BuilderLimit
import Tree

namespace LeafDivision
open Spec Dispatch SplitMir Dispatch.BranchArgs

structure Admissible (xs : List Entry) : Prop where
  len : 1 < xs.length
  count : xs.length ≤ 131070
  space : payload xs < 2 ^ 64

theorem pairAt {xs : List Entry} {i : Nat} {x : Entry} (h : xs[i]? = some x) :
    (xs.map Dispatch.pair)[i]? = some (Dispatch.pair x) := by
  rw [List.getElem?_map, h]
  rfl

theorem keySum (a b : List Entry) : kb (a ++ b) = kb a + kb b := by
  simp only [kb, List.map_append, List.flatten_append, List.length_append]

theorem valueSum (a b : List Entry) : vb (a ++ b) = vb a + vb b := by
  simp only [vb, List.map_append, List.flatten_append, List.length_append]

theorem total (a b : List Entry) :
    payload (a ++ b) = payload a + payload b := by
  change kb _ + vb _ = (kb a + vb a) + (kb b + vb b)
  rw [keySum, valueSum, Nat.add_add_add_comm]

theorem under {xs : List Entry} (h : Admissible xs) (i : Nat) :
    payload (xs.take i) < 2 ^ 64 := by
  have space := h.space
  have sum := total (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at sum
  rw [sum] at space
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) space

theorem pieces (xs : List Entry) (i : Nat) :
    kb xs = kb (xs.take i) + kb (xs.drop i) ∧
    vb xs = vb (xs.take i) + vb (xs.drop i) := by
  have k := keySum (xs.take i) (xs.drop i)
  have v := valueSum (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at k v
  exact ⟨k, v⟩

theorem grow {xs : List Entry} (i : Nat) (h : i < xs.length) :
    kb (xs.take (i + 1)) = kb (xs.take i) + xs[i].1.length ∧
    vb (xs.take (i + 1)) = vb (xs.take i) + xs[i].2.length := by
  rw [List.take_succ_eq_append_getElem h, keySum, valueSum]
  simp only [kb, vb, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.length_append, List.length_nil, Nat.add_zero, and_self]

noncomputable def tailCursor (c : Config) (xs : List Entry) (d i : Nat) :=
  pack [(1, input c xs), (6, .word d), (101, grant 0), (160, grant 1),
    (171, writer 1), (192, .range i (xs.map Dispatch.pair).length)]

theorem tail (c : Config) (xs : List Entry) (d : Nat)
    (hd : 0 < d) (x y : Entry) (hx : xs[d - 1]? = some x)
    (hy : xs[d]? = some y) (sep : Bytes) (rows : List Entry)
    (i : Nat) (suffix : xs.drop i = rows) :
    Run body_0 (output sep) 83 (tailCursor c xs d i)
      (rows.map (item 1) ++ [close 1, separate x y sep]) := by
  induction rows generalizing i with
  | nil =>
    have stop : (xs.map Dispatch.pair).length ≤ i := by
      rw [List.length_map]
      exact List.drop_eq_nil_iff.mp suffix
    have one := Nat.not_lt_of_ge hd
    have prev := pairAt hx
    have next := pairAt hy
    refine .stop rfl stop (.jump rfl (.call rfl (.check rfl one ?_)))
    exact .index rfl prev (.index rfl next (.call rfl (.jump rfl (.done rfl rfl))))
  | cons e rest ih =>
    have atI : xs[i]? = some e := by
      have pick : (xs.drop i)[0]? = some e := by rw [suffix]; rfl
      rw [List.getElem?_drop] at pick
      exact pick
    have more : i < (xs.map Dispatch.pair).length := by
      rw [List.length_map]
      let ⟨m, _⟩ := List.getElem?_eq_some_iff.mp atI
      exact m
    have later : xs.drop (i + 1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    have idx := pairAt atI
    refine .more rfl more (.jump rfl (.index rfl idx (.call rfl (.jump rfl ?_))))
    exact .trim [1, 6, 101, 160, 171, 192] (ih _ later)

noncomputable def middle (c : Config) (xs : List Entry) (d : Nat) :=
  pack [(1, input c xs), (6, .word d), (7, .word (kb (xs.take d))),
    (8, .word (vb (xs.take d))), (101, grant 0)]

theorem second (c : Config) (xs : List Entry) (h : Admissible xs)
    (d : Nat) (hd : 0 < d) (bound : d < xs.length)
    (x y : Entry) (hx : xs[d - 1]? = some x) (hy : xs[d]? = some y)
    (sep : Bytes) :
    Run body_0 (output sep) 64 (middle c xs d)
      (build c xs (xs.drop d) 1 ++ [separate x y sep]) := by
  have small : d ≤ (xs.map Dispatch.pair).length := by
    rw [List.length_map]
    exact Nat.le_of_lt bound
  have count : (xs.drop d).length = (xs.map Dispatch.pair).length - d := by
    rw [List.length_drop, List.length_map]
  let ⟨ks, vs⟩ := pieces xs d
  have keys : kb (xs.take d) ≤ kb xs := by
    rw [ks]
    exact Nat.le_add_right _ _
  have vals : vb (xs.take d) ≤ vb xs := by
    rw [vs]
    exact Nat.le_add_right _ _
  have rest : payload xs = payload (xs.take d) + payload (xs.drop d) := by
    have parts := total (xs.take d) (xs.drop d)
    rw [List.take_append_drop] at parts
    exact parts
  have subKey := Nat.not_lt_of_ge keys
  have fit := Nat.not_le_of_gt h.space
  have first := Nat.not_lt_of_ge (Nat.le_trans keys (Nat.le_add_right _ (vb xs)))
  have last := Nat.not_lt_of_ge (Nat.le_trans vals
    (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.add_le_add_right keys (vb xs))))
  have diff : payload (xs.drop d) =
      payload xs - kb (xs.take d) - vb (xs.take d) := by
    rw [Nat.sub_sub, rest]
    exact (Nat.add_sub_cancel_left (payload (xs.take d)) _).symm
  have diffKeys : kb (xs.drop d) = kb xs - kb (xs.take d) := by
    rw [ks, Nat.add_sub_cancel_left]
  have sub := Nat.not_lt_of_ge small
  unfold build
  rw [count, diff, diffKeys]
  refine .jump rfl (.check rfl sub (.check rfl fit (.check rfl first (.check rfl last (.call rfl ?_)))))
  refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl ?_))))
  refine .trim [1, 6, 7, 101, 160, 173] ?_
  change Run _ _ 76 (pack [(1, input c xs), (6, .word d),
    (7, .word (kb (xs.take d))), (101, grant 0), (160, grant 1),
    (173, window 1)]) _
  refine .jump rfl ?_
  refine .check rfl sub (.check rfl subKey (.call rfl (.jump rfl (.jump rfl (.jump rfl ?_)))))
  change Run _ _ 83 _ (((xs.drop d).map (item 1) ++ [close 1]) ++
    [separate x y sep])
  rw [List.append_assoc]
  exact .trim [1, 6, 101, 160, 171, 192] (tail c xs d hd x y hx hy sep _ d rfl)

noncomputable def firstCursor (c : Config) (xs : List Entry) (d i : Nat) :=
  pack [(1, input c xs), (6, .word d), (7, .word (kb (xs.take d))),
    (8, .word (vb (xs.take d))), (101, grant 0), (112, writer 0),
    (124, .range i d)]

theorem first (c : Config) (xs : List Entry) (h : Admissible xs)
    (d : Nat) (hd : 0 < d) (bound : d < xs.length)
    (x y : Entry) (hx : xs[d - 1]? = some x) (hy : xs[d]? = some y)
    (sep : Bytes) (rows : List Entry) (i : Nat)
    (suffix : (xs.take d).drop i = rows) :
    Run body_0 (output sep) 58 (firstCursor c xs d i)
      (rows.map (item 0) ++ close 0 :: (build c xs (xs.drop d) 1 ++
        [separate x y sep])) := by
  induction rows generalizing i with
  | nil =>
    have stop := List.drop_eq_nil_iff.mp suffix
    rw [List.length_take_of_le (Nat.le_of_lt bound)] at stop
    refine .stop rfl stop (.jump rfl (.call rfl ?_))
    exact .trim [1, 6, 7, 8, 101] (second c xs h d hd bound x y hx hy sep)
  | cons e rest ih =>
    have atI : (xs.take d)[i]? = some e := by
      have pick : ((xs.take d).drop i)[0]? = some e := by
        rw [suffix]
        rfl
      rw [List.getElem?_drop] at pick
      exact pick
    let ⟨more, _⟩ := List.getElem?_eq_some_iff.mp atI
    rw [List.length_take_of_le (Nat.le_of_lt bound)] at more
    have later : (xs.take d).drop (i + 1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    rw [List.getElem?_take, ite_eq_left more] at atI
    have idx := pairAt atI
    refine .more rfl more (.jump rfl (.index rfl idx (.call rfl (.jump rfl ?_))))
    exact .trim [1, 6, 7, 8, 101, 112, 124] (ih _ later)

noncomputable def sized (c : Config) (xs : List Entry) (d : Nat) :=
  pack [(1, input c xs), (6, .word d), (7, .word (kb (xs.take d))),
    (8, .word (vb (xs.take d)))]

theorem send (c : Config) (xs : List Entry) (h : Admissible xs)
    (d : Nat) (hd : 0 < d) (bound : d < xs.length)
    (x y : Entry) (hx : xs[d - 1]? = some x) (hy : xs[d]? = some y)
    (sep : Bytes) :
    Run body_0 (output sep) 47 (sized c xs d)
      (build c xs (xs.take d) 0 ++ (build c xs (xs.drop d) 1 ++
        [separate x y sep])) := by
  have fit := Nat.not_le_of_gt (under h d)
  have count := List.length_take_of_le (Nat.le_of_lt bound)
  rw [build, count]
  refine .check rfl fit (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl ?_)))))
  refine .call rfl (.call rfl (.jump rfl (.jump rfl ?_)))
  change Run _ _ 58 _ (((xs.take d).map (item 0) ++ [close 0]) ++
    (build c xs (xs.drop d) 1 ++ [separate x y sep]))
  rw [List.append_assoc]
  exact .trim [1, 6, 7, 8, 101, 112, 124]
    (first c xs h d hd bound x y hx hy sep _ 0 rfl)

noncomputable def recount (c : Config) (xs : List Entry) (d i : Nat) :=
  pack [(1, input c xs), (6, .word d), (7, .word (kb (xs.take i))),
    (8, .word (vb (xs.take i))), (74, .range i d)]

theorem increments {xs : List Entry} (h : Admissible xs) (i : Nat)
    (hi : i < xs.length) :
    let k := kb (xs.take i) + xs[i].1.length
    let v := vb (xs.take i) + xs[i].2.length
    ¬2 ^ 64 ≤ k ∧ ¬2 ^ 64 ≤ v ∧ ¬2 ^ 64 ≤ k + v := by
  intro k v
  let ⟨ka, va⟩ := grow i hi
  have fit : k + v < 2 ^ 64 := by
    have sum := under h (i + 1)
    change kb _ + vb _ < _ at sum
    rw [ka, va] at sum
    exact sum
  exact ⟨Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit),
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit),
    Nat.not_le_of_gt fit⟩

theorem redo {c : Config} {xs : List Entry} (h : Admissible xs)
    {es : List Event} {out : Data} {d : Nat} (bound : d < xs.length)
    (next : Run body_0 out 47 (sized c xs d) es)
    (n i : Nat) (count : i + n = d) :
    Run body_0 out 36 (recount c xs d i) es := by
  induction n generalizing i with
  | zero =>
    have eq : i = d := count
    subst i
    have stop := Nat.le_refl d
    refine .stop rfl stop (.jump rfl (.jump rfl ?_))
    exact .trim [1, 6, 7, 8] next
  | succ n ih =>
    have more : i < d := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hi := Nat.lt_trans more bound
    have idx := pairAt (List.getElem?_eq_getElem hi)
    let ⟨k, v, _⟩ := increments h i hi
    refine .more rfl more (.jump rfl (.index rfl idx (.jump rfl (.check rfl k ?_))))
    refine .index rfl idx (.jump rfl (.check rfl v (.jump rfl ?_)))
    have later := ih (i + 1) (by
      rw [Nat.add_right_comm i 1 n, Nat.add_assoc]
      exact count)
    let ⟨ka, va⟩ := grow i hi
    unfold recount at later
    rw [ka, va] at later
    exact .trim [1, 6, 7, 8, 74] later

end LeafDivision
