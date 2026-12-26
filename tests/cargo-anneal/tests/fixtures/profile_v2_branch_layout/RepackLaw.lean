-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepackAdjust
import Neighbors

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs : List Arm} {i n : Nat}

theorem close (valid : p.Valid) :
    p.i + 1 + slots p = p.n := Nat.add_sub_of_le valid.2.1

theorem formed (valid : p.Valid) (h : Compact p.c xs) :
    Live p.c (children p xs) ∧ 2 ≤ (children p xs).length := by
  let ⟨many, small⟩ := extra valid h
  rw [← count valid] at many small
  have left : 0 + p.i < p.n := by rw [Nat.zero_add]; exact valid.2.1
  have last : p.i + 1 + slots p ≤ p.n := Nat.le_of_eq (close valid)
  have first : Complete (before p) := allKeys valid left
  refine ⟨⟨List.length_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) many),
    small, appendSound (appendSound (safe valid (Nat.le_of_lt left))
      (sound valid h.1.sound)) (safe valid last), ?_⟩, many⟩
  cases Nat.eq_or_lt_of_le valid.2.1 with
  | inl endAt =>
    have nil : after p = [] := by
      unfold after slots
      rw [← endAt, Nat.sub_self]
      rfl
    rw [children, nil, List.append_nil]
    exact appendKnown first (known p h.1.known)
  | inr more =>
    exact appendKnown (appendComplete first (allKnown valid h.1.known more))
      (most valid last)

theorem half {groups : List (List Arm)} (many : ∀ xs, xs ∈ groups → 2 ≤ xs.length) :
    groups.length + groups.length ≤ groups.flatten.length := by
  induction groups with
  | nil => exact Nat.le_refl _
  | cons a more ih =>
    rw [List.length_cons, List.flatten_cons, List.length_append,
      Nat.add_assoc, Nat.add_left_comm 1, ← Nat.add_assoc, Nat.add_comm _ (1+1)]
    exact Nat.add_le_add (many _ (.head _)) (ih (fun _ m => many _ (.tail _ m)))

theorem small (law : Level.Law) (gs : Packing.Supply)
    (h : Live c xs) (many : 2 ≤ xs.length) :
    (parents c xs gs).length < 2 ^ 62 := by
  obtain ⟨flat, sized, res⟩ := law.2 c xs (inputs h many)
  have bound := half (fun _ m => (sized _ m).1)
  rw [flat] at bound
  unfold parents
  rw [(res gs).2.1]
  apply Nat.lt_of_not_ge
  intro high
  exact Nat.not_le_of_lt h.small
    (Nat.le_trans (Nat.add_le_add high high) bound)

end TreeFlow.Repack

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs ys : List Arm} {i n cap : Nat}
  {ds : List Data} {rest : List Event} {out : Data}

def left (p : Parent) (xs : List Arm) (cap : Nat) (ds : List Data) (i : Nat)
    (out : Data) :=
  Run body_122 out 11 (Dispatch.pack
    [(1, helper p.c), (3, .word p.i), (4, vector xs), (5, p.a.rd),
     (8, .word p.n), (15, .buffer cap ds), (27, .range i p.i)])

def middle (p : Parent) (xs : List Arm) (cap : Nat) (ds : List Data) (i : Nat)
    (out : Data) :=
  Run body_122 out 20 (Dispatch.pack
    [(1, helper p.c), (3, .word p.i), (4, vector xs), (5, p.a.rd),
     (8, .word p.n), (15, .buffer cap ds),
     (47, .range i (xs.map elem).length)])

def rightPart (p : Parent) (xs : List Arm) (cap : Nat) (ds : List Data) (i : Nat)
    (out : Data) :=
  Run body_122 out 44 (Dispatch.pack
    [(1, helper p.c), (3, .word p.i), (4, vector xs), (5, p.a.rd),
     (8, .word p.n), (15, .buffer cap ds), (90, .range i p.n)])

theorem start (valid : p.Valid) (h : Compact p.c xs)
    (next : left p xs (room p xs) [] 0 out rest) :
    Trace body_122 (p.source (vector xs)) (headCalls p ++ rest) out := by
  have pos := valid.2.1
  have yes := Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 2) valid.2.2.1)
  have add := Nat.not_le_of_lt (Nat.lt_trans (extra valid h).2
    (by decide : 2 ^ 63 < 2 ^ 64))
  unfold room at add next
  rw [← List.length_map (f := elem)] at add next
  refine .call rfl (.call rfl (.call rfl (.yes rfl pos (.check rfl yes (.jump rfl
    (.check rfl add (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 5, 8, 15, 27] ?_))))))))))
  exact next

theorem toMiddle (next : middle p xs cap ds 0 out rest) :
    left p xs cap ds p.i out rest := by
  have stop := Nat.le_refl p.i
  refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 5, 8, 15, 47] ?_)))))
  exact next

theorem toRight (valid : p.Valid) (next : rightPart p xs cap ds (p.i+1) out rest) :
    middle p xs cap ds (xs.map elem).length out rest := by
  have stop := Nat.le_refl (xs.map elem).length
  have safe := Nat.not_le_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans valid.2.1 (smallCount valid)) (by decide : 65536 < 2 ^ 64))
  refine .stop rfl stop (.jump rfl (.check rfl safe (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 5, 8, 15, 90] ?_)))))
  exact next

theorem finish (eq : ys.length = cap) (out : List Arm) :
    rightPart p xs cap (ys.map elem) p.n (success (vector out))
      [packNodes p.c ys out] := by
  subst cap
  have stop := Nat.le_refl p.n
  exact .stop rfl stop (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.done rfl rfl)))))

end TreeFlow.Repack

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs : List Arm} {x : Arm} {i n cap : Nat}
  {ds : List Data} {rest : List Event} {out : Data}

def selectNode (p : Parent) (xs : List Arm) (cap : Nat) (ds : List Data)
    (i : Nat) (x : Arm) (out : Data) :=
  Run body_122 out 26 (Dispatch.pack
    [(1, helper p.c), (3, .word p.i), (4, vector xs), (5, p.a.rd),
     (8, .word p.n), (15, .buffer cap ds),
     (47, .range (i+1) (xs.map elem).length), (54, .word i), (55, elem x),
     (61, .word (i+1)), (64, .word (xs.map elem).length)])

theorem pick (take : i < (xs.map elem).length) (more : i+1 < 2^64)
    (get : (xs.map elem)[i]? = some (elem x))
    (next : selectNode p xs cap ds i x out rest) :
    middle p xs cap ds i out rest := by
  have low := Nat.not_le_of_lt more
  refine .more rfl take (.jump rfl (.index rfl get (.check rfl low (.jump rfl
    (.trim [1, 3, 4, 5, 8, 15, 47, 54, 55, 61, 64] ?_)))))
  exact next

theorem pass (later : i+1 ≠ (xs.map elem).length) (space : ds.length < cap)
    (known : x.k = some x.key)
    (next : middle p xs cap (ds ++ [elem x]) (i+1) out rest) :
    selectNode p xs cap ds i x out (owned x.k :: rest) := by
  unfold selectNode
  unfold elem at next ⊢
  rw [known] at next ⊢
  refine .no rfl later (.jump rfl (.call rfl (.jump rfl (.check rfl space
    (.jump rfl (.trim [1, 3, 4, 5, 8, 15, 47] ?_))))))
  exact next

theorem existing {k : Bytes} {q : Page} {sum : BitVec 128}
    (final : i+1 = (xs.map elem).length) (space : ds.length < cap)
    (next : middle p xs cap (ds ++ [elem ⟨q, sum, some k⟩]) (i+1) out rest) :
    selectNode p xs cap ds i ⟨q, sum, some k⟩ out (owned (some k) :: rest) := by
  refine .yes rfl final (.jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
    (.check rfl space (.jump rfl (.trim [1, 3, 4, 5, 8, 15, 47] ?_))))))))
  exact next

theorem inheritKey {q : Page} {sum : BitVec 128}
    (final : i+1 = (xs.map elem).length) (space : ds.length < cap)
    (next : middle p xs cap (ds ++ [elem ⟨q, sum, key p p.i⟩]) (i+1) out rest) :
    selectNode p xs cap ds i ⟨q, sum, none⟩ out (saveKey p p.i ++ rest) := by
  unfold saveKey asks
  cases eq : key p p.i with
  | none =>
    rw [eq] at next
    refine .yes rfl final (.jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.jump rfl (.jump rfl (.check rfl space (.jump rfl
      (.trim [1, 3, 4, 5, 8, 15, 47] ?_))))))))))
    exact next
  | some k =>
    rw [eq] at next
    refine .yes rfl final (.jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.check rfl space (.jump rfl
      (.trim [1, 3, 4, 5, 8, 15, 47] ?_)))))))))))
    exact next

end TreeFlow.Repack

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {xs : List Arm} {i n cap : Nat} {ds : List Data}
  {rest : List Event} {out : Data}

theorem initial (endAt : i + n = p.i)
    (space : ds.length + n ≤ cap)
    (next : left p xs cap (ds ++ (keepNodes p i n).map elem) p.i out rest) :
    left p xs cap ds i out (copies p i n ++ rest) := by
  induction n generalizing ds i with
  | zero =>
    change left _ _ _ (ds ++ []) _ _ _ at next
    rw [List.append_nil] at next
    have eq : i = p.i := endAt
    rw [eq]
    exact next
  | succ n ih =>
    have len : i + 1 + n = p.i := by rw [Nat.add_right_comm]; exact endAt
    have take : i < p.i := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len)
    have room : ds.length < cap :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) space
    have capacity : (ds ++ [elem (original p i)]).length + n ≤ cap := by
      rw [List.length_append, Nat.add_right_comm]; exact space
    rw [keepNodes, List.map_cons] at next
    refine .more rfl take (.jump rfl (.call rfl (.check rfl room (.jump rfl
      (.trim [1, 3, 4, 5, 8, 15, 27] ?_)))))
    have tail := ih len capacity
    rw [List.append_assoc] at tail
    exact tail next

theorem finalPart (endAt : i + n = p.n)
    (space : ds.length + n ≤ cap)
    (next : rightPart p xs cap (ds ++ (keepNodes p i n).map elem) p.n out rest) :
    rightPart p xs cap ds i out (copies p i n ++ rest) := by
  induction n generalizing ds i with
  | zero =>
    change rightPart _ _ _ (ds ++ []) _ _ _ at next
    rw [List.append_nil] at next
    have eq : i = p.n := endAt
    rw [eq]
    exact next
  | succ n ih =>
    have len : i + 1 + n = p.n := by rw [Nat.add_right_comm]; exact endAt
    have take : i < p.n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len)
    have room : ds.length < cap :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) space
    have capacity : (ds ++ [elem (original p i)]).length + n ≤ cap := by
      rw [List.length_append, Nat.add_right_comm]; exact space
    rw [keepNodes, List.map_cons] at next
    refine .more rfl take (.jump rfl (.call rfl (.check rfl room (.jump rfl
      (.trim [1, 3, 4, 5, 8, 15, 90] ?_)))))
    have tail := ih len capacity
    rw [List.append_assoc] at tail
    exact tail next

end TreeFlow.Repack

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {xs ys all : List Arm} {x : Arm} {i cap : Nat}
  {ds : List Data} {rest : List Event} {out : Data}

theorem lastNode (final : i + 1 = (all.map elem).length) (space : ds.length < cap)
    (next : middle p all cap (ds ++ [elem (completeLast p x)]) (i+1) out rest) :
    selectNode p all cap ds i x out (renew p [x] ++ rest) := by
  cases x with
  | mk q sum k =>
    cases k with
    | none => exact inheritKey final space next
    | some => exact existing final space next

theorem graft (small : all.length < 2 ^ 62) (known : Known xs)
    (span : (all.map elem).drop i = xs.map elem)
    (index : i ≤ (all.map elem).length)
    (space : ds.length + xs.length ≤ cap)
    (next : middle p all cap (ds ++ (adjust p xs).map elem) (all.map elem).length
      out rest) :
    middle p all cap ds i out (renew p xs ++ rest) := by
  induction xs generalizing ds i with
  | nil =>
    change middle _ _ _ (ds ++ []) _ _ _ at next
    rw [List.append_nil] at next
    have stop := List.drop_eq_nil_iff.mp span
    have eq := Nat.le_antisymm index stop
    rw [eq]
    exact next
  | cons x xs ih =>
    rw [List.map_cons] at span
    let ⟨take, get, later⟩ := Packing.current span
    have more : i+1 < 2^64 := Nat.lt_of_le_of_lt take (by
      rw [List.length_map]; exact Nat.lt_trans small (by decide))
    have room : ds.length < cap :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) space
    refine pick take more get ?_
    cases xs with
    | nil =>
      have final := Nat.le_antisymm take (List.drop_eq_nil_iff.mp later)
      rw [← final] at next
      exact lastNode final room next
    | cons y ys =>
      have following := (Packing.current (x := elem y) (ys := ys.map elem)
        (xs := all.map elem) (k := i+1) later).1
      have member : x.k = some x.key := known x (.head _)
      have tail : Known (y :: ys) := fun a m => known _ (.tail _ m)
      have capacity : (ds ++ [elem x]).length + (y :: ys).length ≤ cap := by
        rw [List.length_append, Nat.add_right_comm]
        exact space
      rw [renew, List.cons_append]
      refine pass (Nat.ne_of_lt following) room member ?_
      have s := ih tail later take capacity
      rw [List.append_assoc] at s
      exact s next

end TreeFlow.Repack

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs : List Arm} {i : Nat} {ds : List Data}
  {out : Data}

theorem repack (valid : p.Valid) (h : Compact p.c xs) (out : List Arm) :
    Rebuild p xs out := by
  let first := (before p).map elem
  let next := first ++ (adjust p xs).map elem
  have committed : next ++ (after p).map elem = (children p xs).map elem := by
    rw [children, List.map_append, List.map_append]
  have capacity : next.length + slots p = room p xs := by
    have eq := congrArg List.length committed
    rw [List.length_append, List.length_map, List.length_map, count valid] at eq
    unfold after at eq
    rw [keepCount] at eq
    exact eq
  have upto : first.length + xs.length ≤ room p xs := by
    have ok : next.length ≤ room p xs := capacity ▸ Nat.le_add_right _ _
    unfold next at ok
    rw [List.length_append, List.length_map, List.length_map, adjusted] at ok
    unfold first
    rw [List.length_map]
    exact ok
  have startSpace := Nat.le_trans (Nat.le_add_right _ _) upto
  unfold first before at startSpace
  rw [List.length_map, keepCount] at startSpace
  have whole := finish (p := p) (xs := xs) (count valid xs) out
  rw [← committed] at whole
  have tail := finalPart (p := p) (xs := xs) (ds := next)
    (close valid) (Nat.le_of_eq capacity) whole
  refine start valid h (initial (ds := []) (Nat.zero_add _) (by
    change 0 + p.i ≤ _
    rw [Nat.zero_add]
    exact startSpace) (toMiddle ?_))
  exact graft h.2 h.1.known rfl (Nat.zero_le _) upto (toRight valid tail)

theorem law (pages : PageLog.Law) (level : Level.Law) : Law := by
  intro p d s live
  have valid := Repair.valid pages live
  refine ⟨valid, fun i _ => preservedCall p i, ?_⟩
  intro xs h nodes
  let ⟨safe, many⟩ := formed valid h
  refine ⟨safe, many, count valid _, ?_⟩
  intro gs grants result
  let ⟨support, free, base, _⟩ := live
  have ok := progress level p.c d s _ gs support free base safe many grants
  exact ⟨repack valid h result, ok, ok.2.2.1, small level gs safe many⟩

end TreeFlow.Repack
