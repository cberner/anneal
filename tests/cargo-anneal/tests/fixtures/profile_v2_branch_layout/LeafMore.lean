-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafOutputSpec
import TailSum
import SpliceLeaves

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all tail : List Entry} {front : List (List Entry)}
  {i j k : Nat} {out : Data} {rest : List Event} {ds rs : List Data}
  {sep : Separator} {tailSlot : Data}

def buildLoop (c : Config) (all : List Entry) (rs : List Data)
    (tailSlot : Data) (ds : List Data) (k : Nat) (out : Data) :=
  Run body_117 out 37 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector rs),
     (13, tailSlot), (74, .vector ds), (80, .range k rs.length)])

theorem startLoop (next : buildLoop c all (ranges 0 front)
    (balancedRange front.flatten.length tail) [] 0 out rest) :
    plannedLeaves c all front tail out rest := by
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80] ?_))))
  exact next

theorem noTail (stop : rs.length ≤ k) :
    buildLoop c all rs absent ds k (success (.vector ds)) [] := by
  exact .stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.done rfl rfl))))))

theorem balanceEnd {p q : Page} (stop : rs.length ≤ k)
    (room : ds.length < 2 ^ 63) (more : ds.length + 1 < 2 ^ 63)
    (low : 0 < i + tail.length) :
    let j := Rebuild.cut tail
    let key := sep (lastOf (tail.take j)).1 (firstOf (tail.drop j)).1
    let vs := ds ++ [stamped (p, key), stamped (q, (lastOf tail).1)]
    buildLoop c all rs (present (.range i (i + tail.length))) ds k
      (success (.vector vs)) (splitEvents c all tail i p q sep) := by
  intro j key vs
  have yes := Nat.not_lt_of_ge low
  have second : (ds ++ [stamped (p, key)]).length < 2 ^ 63 := by
    rw [List.length_append]
    exact more
  refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
    (.jump rfl (.jump rfl (.jump rfl (.call rfl (.check rfl room
    (.call rfl (.check rfl yes (.call rfl (.call rfl (.check rfl second
    (.jump rfl (.jump rfl (.jump rfl ?_))))))))))))))))))
  refine .done rfl ?_
  exact congrArg (fun l => success (.vector l))
    (List.append_assoc ds [stamped (p, key)] [stamped (q, (lastOf tail).1)])

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs : List Entry} {i j k : Nat} {out : Data}
  {rest : List Event} {ds rs : List Data} {tailSlot : Data} {p : Page}
  {x : Entry}

def look (c : Config) (all : List Entry) (rs : List Data)
    (tailSlot : Data) (ds : List Data) (k : Nat) (p : Page) (x : Entry) (out : Data) :=
  Run body_117 out 53 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector rs),
     (13, tailSlot), (74, .vector ds), (80, .range (k + 1) rs.length),
     (87, .word k), (93, writable p), (109, .bytes x.1), (117, .word (k + 1)),
     (120, .word rs.length)])

def publish (c : Config) (all : List Entry) (rs : List Data)
    (tailSlot : Data) (ds : List Data) (k : Nat) (p : Page) (cow out : Data) :=
  Run body_117 out 65 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector rs),
     (13, tailSlot), (74, .vector ds), (80, .range (k + 1) rs.length),
     (93, writable p), (131, cow)])

theorem place (take : k < rs.length) (get : rs[k]? = some (.range i (i + xs.length)))
    (low : 0 < i + xs.length) (more : k + 1 < 2 ^ 64)
    (next : look c all rs tailSlot ds k p (lastOf xs) out rest) :
    buildLoop c all rs tailSlot ds k out (placed c all xs i p ++ rest) := by
  have yes := Nat.not_lt_of_ge low
  have room := Nat.not_le_of_lt more
  refine .more rfl take (.jump rfl (.index rfl get (.jump rfl (.jump rfl
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.check rfl yes
    (.call rfl (.check rfl room (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80, 87, 93, 109, 117, 120] ?_)))))))))))))
  exact next

theorem push {key : Bytes} (room : ds.length < 2 ^ 63)
    (next : buildLoop c all rs tailSlot (ds ++ [stamped (p, key)]) (k + 1) out rest) :
    publish c all rs tailSlot ds k p (.bytes key) out (Rebuild.built p :: rest) := by
  refine .call rfl (.jump rfl (.check rfl room (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80] ?_))))
  exact next

theorem lastRange (stop : ¬ k + 1 < rs.length) (room : ds.length < 2 ^ 63)
    (next : buildLoop c all rs absent (ds ++ [stamped (p, x.1)]) (k + 1) out rest) :
    look c all rs absent ds k p x out (Rebuild.built p :: rest) := by
  refine .no rfl stop (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
    (.jump rfl (.check rfl room (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80] ?_)))))))))
  exact next

theorem subsequent {y : Entry} {key : Bytes}
    (take : k + 1 < rs.length) (more : k + 1 < 2 ^ 64)
    (get : rs[k + 1]? = some (.range i j))
    (next : publish c all rs tailSlot ds k p (.bytes key) out rest) :
    look c all rs tailSlot ds k p x out
      (fetch all i y :: LeafCall.separator x.1 y.1 key :: rest) := by
  have room := Nat.not_le_of_lt more
  refine .yes rfl take (.check rfl room (.index rfl get (.jump rfl (.jump rfl
    (.call rfl (.call rfl (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80, 93, 131] ?_))))))))
  exact next

theorem rebalanced {y : Entry} {key : Bytes} (stop : ¬k + 1 < rs.length)
    (next : publish c all rs (present (.range i j)) ds k p (.bytes key) out rest) :
    look c all rs (present (.range i j)) ds k p x out
      (fetch all i y :: LeafCall.separator x.1 y.1 key :: rest) := by
  refine .no rfl stop (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
    (.jump rfl (.trim [1, 3, 4, 5, 7, 8, 13, 74, 80, 93, 131] ?_)))))))
  exact next

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs tail : List Entry} {groups : List (List Entry)}
  {i j k : Nat} {ds rs : List Data} {sep : Separator} {gs : Supply}

def Sized (groups : List (List Entry)) :=
  ∀ xs, xs ∈ groups → xs ≠ [] ∧ xs.length ≤ 65535

theorem flatTail (xs : List Entry) : (divided xs).flatten = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change _ ++ (_ ++ []) = _
    rw [List.append_nil, List.take_append_drop]

theorem keyEnd {a b : List Entry} (ne : b ≠ []) :
    lastOf (a ++ b) = lastOf b := by
  unfold lastOf
  rw [List.getLast?_append, List.getLast?_eq_some_getLast ne]
  rfl

theorem splitBound (sep : Separator) (x : Entry) (ne : xs ≠ []) :
    bound sep x xs = sep x.1 (firstOf xs).1 := by
  cases xs with
  | nil => exact False.elim (ne rfl)
  | cons => rfl

theorem finishLoop (stop : rs.length ≤ k)
    (room : ds.length + (divided tail).length < 2 ^ 63)
    (sized : Sized (divided tail)) :
    buildLoop c all rs (balancedRange i tail) ds k
      (success (.vector (ds ++ (stamps sep gs k (divided tail)).map stamped)))
      (makeLeaves c all tail gs sep k i []) := by
  cases tail with
  | nil =>
    change buildLoop _ _ _ absent _ _ (success (.vector (ds ++ []))) []
    rw [List.append_nil]
    exact noTail stop
  | cons x xs =>
    let tail := x :: xs
    let j := Rebuild.cut tail
    let a := tail.take j
    let b := tail.drop j
    have ne : b ≠ [] := (sized b (.tail _ (.head _))).1
    have last : lastOf b = lastOf tail :=
      (keyEnd (a := a) ne).symm.trans (congrArg lastOf (List.take_append_drop j tail))
    have one : ds.length + 1 < 2 ^ 63 := Nat.lt_trans (Nat.lt_succ_self _) room
    have low : 0 < i + tail.length :=
      Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)
    have key : bound sep (lastOf a) [b].flatten = sep (lastOf a).1 (firstOf b).1 := by
      rw [List.flatten_cons, List.flatten_nil, List.append_nil, splitBound sep _ ne]
    change buildLoop _ _ _ (present (.range i (i + tail.length))) _ _
      (success (.vector (ds ++ (stamps sep gs k [a,b]).map stamped)))
      (splitEvents c all tail i (gs k).p (gs (k+1)).p sep)
    rw [stamps, stamps, stamps, key, last]
    exact balanceEnd stop (Nat.lt_trans (Nat.lt_succ_self _) one) one low

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs ys tail : List Entry} {groups : List (List Entry)}
  {i k : Nat} {out : Data} {rest : List Event} {ds rs : List Data}
  {sep : Separator} {gs : Supply}

theorem current {α} {xs : List α} {x : α} {ys : List α}
    (span : xs.drop k = x :: ys) :
    k < xs.length ∧ xs[k]? = some x ∧ xs.drop (k + 1) = ys := by
  have get : xs[k]? = some x := by rw [← List.head?_drop, span]; rfl
  refine ⟨(List.getElem?_eq_some_iff.mp get).1, get, ?_⟩
  rw [← List.drop_drop, span]
  rfl

theorem nextTag {p : Page} {x : Entry}
    (span : rs.drop (k + 1) = ranges i groups) (more : k + 1 < 2 ^ 64)
    (room : ds.length < 2 ^ 63) (sized : Sized groups)
    (next : buildLoop c all rs (balancedRange (i + groups.flatten.length) tail)
      (ds ++ [stamped (p, bound sep x (groups.flatten ++ tail))]) (k + 1) out rest) :
    look c all rs (balancedRange (i + groups.flatten.length) tail) ds k p x out
      (tagEvents sep all i x (groups.flatten ++ tail) ++ Rebuild.built p :: rest) := by
  cases groups with
  | nil =>
    have stop := Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp span)
    cases tail with
    | nil => exact lastRange stop room next
    | cons y ys => exact rebalanced (y := y) stop (push room next)
  | cons b groups =>
    cases b with
    | nil => exact False.elim ((sized [] (.head _)).1 rfl)
    | cons y ys =>
      rw [ranges] at span
      have pos := current span
      exact subsequent (y := y) pos.1 more pos.2.1 (push room next)

theorem stampedCount (gs : Supply) (sep : Separator) (k : Nat) (plan : List (List Entry)) :
    (stamps sep gs k plan).length = plan.length := by
  induction plan generalizing k with
  | nil => rfl
  | cons x xs ih => rw [stamps, List.length_cons, ih, List.length_cons]

theorem countLimit {α} (l : List (List α)) (populated : ∀ a, a ∈ l → a ≠ []) :
    l.length ≤ l.flatten.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.length_cons, List.flatten_cons, List.length_append, Nat.add_comm]
    exact Nat.add_le_add (List.length_pos_iff.mpr (populated a (.head _)))
      (ih (fun _ m => populated _ (.tail _ m)))

theorem restSized (h : Sized (groups ++ divided tail)) : Sized groups :=
  fun _ m => h _ (List.mem_append.mpr (.inl m))

end TreeFlow.Packing
