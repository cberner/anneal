-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowBuildSpec
import LeafMore
import CursorLoop
import RepackOld

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {i cap count : Nat} {rest : List Event} {ps : List Page} {out : Data}
  {hs : List Driver.Hop}

def retireLoop (w : Work) (ps : List Page) (cap i : Nat) :=
  Run body_12 (success unit) 158 (Dispatch.pack
    [(1, helper w.c), (25, .buffer cap (ps.map num)),
      (325, .range i (ps.map num).length)])

theorem releaseAll {rem : List Page} (atEnd : (ps.map num).drop i = rem.map num) :
    retireLoop w ps cap i (rem.map (released w.c)) := by
  induction rem generalizing i with
  | nil =>
    have stop := List.drop_eq_nil_iff.mp atEnd
    exact .stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))
  | cons q rem ih =>
    rw [List.map_cons] at atEnd
    obtain ⟨take, get, next⟩ := Packing.current atEnd
    refine .more rfl take (.jump rfl (.index rfl get (.call rfl (.jump rfl
      (.trim [1, 25, 325] ?_)))))
    exact ih next

def climb (w : Work) (ps : List Page) (cap i : Nat) (out : Data) :=
  Run body_12 (success unit) 136 (Dispatch.pack
    [(1, helper w.c), (2, Driver.path w.savedPath), (5, .word w.removed),
      (11, .word w.count), (14, .word w.above.length),
      (22, num w.p.parent), (24, out), (25, .buffer cap (ps.map num)),
      (272, .range i w.above.length)])

theorem endPath (bound : w.removed ≤ w.count) (stop : w.above.length ≤ i)
    (tag : Driver.Returned out) :
    climb w ps cap i out (Driver.finish w.c out (w.count - w.removed) ::
      w.p.close :: ps.map (released w.c)) := by
  obtain ⟨_, _, rfl⟩ := tag
  refine .stop rfl stop (.jump rfl (.check rfl bound (.jump rfl (.call rfl
    (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 25, 325] ?_)))))))))))
  exact releaseAll (ps := ps) (cap := cap) (i := 0) rfl

theorem rise (small : w.above.length < 2^64) (bound : w.removed ≤ w.count)
    (tags : ∀ h, h ∈ hs → Driver.Returned h.after)
    (len : i + hs.length = w.above.length) (tag : Driver.Returned out) :
    climb w ps cap i out (unwind w hs i out ++
      Driver.finish w.c (Driver.top hs out) (w.count - w.removed) ::
        w.p.close :: ps.map (released w.c)) := by
  induction hs generalizing i out with
  | nil => exact endPath bound (Nat.le_of_eq len.symm) tag
  | cons h t ih =>
    have next : i + 1 + t.length = w.above.length := by
      rw [Nat.add_right_comm]; exact len
    have more : i < w.above.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    have grow := Nat.not_le_of_lt (Nat.lt_of_le_of_lt more small)
    have sub := Nat.not_lt_of_ge more
    have rest := ih (fun y m => tags y (.tail _ m)) next (tags h (.head _))
    obtain ⟨_, _, rfl⟩ := tag
    refine .more rfl more (.jump rfl (.check rfl grow (.check rfl sub (.call rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 22, 24, 25, 272] ?_))))))))))
    exact rest

def collected (w : Work) (ps : List Page) (cap : Nat) (out : Data) :=
  Run body_12 (success unit) 132 (Dispatch.pack
    [(1, helper w.c), (2, Driver.path w.savedPath), (5, .word w.removed),
     (11, .word w.count), (14, .word w.above.length), (18, w.p.a.old),
     (22, num w.p.parent), (114, .buffer cap (ps.map num)), (146, out)])

theorem saved (h : w.Inputs d s) (tag : Driver.Returned out) :
    collected w ps cap out (w.tail ps out) := by
  have small : w.above.length < 2^64 :=
    Nat.lt_trans (Nat.lt_succ_self _) h.path
  have safe : w.removed ≤ w.count := Nat.le_trans
    (Nat.le_add_left _ w.rows.length) (Nat.le_trans (Nat.le_of_eq h.amount) h.bound)
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 5, 11, 14, 22, 24, 25, 272] ?_))))
  exact rise (ps := ps) (cap := cap) (i := 0) small safe h.tags (Nat.zero_add _) tag

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {c : Config} {n i j lo hi cap count : Nat} {rs : List Splice.Child}
  {ps : List Page} {out : Data}

def idle (w : Work) (ps : List Page) (cap : Nat) :=
  [(1, helper w.c), (2, Driver.path w.savedPath), (5, .word w.removed),
   (11, .word w.count), (14, .word w.above.length), (18, w.p.a.old),
   (22, num w.p.parent), (114, Data.buffer cap (ps.map num))]

def working (w : Work) (z : Band) (rs : List Splice.Child) :=
  idle w (z.ids w.p) z.width ++
    [(3, .range z.lo z.hi), (27, w.p.a.rd), (31, .word w.p.n),
     (103, .vector (rs.map Packing.stamped)), (137, .word (z.total w.p rs)),
     (149, branchBuilder)]

def copying (front : Bool) (w : Work) (z : Band) (rs : List Splice.Child)
    (i j : Nat) :=
  let it := if front then (159, Data.range i z.lo) else (223, .range i w.p.n)
  Run body_12 (success unit) (if front then 80 else 110)
    (Dispatch.pack (working w z rs ++ [(154, .word j), it]))

def adding (w : Work) (z : Band) (rs : List Splice.Child) (i j : Nat) :=
  Run body_12 (success unit) 98 (Dispatch.pack (working w z rs ++
    [(154, .word j), (195, .range i (rs.map Packing.stamped).length)]))

def ready (w : Work) (z : Band) :=
  Run body_12 (success unit) 113
    (Dispatch.pack (idle w (z.ids w.p) z.width ++ [(149, branchBuilder)]))

theorem finish (h : w.Inputs d s) (tag : Driver.Returned out) :
    ready w z (w.p.finalize out ++ w.tail (z.ids w.p) out) := by
  obtain ⟨i, args, rfl⟩ := tag
  refine .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 5, 11, 14, 18, 22, 114, 146] ?_))))))
  exact saved (ps := z.ids w.p) (cap := z.width) h ⟨i, args, rfl⟩

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {n i j lo : Nat} {rest : List Event}
  {rs : List Splice.Child}

def stopAt (front : Bool) (w : Work) (z : Band) :=
  if front then z.lo else w.p.n

theorem copyStep {front : Bool} (valid : w.p.Valid)
    (more : i < stopAt front w z)
    (inc : ¬2^64 ≤ j+1)
    (known : j+1 < z.total w.p rs → i+1 < w.p.n)
    (next : copying front w z rs (i+1) (j+1) rest) :
    copying front w z rs i j (w.p.readNode i ++
      Repack.asks w.p i :: pushChild (w.p.node i) ::
        (keyCall Site.pushSlice j (z.total w.p rs) (Repack.original w.p i).key ++
          rest)) := by
  unfold keyCall Repack.asks
  by_cases test : j+1 < z.total w.p rs
  · rw [ite_eq_left test, Repack.defined valid (known test)]
    cases front with
    | false =>
      refine .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.call rfl (.call rfl (.check rfl inc (.yes rfl test (.jump rfl
        (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 223] ?_))))))))))))))
      exact next
    | true =>
      refine .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.call rfl (.call rfl (.check rfl inc (.yes rfl test (.jump rfl
        (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 159] ?_))))))))))))))
      exact next
  · rw [ite_eq_right test]
    cases front with
    | false =>
      refine .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.call rfl (.call rfl (.check rfl inc (.no rfl test (.jump rfl
        (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 223] ?_))))))))))))
      exact next
    | true =>
      refine .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.call rfl (.call rfl (.check rfl inc (.no rfl test (.jump rfl
        (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 159] ?_))))))))))))
      exact next

theorem copyMany {front : Bool} (valid : w.p.Valid)
    (endAt : i+n = stopAt front w z)
    (small : z.total w.p rs < 2^64) (room : j+n ≤ z.total w.p rs)
    (last : stopAt front w z < w.p.n ∨
      (stopAt front w z = w.p.n ∧ j+n = z.total w.p rs))
    (next : copying front w z rs (stopAt front w z) (j+n) rest) :
    copying front w z rs i j (oldPush w.p (z.total w.p rs) i j n ++ rest) := by
  induction n generalizing i j with
  | zero =>
    change i = _ at endAt
    subst i
    exact next
  | succ n ih =>
    have left : i+1+n = stopAt front w z := by
      rw [Nat.add_right_comm]; exact endAt
    have right : j+1+n = j+(n+1) := Nat.add_right_comm _ _ _
    have more := Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq left)
    have inRange := Nat.le_trans (Nat.le_add_right (j+1) n)
      (Nat.le_trans (Nat.le_of_eq right) room)
    have inc := Nat.not_le_of_lt (Nat.lt_of_le_of_lt inRange small)
    have known : j+1 < z.total w.p rs → i+1 < w.p.n := by
      intro another
      cases last with
      | inl short => exact Nat.lt_of_le_of_lt more short
      | inr full =>
        rw [← full.1, ← left]
        cases n with
        | zero => exact False.elim ((Nat.ne_of_lt another) full.2)
        | succ n => exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    rw [oldPush, List.append_assoc, List.cons_append, List.cons_append,
      List.append_assoc]
    refine copyStep valid more inc known ?_
    apply ih left
    · rw [right]; exact room
    · rw [right]; exact last
    · rw [right]; exact next

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {i j hi : Nat} {rest : List Event}
  {rs : List Splice.Child}

theorem appendOne {x : Splice.Child}
    (more : i < (rs.map Packing.stamped).length)
    (get : (rs.map Packing.stamped)[i]? = some (Packing.stamped x))
    (inc : ¬2^64 ≤ j+1)
    (next : adding w z rs (i+1) (j+1) rest) :
    adding w z rs i j (pushChild (x.1, stale) ::
      (keyCall Site.pushBorrowed j (z.total w.p rs) x.2 ++ rest)) := by
  unfold keyCall
  by_cases test : j+1 < z.total w.p rs
  · rw [ite_eq_left test]
    refine .more rfl more (.jump rfl (.index rfl get (.call rfl (.check rfl inc
      (.yes rfl test (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 195] ?_)))))))))
    exact next
  · rw [ite_eq_right test]
    refine .more rfl more (.jump rfl (.index rfl get (.call rfl (.check rfl inc
      (.no rfl test (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 195] ?_))))))))
    exact next

theorem appendAll {items : List Splice.Child}
    (small : z.total w.p rs < 2^64)
    (span : (rs.map Packing.stamped).drop i = items.map Packing.stamped)
    (room : j + items.length ≤ z.total w.p rs)
    (next : copying false w z rs z.hi (j + items.length) rest) :
    adding w z rs i j (fresh (z.total w.p rs) j items ++ rest) := by
  induction items generalizing i j with
  | nil =>
    have stop := List.drop_eq_nil_iff.mp span
    refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 223] ?_))))
    exact next
  | cons x items ih =>
    rw [List.map_cons] at span
    obtain ⟨more, get, after⟩ := Packing.current span
    have right : j+1+items.length = j+(x::items).length :=
      Nat.add_right_comm _ _ _
    have inside := Nat.le_trans (Nat.le_of_eq right) room
    have ok := Nat.le_trans (Nat.le_add_right _ _) inside
    rw [fresh, List.cons_append, List.append_assoc]
    refine appendOne more get (Nat.not_le_of_lt (Nat.lt_of_le_of_lt ok small))
      (ih after inside ?_)
    rw [right]; exact next

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {n i lo hi : Nat} {rs : List Splice.Child} {out : Data}

theorem sum (range : z.Inside p) (rs : List Splice.Child) :
    z.lo + rs.length + z.remaining p = z.total p rs := by
  unfold Band.total Band.width Band.remaining
  rw [Nat.add_right_comm, Nat.add_comm z.lo]
  have eq := Nat.sub_add_cancel range.2
  have inner := Nat.sub_add_cancel (Nat.le_of_lt range.1)
  have left : p.n - z.hi + z.lo + (z.hi - z.lo) = p.n := by
    rw [Nat.add_assoc, Nat.add_comm z.lo, inner, eq]
  rw [Nat.sub_eq_of_eq_add left.symm]

theorem back (h : w.Inputs d s) (valid : w.p.Valid)
    (range : z.Inside w.p) (small : z.total w.p rs < 2^64)
    (tag : Driver.Returned out) :
    copying false w z rs z.hi (z.lo + rs.length)
      (oldPush w.p (z.total w.p rs) z.hi (z.lo + rs.length) (z.remaining w.p) ++
        (w.p.finalize out ++ w.tail (z.ids w.p) out)) := by
  have eq := sum range rs
  have last : z.hi + z.remaining w.p = stopAt false w z :=
    Nat.add_sub_of_le range.2
  refine copyMany valid last small (Nat.le_of_eq eq) (.inr ⟨rfl, eq⟩) ?_
  have stop : w.p.n ≤ w.p.n := Nat.le_refl _
  refine .stop rfl stop (.jump rfl (.trim [1, 2, 5, 11, 14, 18, 22, 114, 149] ?_))
  exact finish h tag

theorem front (h : w.Inputs d s) (valid : w.p.Valid)
    (range : z.Inside w.p) (small : z.total w.p rs < 2^64)
    (tag : Driver.Returned out) :
    copying true w z rs 0 0
      (oldPush w.p (z.total w.p rs) 0 0 z.lo ++
        (fresh (z.total w.p rs) z.lo rs ++
          (oldPush w.p (z.total w.p rs) z.hi (z.lo + rs.length) (z.remaining w.p) ++
            (w.p.finalize out ++ w.tail (z.ids w.p) out)))) := by
  have room := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (sum range rs))
  have stop : z.lo ≤ z.lo := Nat.le_refl _
  have last : 0 + z.lo = stopAt true w z := Nat.zero_add _
  have early : z.lo < w.p.n := Nat.lt_of_lt_of_le range.1 range.2
  refine copyMany valid last small ?_ (.inl early) ?_
  · rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_add_right _ _) room
  rw [Nat.zero_add]
  refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 195] ?_)))))
  exact appendAll (i := 0) small rfl room (back h valid range small tag)

end TreeFlow.Window
