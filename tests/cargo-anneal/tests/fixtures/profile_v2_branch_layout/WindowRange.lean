-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowRebuild
import RepackAdjust
import WindowRangeSpec
import BuilderLimit

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {c : Config} {n i lo hi count : Nat} {rest : List Event}
  {rs : List Splice.Child} {ds : List Data} {out : Data}

def collecting (w : Work) (z : Band) (rs : List Splice.Child)
    (ds : List Data) (i : Nat) :=
  Run body_12 (success unit) 64 (Dispatch.pack
    [(1, helper w.c), (2, Driver.path w.savedPath), (5, .word w.removed),
     (11, .word w.count), (14, .word w.above.length), (18, w.p.a.old),
     (22, num w.p.parent), (114, .buffer z.width ds),
     (3, .range z.lo z.hi), (27, w.p.a.rd), (31, .word w.p.n),
     (103, .vector (rs.map Packing.stamped)), (122, .range i z.hi)])

def checkCount (w : Work) (z : Band) (rs : List Splice.Child) (n : Nat) :=
  Run body_12 (success unit) 74 (Dispatch.pack
    (idle w (z.ids w.p) z.width ++
      [(3, .range z.lo z.hi), (27, w.p.a.rd), (31, .word w.p.n),
       (103, .vector (rs.map Packing.stamped)),
       (145, .fields [.word n, .test (2^64 ≤ n)])]))

theorem zeroOrMore (h : w.Inputs d s) (valid : w.p.Valid)
    (range : z.Inside w.p) (small : z.total w.p rs < 2^64)
    (zero : z.total w.p rs = 0 → out = gone)
    (tag : Driver.Returned out) :
    checkCount w z rs (z.total w.p rs)
      (z.rebuild w.p rs out ++ w.tail (z.ids w.p) out) := by
  unfold Band.rebuild
  by_cases test : z.total w.p rs = 0
  · rw [ite_eq_left test, zero test]
    refine .yes rfl test (.jump rfl (.trim [1, 2, 5, 11, 14, 18, 22, 114, 146] ?_))
    exact saved h ⟨1, [], rfl⟩
  · rw [ite_eq_right test, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc]
    refine .no rfl test (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 137, 149, 154, 159] ?_)))))
    exact front h valid range small tag

theorem counted (range : z.Inside w.p) (small : z.total w.p rs < 2^64)
    (next : checkCount w z rs (z.total w.p rs) rest) :
    collecting w z rs ((z.ids w.p).map num) z.hi rest := by
  have stop := Nat.le_refl z.hi
  have ok := Nat.not_lt_of_ge (Nat.le_trans (Nat.sub_le z.hi z.lo) range.2)
  have eq : w.p.n - z.width + (rs.map Packing.stamped).length =
      z.total w.p rs := by rw [List.length_map]; rfl
  have space := Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) small)
  refine .stop rfl stop (.jump rfl (.jump rfl (.check rfl ok (.jump rfl
    (.check rfl space
    (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 145] ?_))))))
  rw [← eq] at next
  exact next

theorem collect (len : i+n = z.hi) (space : ds.length+n ≤ z.width)
    (next : collecting w z rs (ds ++ (pages w.p i n).map num) z.hi rest) :
    collecting w z rs ds i (readsAt w.p i n ++ rest) := by
  induction n generalizing i ds with
  | zero =>
    have eq : i = z.hi := len
    rw [pages, List.map_nil, List.append_nil] at next
    rw [eq]; exact next
  | succ n ih =>
    have left : i+1+n = z.hi := by rw [Nat.add_right_comm]; exact len
    have more := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq left)
    have room : ds.length < z.width :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) space
    have fits : (ds ++ [num (w.p.number i)]).length + n ≤ z.width := by
      rw [List.length_append, Nat.add_right_comm]; exact space
    refine .more rfl more (.jump rfl (.call rfl (.jump rfl (.check rfl room
      (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 122] ?_))))))
    rw [pages, List.map_cons] at next
    have cont := ih left fits
    rw [List.append_assoc] at cont
    exact cont next

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {c : Config} {n lo hi count : Nat} {rs : List Splice.Child} {out : Data}

def regs (w : Work) :=
  [(1, helper w.c), (2, Driver.path w.savedPath), (5, Data.word w.removed),
   (11, .word w.count), (14, .word w.above.length), (18, w.p.a.old),
   (22, num w.p.parent), (27, w.p.a.rd), (31, .word w.p.n)]

def current (w : Work) (z : Band) :=
  regs w ++ [(3, Data.range z.lo z.hi), (4, Packing.buffer z.rows)]

def execute (w : Work) (z : Band) :=
  Run body_12 (success unit) 55 (Dispatch.pack (current w z))

theorem replacement (h : w.Inputs d s) (valid : w.p.Valid)
    (range : z.Inside w.p) (small : z.total w.p rs < 2^64)
    (zero : z.total w.p rs = 0 → out = gone)
    (tag : Driver.Returned out) :
    execute w z
      (.call Site.replacement (Packing.replacementArgs w.c z.rows)
        (Packing.reply rs) ::
          (z.remove w.p ++ (z.rebuild w.p rs out ++ w.tail (z.ids w.p) out))) := by
  have len : z.lo + z.width = z.hi := Nat.add_sub_of_le (Nat.le_of_lt range.1)
  have space : ([] : List Data).length + z.width ≤ z.width :=
    Nat.le_of_eq (Nat.zero_add _)
  refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl
    (.trim [1, 2, 5, 11, 14, 18, 22, 114, 3, 27, 31, 103, 122] ?_))))))))
  exact collect len space (counted range small (zeroOrMore h valid range small
    zero tag))

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {c : Config} {n i hi count : Nat}
  {rest : List Event}

def testLarge (w : Work) (i : Nat) :=
  Run body_12 (success unit) 40 (Dispatch.pack (current w w.initial ++
    [(51, .word i), (73, view w.c (w.page i)), (79, .test (w.large i))]))

def checkPeer (w : Work) (i : Nat) :=
  Run body_12 (success unit) 25 (Dispatch.pack (current w w.initial ++
    [(51, .word i)]))

theorem absorb (valid : w.p.Valid) (choice : i = w.hi ∨ 0 < w.p.i)
    (ok : i < w.p.n) (small : ¬w.large i)
    (next : execute w (w.extend i) rest) :
    testLarge w i (w.join i :: rest) := by
  unfold Work.join Work.extend at *
  by_cases atBack : i = w.hi
  · have safe := Nat.not_le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans ok (Repack.smallCount valid)) (by decide : 65536 < 2^64))
    rw [atBack] at safe
    rw [ite_eq_left atBack] at next ⊢
    refine .no rfl small (.call rfl (.yes rfl atBack (.check rfl safe (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_))))))))
    exact next
  · have safe := Nat.not_lt_of_ge (choice.resolve_left atBack)
    rw [ite_eq_right atBack] at next ⊢
    refine .no rfl small (.call rfl (.no rfl atBack (.check rfl safe (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_))))))))
    exact next

theorem visit (ok : i < w.p.n) (next : testLarge w i rest) :
    checkPeer w i (w.visits i ++ rest) := by
  refine .yes rfl ok (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4, 51, 73, 79] ?_))))))))))))
  exact next

theorem observe (valid : w.p.Valid) (choice : i = w.hi ∨ 0 < w.p.i)
    (next : execute w (w.observe i).2 rest) :
    checkPeer w i ((w.observe i).1 ++ rest) := by
  unfold Work.observe at *
  by_cases ok : i < w.p.n
  · rw [ite_eq_left ok] at next ⊢
    by_cases big : LeafEdit.count (w.page i) = 1 ∧
        w.c.pageSize ≤ LeafEdit.total w.c (w.page i)
    · rw [ite_eq_left big] at next ⊢
      apply visit ok
      refine .yes rfl big (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_))))
      exact next
    · rw [ite_eq_right big] at next ⊢
      change checkPeer _ _ ((w.visits i ++ [w.join i]) ++ rest)
      rw [List.append_assoc]
      exact visit ok (absorb valid choice ok big next)
  · rw [ite_eq_right ok] at next ⊢
    refine .no rfl ok (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_)))
    exact next

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {i hi : Nat} {rest : List Event}

def deciding (w : Work) :=
  Run body_12 (success unit) 21 (Dispatch.pack (current w w.initial))

def question (w : Work) :=
  Run body_12 (success unit) 13 (Dispatch.pack (current w w.initial ++
    [(40, .word w.rows.length)]))

theorem decideSide (valid : w.p.Valid)
    (next : execute w (w.observe (if w.p.i = 0 then w.hi else w.p.i-1)).2 rest) :
    deciding w
      ((w.observe (if w.p.i = 0 then w.hi else w.p.i-1)).1 ++ rest) := by
  by_cases first : w.p.i = 0
  · rw [ite_eq_left first] at next ⊢
    refine .yes rfl first (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4, 51] ?_))
    exact observe valid (.inl rfl) next
  · rw [ite_eq_right first] at next ⊢
    have pos := Nat.pos_of_ne_zero first
    have sub := Nat.not_lt_of_ge pos
    refine .no rfl first (.check rfl sub (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4, 51] ?_)))
    exact observe valid (.inr pos) next

theorem select (valid : w.p.Valid) (next : execute w w.selected rest) :
    question w (w.choose.1 ++ rest) := by
  unfold Work.selected at next
  unfold Work.choose at *
  by_cases ne : 0 < w.rows.length
  · rw [ite_eq_left ne] at next ⊢
    by_cases low : leafSize w.c w.rows < Nat.div w.c.pageSize 3
    · rw [ite_eq_left low] at next ⊢
      change question w ((w.probe ++ _) ++ rest)
      rw [List.append_assoc]
      refine .yes rfl ne (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
        (.call rfl (.yes rfl low
        (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_))))))))
      exact decideSide valid next
    · rw [ite_eq_right low] at next ⊢
      refine .yes rfl ne (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
        (.call rfl (.no rfl low (.jump rfl (.jump rfl
        (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_))))))))))
      exact next
  · rw [ite_eq_right ne] at next ⊢
    refine .no rfl ne (.jump rfl (.jump rfl
      (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4] ?_)))
    exact next

theorem start (h : w.Inputs d s) (valid : w.p.Valid)
    (next : execute w w.selected rest) :
    Run body_12 (success unit) 0 w.args (w.opening ++ (w.choose.1 ++ rest)) := by
  have bound : ¬w.savedPath.length < 1 := Nat.not_lt_of_ge (Nat.succ_pos _)
  refine .yes rfl h.range.1 (.jump rfl (.call rfl (.check rfl bound (.call rfl
    (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl h.range.2
    (.call rfl
    (.trim [1, 2, 5, 11, 14, 18, 22, 27, 31, 3, 4, 40] ?_)))))))))))
  exact select valid next

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {c : Config} {n i j lo hi count : Nat}

theorem sources (h : w.Inputs d s) (pages : PageLog.Law) : Sources w := by
  intro i pos
  let ⟨old, image⟩ := h.originals i pos
  let ⟨support, free, base, _⟩ := h.valid
  have ok : leaf w.c s (w.p.number i) (w.old i) := base _ _ old
  let ⟨len, size, _⟩ := LeafEdit.positions ok image
  exact ⟨leafFields pages support free base old image, len, size⟩

theorem contentsAdd (w : Work) (i j n : Nat) :
    w.contents i (j+n) = w.contents i j ++ w.contents (i+j) n := by
  induction j generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add, Work.contents, ih, Work.contents,
      List.append_assoc, Nat.add_right_comm i 1, Nat.add_assoc i j]

theorem slice (range : z.Inside w.p) : (w.contents z.lo z.width).Sublist w.all := by
  have first : z.lo + z.width = z.hi := Nat.add_sub_of_le (Nat.le_of_lt range.1)
  have last : z.hi + (w.p.n - z.hi) = w.p.n := Nat.add_sub_of_le range.2
  unfold Work.all
  rw [← last, contentsAdd w 0, ← first, contentsAdd w 0 z.lo, Nat.zero_add z.lo]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem sourceSize (h : w.Inputs d s) (range : i+n ≤ w.p.n) :
    (w.contents i n).length ≤ 65535 * n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have endAt : i+1+n ≤ w.p.n := by rw [Nat.add_right_comm]; exact range
    have pos : i < w.p.n := Nat.le_trans (Nat.le_add_right _ _) endAt
    have leafOk : leaf w.c s (w.p.number i) (w.old i) :=
      h.valid.2.2.1 _ _ (h.originals i pos).1
    rw [Work.contents, List.length_append, Nat.mul_succ, Nat.add_comm _ 65535]
    exact Nat.add_le_add (Nat.le_of_lt_succ leafOk.2.1) (ih endAt)

theorem bounded (h : w.Inputs d s) (valid : w.p.Valid)
    (kept : Retained w z) : Bounded w z := by
  have sub := kept.2.1.trans (slice kept.1)
  have count := sourceSize (i := 0) (n := w.p.n) h (Nat.le_of_eq (Nat.zero_add _))
  have size : z.rows.length ≤ 2^32 := Nat.le_trans sub.length_le (Nat.le_trans
    count (Nat.le_trans (Nat.mul_le_mul_left _ (Repack.smallCount valid)) (by decide)))
  have input : ∀ x, x ∈ z.rows → StoredRow w.c x.1 x.2 := fun x m =>
    h.legal x (sub.subset m)
  have pairs : Pairs z.rows := fun x m => (input x m).2.2.2
  refine ⟨kept, size, Nat.lt_of_le_of_lt (BuilderLimit.leaf_le w.c pairs size)
    (by decide), ⟨Nat.lt_of_le_of_lt size (by decide), pairs, h.order.sublist sub,
    ?_, ?_⟩, fun x m => ⟨(input x m).1, (input x m).2.2.1⟩⟩
  · intro k m
    obtain ⟨x, mem, rfl⟩ := Level.origin m
    exact (input x mem).1
  · intro v m
    obtain ⟨x, mem, rfl⟩ := Level.origin m
    exact (input x mem).2.1

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {n i hi count : Nat}

theorem initial (h : w.Inputs d s) : Retained w w.initial :=
  ⟨h.range, h.sequence, h.amount⟩

theorem extendRight (h : w.Inputs d s) (room : w.hi < w.p.n) :
    Retained w (w.extend w.hi) := by
  have le := Nat.le_of_lt h.range.1
  unfold Work.extend
  rw [ite_eq_left rfl]
  refine ⟨⟨Nat.lt_succ_of_lt h.range.1, room⟩, ?_⟩
  change (w.rows ++ w.old w.hi).Sublist (w.contents w.p.i (w.hi+1-w.p.i)) ∧
    (w.rows ++ w.old w.hi).length + w.removed =
      (w.contents w.p.i (w.hi+1-w.p.i)).length
  rw [Nat.succ_sub le, contentsAdd w _ _ 1, Nat.add_sub_of_le le,
    Work.contents, Work.contents, List.append_nil, List.length_append,
    List.length_append, Nat.add_right_comm, h.amount]
  exact ⟨h.sequence.append (List.Sublist.refl _), rfl⟩

theorem extendLeft (h : w.Inputs d s) (pos : 0 < w.p.i) :
    Retained w (w.extend (w.p.i-1)) := by
  have lt := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h.range.1
  have eq : w.p.i - 1 + 1 = w.p.i := Nat.sub_add_cancel pos
  have len : w.hi - (w.p.i-1) = w.hi - w.p.i + 1 := by
    apply Nat.sub_eq_of_eq_add
    rw [Nat.add_assoc, Nat.add_comm 1, eq, Nat.sub_add_cancel (Nat.le_of_lt h.range.1)]
  unfold Work.extend
  rw [ite_eq_right (Nat.ne_of_lt lt)]
  refine ⟨⟨lt, h.range.2⟩, ?_⟩
  change (w.old (w.p.i-1) ++ w.rows).Sublist (w.contents (w.p.i-1) (w.hi-(w.p.i-1))) ∧
    (w.old (w.p.i-1) ++ w.rows).length + w.removed =
      (w.contents (w.p.i-1) (w.hi-(w.p.i-1))).length
  rw [len, Work.contents, eq, List.length_append, List.length_append, Nat.add_assoc,
    h.amount]
  exact ⟨(List.Sublist.refl _).append h.sequence, rfl⟩

theorem observed (h : w.Inputs d s) (give : i < w.p.n →
    Retained w (w.extend i)) : Retained w (w.observe i).2 := by
  unfold Work.observe
  by_cases ok : i < w.p.n
  · rw [ite_eq_left ok]
    by_cases big : LeafEdit.count (w.page i) = 1 ∧
        w.c.pageSize ≤ LeafEdit.total w.c (w.page i)
    · rw [ite_eq_left big]; exact initial h
    · rw [ite_eq_right big]; exact give ok
  · rw [ite_eq_right ok]; exact initial h

theorem selected (h : w.Inputs d s) : Retained w w.selected := by
  unfold Work.selected Work.choose
  by_cases ne : 0 < w.rows.length
  · rw [ite_eq_left ne]
    by_cases low : leafSize w.c w.rows < Nat.div w.c.pageSize 3
    · rw [ite_eq_left low]
      by_cases first : w.p.i = 0
      · rw [ite_eq_left first]; exact observed h (extendRight h)
      · rw [ite_eq_right first]
        exact observed h (fun _ => extendLeft h (Nat.pos_of_ne_zero first))
    · rw [ite_eq_right low]; exact initial h
  · rw [ite_eq_right ne]; exact initial h

end TreeFlow.Window
