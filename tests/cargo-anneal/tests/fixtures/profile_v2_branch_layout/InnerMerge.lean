-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InnerSpec
import Init.Data.List.Lemmas
import NeighborWalk
import FlowIndex
import JoinedFit

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Pair} {x : Child} {b : Parts} {out : Data} {es : List Event}

theorem startOne (ok : a.p.Adjacent) (rest : (a.start x).loop out 0 es) :
    (a.start x).run out (a.inputs (a.start x) ++ es) := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Run body_0 (success out) 194 (Dispatch.pack
      (a.p.initial ++ [(378, num x.1), (379, .word x.2.toNat),
        (380, .word j)]))
      ([a.p.a.child a.p.neighbor (a.start x).q, (a.start x).request,
        Event.call Site.keyWidth [] (width a.p.c.keyWidth), a.peer.openPage, a.p.a.count,
        a.p.a.count] ++ es) := by
    cases eq
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.call rfl (.yes rfl bound (.call rfl (.jump rfl
      (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))))))))
  refine .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36] ?_))))))))
  change Run _ _ 20 (Dispatch.pack
    ([(1, helper a.p.c), (2, a.p.a.old), (3, .word a.p.i),
      (4, (a.start x).job.input), (5, num a.p.parent),
      (32, a.p.a.rd), (36, branchBuilder)])) _
  by_cases first : a.p.i = 0
  · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    refine .yes rfl first (.jump rfl (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380] ?_))
    exact next _ peer.symm
  have sub := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
  have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
  refine .no rfl first (.check rfl sub (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380] ?_)))
  exact next _ peer.symm

theorem startGroup (ok : a.p.Adjacent) (rest : (a.partialGroup b).loop out 0 es) :
    (a.partialGroup b).run out (a.inputs (a.partialGroup b) ++ es) := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Run body_0 (success out) 291 (Dispatch.pack
      (a.p.initial ++ [(566, b.childrenArg), (567, b.keysArg),
        (568, .word j)]))
      ([a.p.a.child a.p.neighbor (a.partialGroup b).q, (a.partialGroup b).request,
        Event.call Site.keyWidth [] (width a.p.c.keyWidth), a.peer.openPage, a.p.a.count,
        a.p.a.count] ++ es) := by
    cases eq
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.call rfl (.yes rfl bound (.call rfl (.jump rfl
      (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))))))))
  refine .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36] ?_))))))))
  change Run _ _ 19 (Dispatch.pack
    ([(1, helper a.p.c), (2, a.p.a.old), (3, .word a.p.i),
      (4, (a.partialGroup b).job.input), (5, num a.p.parent),
      (32, a.p.a.rd), (36, branchBuilder)])) _
  by_cases first : a.p.i = 0
  · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    refine .yes rfl first (.jump rfl (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568] ?_))
    exact next _ peer.symm
  have sub := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
  have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
  refine .no rfl first (.check rfl sub (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568] ?_)))
  exact next _ peer.symm

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {m : Merge} {out : Data} {es : List Event}

private theorem one (p : Page) {test : Prop} (no : ¬test)
    (rest : m.visit out m.endAt es) :
    m.decideAt out (m.send test (.one p) ++ es) := by
  cases m with
  | mk parent data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .call rfl (.no rfl no (.call rfl (.jump rfl (.jump rfl (.call rfl
        (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))))))
    | child x n =>
      exact .call rfl (.no rfl no (.call rfl (.jump rfl (.jump rfl (.call rfl
        (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))))
    | group b n =>
      exact .call rfl (.no rfl no (.call rfl (.jump rfl (.jump rfl (.call rfl
        (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))))

private theorem two (p q : Page) (k : Bytes) {test : Prop} (yes : test)
    (rest : m.visit out m.endAt es) :
    m.decideAt out (m.send test (.two p k q) ++ es) := by
  cases m with
  | mk parent data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .call rfl (.yes rfl yes (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))))))))))
    | child x n =>
      exact .call rfl (.yes rfl yes (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))))))))
    | group b n =>
      exact .call rfl (.yes rfl yes (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))))))))

theorem send (ok : m.p.Adjacent) (delivery : m.delivers es)
    (need : Prop) (x : Joined) (choice : Choose need x) (out : Data) :
    m.loop out 0 (m.output es need x out) := by
  apply sweep ok
  intro out calls rest
  rw [List.append_assoc]
  apply delivery
  cases x with
  | one p => exact one p choice rest
  | two p k q => exact two p q k choice rest

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Pair} {x : Child} {out : Data} {es : List Event}

theorem distinct {p : Parent} (ok : p.Adjacent) : p.i ≠ p.neighbor := by
  have ne : p.low ≠ p.high := Nat.ne_of_lt (Nat.le_of_eq ok.consecutive.symm)
  cases ok.order with
  | inl h => rw [h.1, h.2]; exact ne
  | inr h => rw [h.1, h.2]; exact Ne.symm ne

theorem deliverOne (ok : a.p.Adjacent) (safe : a.count + 1 < 2 ^ 64) :
    (a.start x).delivers (a.one x) := by
  intro out es rest
  have add := Nat.not_le_of_lt safe
  unfold Pair.one Pair.push
  dsimp only
  cases Nat.lt_or_gt_of_ne (distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    refine .call rfl (.check rfl add (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.yes rfl lo (.call rfl (.call rfl (.jump rfl (.call rfl
      (.no rfl right (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414, 438] ?_))))))))))))))
    exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    refine .call rfl (.check rfl add (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.no rfl left (.jump rfl (.call rfl (.yes rfl hi
      (.call rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414, 438] ?_))))))))))))))
    exact rest

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Pair} {x : Child} {b : Parts} {out : Data} {es : List Event}

def pairArgs (a : Pair) (b : Parts) :=
  (a.partialGroup b).state (a.p.neighbor + 1) ++
    [(626, nested), (636, .bytes a.link)]

def vectorArgs (a : Pair) (b : Parts) (slot i hi : Nat) :=
  Dispatch.pack (pairArgs a b ++ [(slot, .range i hi)])

def beforeSep (a : Pair) (b : Parts) (out : Data) :=
  Run body_0 (success out) 339 (Dispatch.pack (pairArgs a b))

theorem keysBefore (done : beforeSep a b out es) (i : Nat)
    (xs : List Bytes) (h : b.keys.drop i = xs) :
    Run body_0 (success out) 336
      (vectorArgs a b 673 i b.separators.length)
      (xs.map (addKey Site.pushBorrowed) ++ es) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h Data.bytes
    refine .stop rfl hi (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636] ?_))
    exact done
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h Data.bytes
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 673] ?_)))))
    exact ih _ rest

theorem nodesBefore (done : beforeSep a b out es) (i : Nat)
    (xs : List Child) (h : b.nodes.drop i = xs) :
    Run body_0 (success out) 328
      (vectorArgs a b 651 i b.children.length)
      (xs.map addNode ++ (b.keys.map (addKey Site.pushBorrowed) ++ es)) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h entryChild
    refine .stop rfl hi (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 673] ?_)))))
    exact keysBefore done 0 b.keys rfl
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h entryChild
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 651] ?_)))))
    exact ih _ rest

theorem keysAfter (done : (a.partialGroup b).decideAt out es) (i : Nat)
    (xs : List Bytes) (h : b.keys.drop i = xs) :
    Run body_0 (success out) 358
      (vectorArgs a b 728 i b.separators.length)
      (xs.map (addKey Site.pushBorrowed) ++ es) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h Data.bytes
    refine .stop rfl hi (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626] ?_)))
    exact done
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h Data.bytes
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 728] ?_)))))
    exact ih _ rest

theorem nodesAfter (done : (a.partialGroup b).decideAt out es) (i : Nat)
    (xs : List Child) (h : b.nodes.drop i = xs) :
    Run body_0 (success out) 350
      (vectorArgs a b 707 i b.children.length)
      (xs.map addNode ++ (b.keys.map (addKey Site.pushBorrowed) ++ es)) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h entryChild
    refine .stop rfl hi (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 728] ?_)))))
    exact keysAfter done 0 b.keys rfl
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h entryChild
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 707] ?_)))))
    exact ih _ rest

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Pair} {d : Directory} {s : Store} {b : Parts}

theorem peerFits (pages : PageLog.Law) (h : a.Access d s) :
    a.peer.Access ∧ a.data.nodes.length = a.count ∧ Parts.Fits a.p.c a.data := by
  let ⟨⟨support, free, base, _⟩, found, saved, sizes⟩ := h
  let p : Parent := ⟨a.peer, 0⟩
  have live : PageLog.Valid a.p.c s a.peer.p (.branch a.ps a.ks) := base _ _ found
  let ⟨_, _, _, _, len, _⟩ := live
  have positive : 0 < a.ps.length := by
    rw [len]
    exact Nat.zero_lt_succ _
  have v := valid (p := p) pages ⟨support, free, base, found, saved, positive, sizes⟩
  have size : a.data.nodes.length = a.count := intervalSize p.node 0 _
  have children (i) (pos : i < p.n) : (p.node i).1.valid := ((reads v).1 i pos).2
  exact ⟨v.1, size, size.trans v.2.2.2.1, v.2.2.2.2.1,
    validChildren _ (inside children (Nat.le_of_eq (Nat.zero_add _))),
    fun k mem => (v.2.2.2.2.2.2 k mem).1, sizes⟩

private theorem prepend {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (item : P x) (tail : ∀ y, y ∈ xs → P y) : ∀ y, y ∈ x :: xs → P y := by
  intro y mem
  exact (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ item) (tail y)

theorem together {c : Config} {k : Bytes} {u v : Parts}
    (left : Parts.Fits c u) (right : Parts.Fits c v) (key : Key c k) :
    Lift.Fits c ⟨u.nodes ++ v.nodes, u.keys ++ k :: v.keys⟩ := by
  constructor
  · dsimp only
    rw [List.length_append, List.length_append, List.length_cons,
      left.count, right.count, Nat.add_right_comm]
  · dsimp only
    rw [List.length_append, List.length_cons]
    exact Nat.add_le_add left.limit (Nat.succ_le_succ right.limit)
  · unfold Parts.pages
    dsimp only
    rw [List.map_append]
    exact each left.valid right.valid
  · exact each left.width (prepend key.1 right.width)
  · exact each left.lengths (prepend key.2 right.lengths)

theorem prepared (packs : Lift.PackLaw) (access : a.Access d s)
    (ok : a.p.Adjacent) (size : a.data.nodes.length = a.count)
    (left : Parts.Fits a.p.c a.data) (right : Parts.Fits a.p.c b) :
    a.Ready d s b ∧ a.count + b.nodes.length < 2 ^ 64 := by
  have sep : Key a.p.c a.link := (ok.reads.2 _ (show a.p.low < a.p.n - 1 by
    change a.p.low + 1 ≤ _
    rw [← ok.consecutive]
    exact Nat.le_sub_one_of_lt ok.both)).2
  have shape : (a.join b).nodes.length = a.count + b.nodes.length ∧
      (a.join b).keys.length = a.ks.length + b.keys.length + 1 ∧
      Lift.Fits a.p.c (a.join b) := by
    unfold Pair.join
    by_cases lt : a.p.i < a.p.neighbor
    · rw [ite_eq_left lt]
      refine ⟨?_, ?_, together right left sep⟩
      · dsimp only
        rw [List.length_append, size, Nat.add_comm]
      · dsimp only
        rw [List.length_append, List.length_cons, ← Nat.add_assoc, Nat.add_comm b.keys.length]
    rw [ite_eq_right lt]
    refine ⟨?_, ?_, together left right sep⟩
    · dsimp only
      rw [List.length_append, size]
    · dsimp only
      rw [List.length_append, List.length_cons, Nat.add_assoc]
  let ⟨n, k, fit⟩ := shape
  have ne : (a.join b).keys ≠ [] := by
    apply List.length_pos_iff.mp
    rw [k]
    exact Nat.zero_lt_succ _
  let ⟨support, free, base, _⟩ := access.1
  refine ⟨⟨n, k, fit, packs _ _ d s support fit ne free base⟩, ?_⟩
  rw [← n, fit.count]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ fit.limit) (by decide)

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Pair} {b : Parts} {out : Data} {es : List Event}

theorem deliverGroup (ok : a.p.Adjacent)
    (safe : a.count + b.nodes.length < 2 ^ 64) :
    (a.partialGroup b).delivers (a.group b) := by
  intro out es rest
  have len : b.children.length = b.nodes.length := List.length_map _
  have add : ¬2 ^ 64 ≤ a.count + b.children.length := by
    rw [len]
    exact Nat.not_le_of_lt safe
  unfold Pair.group
  rw [← len]
  unfold Pair.push
  dsimp only
  cases Nat.lt_or_gt_of_ne (distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    refine .call rfl (.jump rfl (.check rfl add (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.yes rfl lo (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 651] ?_))))))))))))
    refine nodesBefore (a := a) (b := b) ?_ 0 b.nodes rfl
    refine .call rfl (.jump rfl (.call rfl (.no rfl right (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626] ?_)))))
    exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    simp only [List.cons_append, List.append_assoc]
    refine .call rfl (.jump rfl (.check rfl add (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.no rfl left (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636] ?_))))))))))
    change Run _ _ 344 (Dispatch.pack (pairArgs a b)) _
    refine .call rfl (.yes rfl hi (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 626, 636, 707] ?_))))))
    exact nodesAfter rest 0 b.nodes rfl

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem inner (pages : PageLog.Law) (packs : Lift.PackLaw) : InnerLaw := by
  intro a d s h
  have seen := adjacent (valid pages h.1)
  let ⟨peer, size, fit⟩ := peerFits pages h
  have finalize := joined pages a.p h.1.1 seen
  refine ⟨seen, peer, ?_, ?_⟩
  · intro x safe
    have one : Parts.Fits a.p.c (Pair.root x) :=
      ⟨rfl, Nat.zero_le _, validChildren _
        (fun z mem => (List.mem_singleton.mp mem).symm ▸ safe),
        (fun _ mem => nomatch mem), (fun _ mem => nomatch mem)⟩
    let ⟨ready, bound⟩ := prepared packs h seen size fit one
    refine ⟨ready, fun r choice => ⟨?_, finalize r⟩⟩
    exact fun out => startOne seen (send seen (deliverOne seen bound)
      (a.need (Pair.root x)) r choice out)
  intro b right
  let ⟨ready, bound⟩ := prepared packs h seen size fit right
  refine ⟨ready, fun r choice => ⟨?_, finalize r⟩⟩
  exact fun out => startGroup seen (send seen (deliverGroup seen bound)
    (a.need b) r choice out)

end TreeFlow.Repair
