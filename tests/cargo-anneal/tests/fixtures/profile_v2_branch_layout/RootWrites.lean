-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RootWriteSpec
import FlowIndex
import Init.Data.List.Lemmas
import TreeEffect
import LeafEraseProofs
import NarrowLimits

namespace TreeFlow.Finish
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def args (b : Parts) (c : Config) (n : Nat) :=
  [(1, helper c), (2, b.result), (3, .word n),
    (76, b.childrenArg), (77, b.keysArg), (78, branchBuilder)]

def slot (b : Parts) (c : Config) (old : Data) (n i : Nat) :=
  Dispatch.pack (args b c n ++
    [(112, .range i b.separators.length), (1000, old)])

def childSlot (b : Parts) (c : Config) (old : Data) (n i : Nat) :=
  Dispatch.pack (args b c n ++
    [(89, .range i b.children.length), (1000, old)])

def tail (q : Page) (n : Nat) := Branch.build q ++ [setRoot q 999 n]

theorem keys (b : Parts) (c : Config) (q : Page) (old : Data) (n i : Nat)
    (xs : List Bytes) (h : b.keys.drop i = xs) :
    PathTo (present (header q 999 n)) 44 (slot b c old n i)
      (xs.map (pushKey Site.pushBorrowed) ++ tail q n) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h Data.bytes
    exact .stop rfl hi (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h Data.bytes
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 76, 77, 78, 112, 1000] ?_)))))
    exact ih _ rest

theorem nodes (b : Parts) (c : Config) (q : Page) (old : Data) (n i : Nat)
    (xs : List Child) (h : b.nodes.drop i = xs) :
    PathTo (present (header q 999 n)) 36 (childSlot b c old n i)
      (xs.map pushChild ++ (b.keys.map (pushKey Site.pushBorrowed) ++ tail q n)) := by
  induction xs generalizing i with
  | nil =>
    have hi := scanEnd h entryChild
    refine .stop rfl hi (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 76, 77, 78, 112, 1000] ?_)))))
    exact keys b c q old n 0 b.keys rfl
  | cons x xs ih =>
    let ⟨lo, idx, rest⟩ := scanHead h entryChild
    refine .more rfl lo (.jump rfl (.index rfl idx (.call rfl (.jump rfl
      (.trim [1, 2, 3, 76, 77, 78, 89, 1000] ?_)))))
    exact ih _ rest

theorem built (b : Parts) (c : Config) (q : Page) (n : Nat) :
    FinishBranch b c q n := by
  intro old
  unfold Parts.construct
  simp only [List.append_assoc]
  have len : b.children.length = b.nodes.length := List.length_map _
  refine .jump rfl (.jump rfl (.call rfl ?_))
  rw [← len]
  refine .call rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 76, 77, 78, 89, 1000] ?_))))
  exact nodes b c q old n 0 b.nodes rfl

theorem leaf (a : Cut) (variant : Nat) (x : Data)
    (fit : a.ids.length ≤ a.n) : FinishLeaf a (.tagged variant [x]) := by
  intro old
  have sub := Nat.not_lt_of_ge fit
  refine .jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.check rfl sub (.call rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 11, 12, 38, 1000] ?_)))))))))))))))
  change PathTo _ 21
    (pack [(1, helper a.c), (2, pendingLeaf a.page (.tagged variant [x])),
      (3, .word a.kept), (11, .tagged variant [x]), (12, a.rd),
      (38, success (writable a.q)), (1000, old)]) _
  exact .call rfl (.call rfl (.check rfl sub (.yes rfl rfl (.call rfl (.call rfl
    (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))

theorem selected (a : Cut) (single : Bool) (fit : a.ids.length ≤ a.n)
    (special : single = true → ∃ i, a.ids = [i]) : Selected a single := by
  cases single
  · refine ⟨?_, ?_, leaf a 1 a.ix fit⟩
    · refine .jump rfl (.jump rfl (.jump rfl (.done rfl ?_)))
      exact congrArg Data.word (List.length_map _)
    · exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))
  · let ⟨i, eq⟩ := special rfl
    cases a with
    | mk c p page ids q =>
      dsimp only at eq
      subst ids
      exact ⟨.jump rfl (.jump rfl (.done rfl rfl)),
        .jump rfl (.call rfl (.jump rfl (.done rfl rfl))), leaf _ _ _ fit⟩

theorem promote (x : Child) (pageSize : Nat) : Promote x pageSize :=
  .call rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))

theorem hold (b : Parts) (c : Config) (under : b.size c < Nat.div c.pageSize 3) :
    PartialResult b c := by
  have div : ¬(3 : Nat) = 0 := by decide
  exact .call rfl (.jump rfl (.call rfl (.check rfl div (.yes rfl under
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))

theorem full (b : Parts) (c : Config) (q : Page)
    (enough : Nat.div c.pageSize 3 ≤ b.size c) : FullResult b c q := by
  have div : ¬(3 : Nat) = 0 := by decide
  have large := Nat.not_lt_of_ge enough
  exact .call rfl (.jump rfl (.call rfl (.check rfl div (.no rfl large (.call rfl
    (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl))))))))))))

theorem empty (c : Config) : Empty c := by
  intro old
  exact .jump rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))

theorem keep (c : Config) (p : Page) (n : Nat) : Keep c p n := by
  intro old
  exact .jump rfl (.call rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))

theorem collapsed (c : Config) (x : Child) (n : Nat) : Collapse c x n := by
  intro old
  exact .jump rfl (.call rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))

theorem set (p : Page) (s n : Nat) :
    Trace body_50 [num p, .word s, .word n] [] (header p s n) :=
  .done rfl rfl

end TreeFlow.Finish

namespace TreeFlow.Finish
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

theorem ends {c : Config} {ys : List Entry} (small : leafSize c ys < 4294967296) :
    LeafEnds c ys :=
  ⟨fun _ => Nat.lt_of_le_of_lt (by
    unfold leafSize payload
    rw [← Nat.add_assoc]
    exact Nat.le_add_right _ _) small, fun _ => small⟩

theorem inherited {w : Option Nat} {offset : Nat} {xs ys : List Bytes}
    (valid : fitsColumn w offset xs) (sub : ys.Sublist xs) :
    Width w ys := by
  intro x mem n eq
  subst w
  exact valid _ (sub.subset mem)

theorem finishLeaf (pages : PageLog.Law) (delete : PageLog.DeleteLaw) :
    LeafLaw := by
  intro a d s xs support free base entry saved ne legal merge
  have original : Spec.leaf a.c s a.p xs := base _ _ entry
  let ⟨_, limit, order, kw, vw, _⟩ := original
  have sub := (rows legal a.c).sublist
  let ⟨len, _, _, count, size, _, joint, _⟩ :=
    delete a.c d s a.p xs a.page a.ids false support free base entry saved ne
      legal (fun h => nomatch h)
  let ⟨live, under⟩ := joint.mp merge
  have bounds := Nat.lt_trans under
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) support.1)
  refine ⟨count, fun _ => selected a _ len, ?_⟩
  intro next db old disjoint present allocation
  let ⟨fresh, buf⟩ := allocation
  change a.kept = _ at count
  change a.bytes = _ at size
  rw [count, size] at buf
  exact verified pages support disjoint present
    ⟨⟨fresh, buf, live, Nat.le_of_lt_succ (Nat.lt_of_le_of_lt sub.length_le limit),
      List.Pairwise.sublist sub order, inherited kw (sub.map _),
      inherited vw (sub.map _), ends bounds⟩, trivial⟩

theorem complete {c : Config} {b : Parts} (support : Supported c)
    (fit : Parts.Fits c b) (ne : b.keys ≠ []) (extra : Extra c b)
    (room : b.size c < 2^64) :
    BranchEnds c b.keys := by
  have regular := BuilderLimit.limits.2 c b.keys support.1 fit.lengths
  cases Nat.lt_or_ge c.pageSize (b.size c) with
  | inr ordinary => exact regular (.inr ordinary)
  | inl _ =>
    cases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr ne) with
    | inl single => exact regular (.inl single.symm)
    | inr many => exact Narrow.branchLimit support.1 room extra many

theorem ready {c : Config} {d : Directory} {b : Parts} {q : Page} {old : Bytes}
    (support : Supported c) (fit : Parts.Fits c b) (ne : b.keys ≠ [])
    (grant : Storage c d q old (b.size c)) (extra : Extra c b) :
    Ready c d q (b.build old) := by
  refine ⟨grant.1, grant.2, ne, fit.limit, ?_, fit.valid, fit.width,
    complete support fit ne extra (Narrow.capacity grant.2)⟩
  unfold Parts.pages
  rw [List.length_map, fit.count]

theorem finishBranch (pages : PageLog.Law) : BranchLaw := by
  intro c b support fit ne
  refine ⟨BuilderLimit.requests.2 _ _ fit.lengths
    (Nat.le_trans fit.limit (by decide)), ?_, ?_, ?_⟩
  · exact fun under => ⟨hold b c under.2, built b c⟩
  · exact fun enough q => full b c q enough
  · intro d s q old free base storage extra
    exact verified pages support free base ⟨ready support fit ne storage extra, trivial⟩

theorem law (pages : PageLog.Law) (delete : PageLog.DeleteLaw) : Law :=
  ⟨empty, keep, fun c x n => ⟨promote x c.pageSize, collapsed c x n⟩,
    set, finishLeaf pages delete, finishBranch pages⟩

end TreeFlow.Finish
