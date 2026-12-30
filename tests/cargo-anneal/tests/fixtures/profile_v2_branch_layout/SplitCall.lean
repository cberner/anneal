-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RouteLink
import LeafDivisionProofs

namespace SplitCall
open Spec PageLog TreeFlow Dispatch

-- The second grant must be fresh in the updated directory. Its writer
-- runs on the store produced by the first write.
structure Writes (c : Config) (d : Directory) (s : Store)
    (rs : List Request) : Prop where
  verified : Verified c d s rs
  checked : Checked (fun c s p op => Supplied c op ∧ Route.Evidence c s p op)
    c d s rs

-- Both calls to required_bytes borrow the unsplit builder. Each call
-- supplies the count and payload of its own half and the allocator
-- receives the result of that call.
def LeafSize (c : Config) (xs ys : List Entry) (ticket : Nat) :=
  let size := leafSize c ys
  let query := [input c xs, .word ys.length, .word (payload ys)]
  let args := Gate.args c ys.length (payload ys)
  Trace SplitMir.body_1 query [.call 9 args (.word size)] (.word size) ∧
    Trace SplitMir.body_9 args [] (.word size) ∧
    (LeafDivision.build c xs ys ticket).take 2 =
      [.call 1 query (.word size),
       .call 2 [Dispatch.allocator, .word size, tracker] (ok (grant ticket))]

private theorem measure (c : Config) (xs ys : List Entry) (ticket : Nat)
    (raw : LeafRequest c ys.length (payload ys)) : LeafSize c xs ys ticket := by
  refine ⟨.call rfl (.done rfl rfl), ?_, rfl⟩
  rw [show SplitMir.body_9 = BuildMir.body_17 from rfl]
  exact raw

-- Identify the separator arguments with the adjacent rows of the two
-- writes, even when the count limit moves the cut after the byte scan.
def LeafLayout (c : Config) (xs : List Entry) :=
  let i := Rebuild.cut xs
  let l := xs.take i
  let r := xs.drop i
  let k := LeafDivision.kb l
  let v := LeafDivision.vb l
  LeafDivision.cut xs = i ∧ 0 < i ∧ i < xs.length ∧ l ++ r = xs ∧
    l.getLast? = xs[i - 1]? ∧ r.head? = xs[i]? ∧
    k ≤ LeafDivision.kb xs ∧ k + v ≤ payload xs ∧
    (BuilderBudget.layout c r).keyBytes = LeafDivision.kb xs - k ∧
    leafSize c l = keyStart c i + (k + v) ∧
    leafSize c r = keyStart c (xs.length - i) + (payload xs - k - v)

structure Leaf (c : Config) (d : Directory) (s : Store) (xs : List Entry)
    (g h : Rebuild.Grant) : Prop
    extends Writes c d s [g.make (xs.take (Rebuild.cut xs)),
      h.make (xs.drop (Rebuild.cut xs))] where
  fill : Fill.RowsIn c xs
  size : leafSize c xs < 2 ^ 63
  gate : Gate.Leaf c xs
  test : Gate.LeafTest c xs.length (payload xs)
  split : Gate.split c xs.length (payload xs)
  calls : LeafDivision.Calls c xs
  layout : LeafLayout c xs
  left : LeafSize c xs (xs.take (Rebuild.cut xs)) 0
  right : LeafSize c xs (xs.drop (Rebuild.cut xs)) 1

variable {c : Config} {d : Directory} {s : Store} {g h : Rebuild.Grant}

theorem leaf {xs : List Entry} (support : Supported c) (free : Disjoint d)
    (base : Present c s d) (fit : Rebuild.Fit c xs)
    (split : Rebuild.divide c xs)
    (first : g.Fits c d (xs.take (Rebuild.cut xs)))
    (second : h.Fits c (PageLog.advance d (g.make (xs.take (Rebuild.cut xs))))
      (xs.drop (Rebuild.cut xs))) : Leaf c d s xs g h := by
  have plan := Rebuild.packed PageLog.law leafPlan BuilderSplit.leaf
    c d s xs support free base fit
  let ⟨pos, lt, len, build⟩ := plan.2.2 split
  have log := (build g h first second).1.1
  have count : xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt fit.count (by decide)
  have size : leafSize c xs < 2 ^ 64 := Nat.lt_trans plan.1 (by decide)
  refine ⟨⟨log, Route.dispatch _ _ _ _ support base log⟩,
    Fill.rowsIn c xs count (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) size),
    plan.1, Gate.leaf _ _ count size, Gate.leafTest _ _ _ count size, split,
    LeafDivision.law c xs fit.pairs split.1 fit.count, ?_,
    measure _ _ _ 0 (supply log.1.1).2, measure _ _ _ 1 (supply log.1.2.1).2⟩
  let ⟨_, _, _, _, _, _, kb, bytes, keys, left, right, rows⟩ :=
    BuilderSplit.leaf c xs split.1 fit.count
  refine ⟨rfl, pos, lt, rows, ?_, List.head?_drop, kb, bytes, keys, left, right⟩
  rw [List.getLast?_eq_getElem?, len,
    List.getElem?_take_of_lt (Nat.sub_lt pos (by decide : 0 < 1))]

def args (c : Config) (b : Parts) : BranchArgs :=
  ⟨c.keyWidth, b.pages, b.keys, nodeSum b.nodes⟩

-- The page vector and the checksum cursor together recover every child
-- that was pushed, including children with different checksums.
private theorem nodes (xs : List Child) (sums : BranchBuild.Checksums)
    (i : Nat) (atSlot : ∀ j, sums (i + j) = nodeSum xs j) :
    children sums i (xs.map Prod.fst) = xs.map entryChild := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head : sums i = x.2 := atSlot 0
    have tail (j : Nat) : sums (i + 1 + j) = nodeSum xs j := by
      rw [Nat.add_right_comm, Nat.add_assoc, atSlot, nodeSum,
        List.getElem?_cons_succ]
      rfl
    rw [List.map_cons, children, List.map_cons, head, ih _ tail]
    rfl

-- Compare every call in the original split with the corresponding
-- request. The right writer starts at slot zero but reads child skip.
def BranchHalf (a : BranchArgs) (ticket skip : Nat) (ks : List Bytes) :
    Op → Prop
  | .buildBranch _ ps keys sums =>
    let part : BranchArgs := ⟨a.w, ps, keys, sums⟩
    keys = ks ∧ BranchRequest a.w keys.length keys.flatten.length ∧
      a.build ticket skip ks.length ks.flatten.length =
        part.build ticket 0 keys.length keys.flatten.length
  | _ => False

private theorem align (a part : BranchArgs) (ticket skip : Nat)
    (width : a.w = part.w)
    (key : ∀ j, j < part.ks.length → a.ks[skip + j]? = part.ks[j]?)
    (page : ∀ j, j ≤ part.ks.length → a.ps[skip + j]? = part.ps[j]?)
    (sum : ∀ j, a.sums (skip + j) = part.sums j) :
    a.build ticket skip part.ks.length part.ks.flatten.length =
      part.build ticket 0 part.ks.length part.ks.flatten.length := by
  have ptr (j : Nat) (ok : j ≤ part.ks.length) :
      a.pointer (skip + j) = part.pointer j := by
    unfold BranchArgs.pointer
    rw [page j ok]
  have first : a.first ticket skip = part.first ticket 0 := by
    unfold BranchArgs.first
    rw [← Nat.add_zero skip, ptr 0 (Nat.zero_le _), sum 0]
  have calls (n j : Nat) (bound : j + n ≤ part.ks.length) :
      a.writes ticket (skip + j) j n = part.writes ticket j j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      have next : j + 1 + n ≤ part.ks.length := by
        rw [Nat.add_right_comm]
        exact bound
      have live : j < part.ks.length := Nat.le_trans (Nat.le_add_right _ _) next
      have same : a.nth ticket (skip + j) j = part.nth ticket j j := by
        unfold BranchArgs.nth BranchArgs.key
        rw [key j live, Nat.add_assoc, ptr _ live, sum]
      rw [BranchArgs.writes, BranchArgs.writes, same, Nat.add_assoc, ih _ next]
  unfold BranchArgs.build
  rw [width, first, ← Nat.add_zero skip,
    calls _ 0 (Nat.le_of_eq (Nat.zero_add _))]

-- The parent receives the middle key. Neither child counts the bytes
-- in that slot toward its allocation.
def BranchLayout (c : Config) (b : Parts) :=
  let i := Lift.mid b
  let l := Lift.leftKeys b
  let r := Lift.rightKeys b
  let total := b.keys.flatten.length
  b.pages.take (i + 1) ++ b.pages.drop (i + 1) = b.pages ∧
    ∃ k, b.keys[i]? = some k ∧ (args c b).key i = .bytes k ∧
      b.keys = l ++ k :: r ∧ l.flatten.length + k.length ≤ total ∧
      BranchBuild.size c.keyWidth l =
        branchSize i l.flatten.length c.keyWidth.isSome ∧
      BranchBuild.size c.keyWidth r =
        branchSize (b.keys.length - i - 1)
          (total - l.flatten.length - k.length) c.keyWidth.isSome

structure Branch (c : Config) (d : Directory) (s : Store) (b : Parts)
    (g h : Rebuild.Grant) : Prop
    extends Writes c d s [Lift.left b g, Lift.right b h] where
  fill : Fill.PartsIn c b.pages.length b.keys
  size : b.size c < 2 ^ 63
  children : (args c b).nodes = b.children
  gate : Gate.Branch c (args c b)
  split : splitBranch c b.keys.length b.keys.flatten.length
  calls : (args c b).Split
  layout : BranchLayout c b
  left : BranchHalf (args c b) 0 0 (Lift.leftKeys b) (Lift.left b g).op
  right : BranchHalf (args c b) 1 (Lift.mid b + 1) (Lift.rightKeys b)
    (Lift.right b h).op

theorem branch {b : Parts} (support : Supported c) (free : Disjoint d)
    (base : Present c s d) (fit : Lift.Fits c b)
    (split : splitBranch c b.keys.length b.keys.flatten.length)
    (first : Lift.storage c d g (Lift.leftKeys b))
    (second : Lift.storage c (PageLog.advance d (Lift.left b g)) h
      (Lift.rightKeys b)) : Branch c d s b g h := by
  have arity := Lift.fitsCount fit
  have size := BuilderLimit.requests.2 c b.keys fit.lengths fit.limit
  have bound : b.size c < 2 ^ 64 := Nat.lt_trans size (by decide)
  have len : b.pages.length < 2 ^ 64 := by
    rw [arity]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_succ fit.limit) (by decide)
  have count : b.keys.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt fit.limit (by decide)
  let ⟨calls, prepare⟩ := PageLog.promote c b.pages b.keys (nodeSum b.nodes)
    support fit.lengths fit.valid fit.width arity fit.limit split
  have ready : Prepared c d [Lift.left b g, Lift.right b h] :=
    prepare d g.p h.p g.buf h.buf first.1.1 second.1.1 first.1.2 second.1.2
      first.2 second.2
  have log := TreeFlow.verified PageLog.law support free base ready
  have bytes : b.keys.flatten.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  refine ⟨⟨log, Route.dispatch _ _ _ _ support base log⟩,
    Fill.partsIn c _ _ len count bytes, size,
    nodes b.nodes (nodeSum b.nodes) 0 (fun j => congrArg _ (Nat.zero_add j)),
    Gate.branch c _ rfl bound, split, calls, ?_,
    ⟨rfl, (supply ready.1).2, ?_⟩, ⟨rfl, (supply ready.2.1).2, ?_⟩⟩
  · let ⟨_, _, left, _, _, _, _, _, _, pages, k, idx, whole, fits, right⟩ :=
      BuilderSplit.branch c b.pages b.keys arity split.1 fit.limit
    refine ⟨pages, k, idx, ?_, whole, fits, ?_, right⟩
    · unfold BranchArgs.key
      rw [show (args c b).ks[Lift.mid b]? = some k from idx]
    · unfold BranchBuild.size
      rw [show (Lift.leftKeys b).length = Lift.mid b from left]
  · apply align (args c b)
      ⟨c.keyWidth, b.pages.take (Lift.mid b + 1), Lift.leftKeys b,
        nodeSum b.nodes⟩ 0 0 rfl
    · intro j lt
      have small : j < Lift.mid b :=
        Nat.lt_of_lt_of_le lt (List.length_take_le _ _)
      rw [Nat.zero_add]
      exact (List.getElem?_take_of_lt small).symm
    · intro j le
      have small : j < Lift.mid b + 1 :=
        Nat.succ_le_succ (Nat.le_trans le (List.length_take_le _ _))
      rw [Nat.zero_add]
      exact (List.getElem?_take_of_lt small).symm
    · intro j
      rw [Nat.zero_add]
      rfl
  · apply align (args c b)
      ⟨c.keyWidth, b.pages.drop (Lift.mid b + 1), Lift.rightKeys b,
        fun j => nodeSum b.nodes (Lift.mid b + 1 + j)⟩ 1 (Lift.mid b + 1) rfl
    · exact fun _ _ => List.getElem?_drop.symm
    · exact fun _ _ => List.getElem?_drop.symm
    · exact fun _ => rfl

end SplitCall
