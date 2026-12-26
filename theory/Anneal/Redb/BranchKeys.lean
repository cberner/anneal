-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.LeafKeys
public import Anneal.Redb.KeyOrder

@[expose] public section

namespace Anneal.Redb.BinarySearch
open Anneal.Redb.Retained Anneal.Redb.KeyOrder

/-- Offset of the first serialized child after the checksum array. -/
def childStart (n : Nat) := 8 + 16 * (n+1)

def childOffset (n i : Nat) := childStart n + 8 * i

/-- The separator column begins just after all child page numbers. -/
def branchTable (n : Nat) := childOffset n (n+1)

def branchStart (w : Option Nat) (n : Nat) := branchTable n + offsets w n

def branchPositions (w : Option Nat) (raw : Bytes) (n : Nat) : Nat → Option Nat :=
  boundary raw w (branchTable n) (branchStart w n)

variable {fmt : Layout} {raw : Bytes} {ps : List PageNo} {ks : List Bytes} {i : Nat}

/-- Recover the child array and separator column with the same cardinality
as the parsed branch header. -/
theorem branch_columns (decoded : decodePage fmt raw = some (.branch ps ks)) :
    ∃ finish, readWord raw 2 2 = some ks.length ∧
      readChildren raw (ks.length + 1) (childStart ks.length) = some ps ∧
      readColumn raw fmt.keyWidth ks.length (branchTable ks.length)
        (branchStart fmt.keyWidth ks.length) = some (ks,finish) := by
  unfold decodePage at decoded
  cases tag : readWord raw 0 1 with
  | none => rw [tag] at decoded; cases decoded
  | some t =>
    rw [tag] at decoded
    cases t with
    | zero => cases decoded
    | succ t =>
      cases count : readWord raw 2 2 with
      | none =>
        rw [count] at decoded
        cases t with
        | zero => cases decoded
        | succ t => cases t <;> cases decoded
      | some n =>
        rw [count] at decoded
        cases t with
        | zero =>
          change (match readColumn raw fmt.keyWidth n 4
              (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) with
            | none => none
            | some (xs, last) =>
              match readColumn raw fmt.valueWidth n (4 + offsets fmt.keyWidth n) last with
              | none => none
              | some (vs, _) => some (Page.leaf (xs.zip vs))) = some (Page.branch ps ks) at decoded
          cases first : readColumn raw fmt.keyWidth n 4
              (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) with
          | none => rw [first] at decoded; cases decoded
          | some pair =>
            cases pair with
            | mk xs last =>
              rw [first] at decoded
              dsimp only at decoded
              cases second : readColumn raw fmt.valueWidth n
                  (4 + offsets fmt.keyWidth n) last with
              | none => rw [second] at decoded; cases decoded
              | some _ => rw [second] at decoded; cases decoded
        | succ t =>
          cases t with
          | succ _ => cases decoded
          | zero =>
            change (match readChildren raw (n+1) (childStart n),
                readColumn raw fmt.keyWidth n (branchTable n) (branchStart fmt.keyWidth n) with
              | some cs, some (xs,_) => some (Page.branch cs xs)
              | _,_ => none) = some (Page.branch ps ks) at decoded
            cases children : readChildren raw (n+1) (childStart n) with
            | none => rw [children] at decoded; cases decoded
            | some cs =>
              rw [children] at decoded
              cases column : readColumn raw fmt.keyWidth n
                  (branchTable n) (branchStart fmt.keyWidth n) with
              | none => rw [column] at decoded; cases decoded
              | some pair =>
                rw [column] at decoded
                cases decoded
                rw [column_length column]
                exact ⟨pair.2,rfl,children,column⟩

private theorem children_cons {n start : Nat}
    (found : readChildren raw (n+1) start = some ps) :
    ∃ w tail, readWord raw start 8 = some w ∧ readChildren raw n (start+8) = some tail ∧
      ps = pageNumber w :: tail := by
  rw [readChildren] at found
  cases head : readWord raw start 8 with
  | none => rw [head] at found; cases found
  | some w =>
    rw [head] at found
    cases next : readChildren raw n (start+8) with
    | none => rw [next] at found; cases found
    | some tail =>
      rw [next] at found
      exact ⟨w,tail,rfl,rfl,(Option.some.inj found).symm⟩

private theorem children_length {n start : Nat}
    (found : readChildren raw n start = some ps) : ps.length = n := by
  induction n generalizing start ps with
  | zero => cases found; rfl
  | succ n ih =>
    let ⟨_,_,_,more,eq⟩ := children_cons found
    rw [eq]
    exact congrArg Nat.succ (ih more)

theorem child_count (decoded : decodePage fmt raw = some (.branch ps ks)) :
    ps.length = ks.length + 1 := by
  let ⟨_,_,children,_⟩ := branch_columns decoded
  exact children_length children

private theorem read_child {n start : Nat}
    (found : readChildren raw n start = some ps) (valid : i < n) :
    ∃ w, readWord raw (start + 8*i) 8 = some w ∧ readAt ps i = some (pageNumber w) := by
  induction n generalizing start ps i with
  | zero => cases valid
  | succ n ih =>
    let ⟨word,_,head,more,eq⟩ := children_cons found
    rw [eq]
    cases i with
    | zero => exact ⟨word,head,rfl⟩
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),← Nat.add_assoc]
      exact ih more (Nat.lt_of_succ_lt_succ valid)

def childBytes (raw : Bytes) (n i : Nat) : Bytes := (raw.drop (childOffset n i)).take 8

/-- The selected child is read in bounds and maps to the canonical page
number even when the serialized u64 contains reserved bits. -/
theorem child_bytes (decoded : decodePage fmt raw = some (.branch ps ks))
    (valid : i ≤ ks.length) :
    childOffset ks.length i + 8 ≤ raw.length ∧
      readAt ps i = some (pageNumber (littleEndian (childBytes raw ks.length i))) := by
  let ⟨_,_,children,_⟩ := branch_columns decoded
  let ⟨w,atOffset,index⟩ := read_child children (Nat.lt_succ_of_le valid)
  unfold readWord at atOffset
  cases (inferInstance : Decidable (childStart ks.length + 8*i + 8 ≤ raw.length)) with
  | isTrue bound =>
    rw [ite_eq_left bound] at atOffset
    cases atOffset
    exact ⟨bound,index⟩
  | isFalse bad => rw [ite_eq_right bad] at atOffset; cases atOffset

/-- Both fixed-width and variable-width separator lookup recover the
exact separator bytes from the model. -/
theorem separator_interval {key : Bytes} (decoded : decodePage fmt raw = some (.branch ps ks))
    (atKey : readAt ks i = some key) :
    KeyInterval raw (branchPositions fmt.keyWidth raw ks.length) i key := by
  let ⟨_,_,_,column⟩ := branch_columns decoded
  let base := branchStart fmt.keyWidth ks.length
  have first : boundary raw fmt.keyWidth (branchTable ks.length) base 0 = some base := by
    cases fmt.keyWidth <;> rfl
  have found := column_key (i := i) first column atKey
  rw [Nat.zero_add] at found
  exact found

/-- The concrete page number reached at the binary-search rank is the
one chosen by the abstract routing function. -/
theorem child_at_rank {ord : KeyOrder} {query : Bytes}
    (decoded : decodePage fmt raw = some (.branch ps ks))
    (sorted : Sorted ord ks) (fit : ks.length ≤ 65535) :
    let i := (rank ord query ks).1
    let page := pageNumber (littleEndian (childBytes raw ks.length i))
    childForKey ord query ps ks = some (i,page) ∧ route ord query ps ks = some page := by
  have read := (child_bytes decoded (rank_bounds ord query ks).1).2
  refine ⟨?_,(rank_route ord query ps ks (child_count decoded)).symm.trans read⟩
  unfold childForKey
  rw [position_correct sorted fit query]
  dsimp only [Option.bind]
  rw [read]
  rfl

end Anneal.Redb.BinarySearch
