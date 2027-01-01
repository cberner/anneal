-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiCalls
import MultiPublish

namespace Ordered.Multimap
open Spec

variable {c : Config} {cmp : Compare} {xs : Rows} {x : Bytes}

-- Compare the computed insertion index with the conserved prefix, one
-- slot at a time. This also handles a gap just past the last old slot.
private theorem index (ord : KeyOrder c cmp) (l r : Rows) (old : Option Bytes)
    (lo : ∀ e, e ∈ l → c.lt e.1 x) (hi : ∀ e, e ∈ r → c.lt x e.1)
    {i b} (pos : Located c ((l ++ changeValue x old r).map Prod.fst) x i b) :
    i = l.length ∧ b = old.isSome := by
  induction l generalizing i with
  | nil =>
    cases old with
    | some raw =>
      have eq : i = 0 := Nat.eq_zero_of_not_pos fun h =>
        MapProof.irrefl ord x (pos.2.2.1 0 x rfl h)
      subst i; exact ⟨rfl, pos.2.1.mpr rfl⟩
    | none =>
      cases r with
      | nil =>
        have eq : i = 0 := Nat.eq_zero_of_le_zero pos.1
        subst i; cases b
        · exact ⟨rfl, rfl⟩
        · cases pos.2.1.mp rfl
      | cons e r =>
        have lt := hi e (.head _)
        have eq : i = 0 := Nat.eq_zero_of_not_pos fun h =>
          MapProof.irrefl ord x (ord.trans _ _ _ lt (pos.2.2.1 0 e.1 rfl h))
        subst i; cases b
        · exact ⟨rfl, rfl⟩
        · have clash : some e.1 = some x := pos.2.1.mp rfl
          rw [Option.some.inj clash] at lt; exact False.elim (MapProof.irrefl ord x lt)
  | cons e l ih =>
    cases i with
    | zero =>
      have lt := lo _ (.head _)
      cases pos.2.2.2 0 e.1 rfl (Nat.le_refl _) with
      | inl eq => rw [eq.1] at lt; exact False.elim (MapProof.irrefl ord x lt)
      | inr gt => exact False.elim (MapProof.irrefl ord _ (ord.trans _ _ _ lt gt))
    | succ i =>
      obtain ⟨size, flag⟩ := ih (fun _ h => lo _ (.tail _ h)) (i := i)
        ⟨Nat.le_of_succ_le_succ pos.1, pos.2.1,
          fun j k hj lt => pos.2.2.1 (j+1) k hj (Nat.succ_lt_succ lt),
          fun j k hj ge => by
            cases pos.2.2.2 (j+1) k hj (Nat.succ_le_succ ge) with
            | inl eq => exact .inl ⟨eq.1, Nat.succ.inj eq.2⟩
            | inr lt => exact .inr lt⟩
      exact ⟨congrArg Nat.succ size, flag⟩

theorem cut (ord : KeyOrder c cmp) (sorted : ordered c xs) (x val) : Cut c cmp xs x val := by
  obtain ⟨l,r,old,new,lo,hi⟩ := Ordered.Edit.conserve ord x val sorted
  obtain ⟨i,b,eq,pos⟩ := MapProof.position_ok ord x (MapProof.sorted_keys sorted)
  rw [old] at pos
  obtain ⟨size, flag⟩ := index ord l r _ lo hi pos
  rw [size, flag] at eq
  exact ⟨l,r,eq,old,new,lo,hi⟩

private theorem route (add tree prior seen n) : Route add tree prior seen n := by
  cases add with
  | true =>
    refine ⟨Code.insertWrapper, ?_⟩
    cases prior with
    | none => exact ⟨Code.firstInline, Code.firstTree⟩
    | some =>
      cases tree <;> cases seen
      · exact ⟨Code.build, Code.promotion⟩
      · exact Code.duplicate
      · exact Code.treeMiss
      · exact Code.treeHit
  | false =>
    refine ⟨Code.removeWrapper, ?_⟩
    cases prior with
    | none => exact Code.missingKey
    | some =>
      cases tree <;> cases seen
      · exact Code.missingInline
      · by_cases h : n = 1
        · subst n; exact Code.lastInline
        · exact (ite_eq_right h).symm ▸ Code.rebuild
      · exact Code.missingTree
      · by_cases h : n = 1
        · subst n; exact Code.lastTree
        · simp [h]; exact ⟨Code.collapse, Code.largeLeaf, Code.branch⟩

private theorem existsRow (ord : KeyOrder c cmp) (sorted : ordered c xs) (x) :
    hit xs x = true ↔ ∃ unit, (x, unit) ∈ xs := by
  unfold hit
  constructor
  · intro live
    cases eq : lookup x xs with
    | none => rw [eq] at live; cases live
    | some b => exact ⟨b, (found ord sorted _ _).mp eq⟩
  · rintro ⟨b, row⟩
    rw [(found ord sorted _ _).mpr row]; rfl

private theorem count {old : Option Bytes} {n m a b : Nat} {adding : Bool}
    (size : b + old.toList.length = a + (write adding).toList.length)
    (balance : m + a = n + b) : (answer adding old.isSome n).2 = m := by
  have eq : m + (a + old.toList.length) = n + (a + (write adding).toList.length) := by
    rw [← Nat.add_assoc, balance, Nat.add_assoc, size]
  rw [Nat.add_left_comm m, Nat.add_left_comm n] at eq
  have net := Nat.add_left_cancel eq
  cases adding <;> cases old <;> simp [answer, write] at net ⊢
  · exact net.symm
  · exact Nat.sub_eq_of_eq_add net.symm
  · exact net.symm
  · exact net.symm

-- Reduce just the exit projection here. The independent origin and
-- control checks (including the loop turns) are in MultiCalls.
set_option maxRecDepth 2048 in
private theorem returns (add tree : Bool) (d : Decode) (old : Option Bytes) (k n) :
    let vs := members d old
    Exit.Returns add tree old.isSome (hit vs k) vs.length n (answer add (hit vs k) n) := by
  intro vs
  cases old with
  | none =>
    cases add with
    | false => exact ⟨_, _, rfl, .no, .same⟩
    | true => exact ⟨⟨_, _, rfl, .no, .inc⟩, ⟨_, _, rfl, .no, .inc⟩⟩
  | some raw =>
    generalize hit vs k = prior
    cases add <;> cases tree <;> cases prior
    · exact ⟨_, _, rfl, .no, .same⟩
    · by_cases last : vs.length = 1
      · simp [Exit.Returns, last]
        exact ⟨_, _, rfl, .yes, .dec⟩
      · simp [Exit.Returns, last]
        exact ⟨_, _, rfl, .yes, .dec⟩
    · exact ⟨_, _, rfl, .no, .same⟩
    · by_cases last : vs.length = 1
      · simp [Exit.Returns, last]; exact ⟨_, _, rfl, .yes, .dec⟩
      · simp [Exit.Returns, last]
        exact ⟨⟨_, _, rfl, .yes, .dec⟩, ⟨_, _, rfl, .yes, .dec⟩, ⟨_, _, rfl, .yes, .dec⟩⟩
    · exact ⟨⟨_, _, rfl, .position, .inc⟩, ⟨_, _, rfl, .position, .inc⟩,
        ⟨_, _, rfl, .position, .inc⟩, ⟨_, _, rfl, .position, .inc⟩⟩
    · exact ⟨_, _, rfl, .yes, .same⟩
    · exact ⟨_, _, rfl, .subtree, .inc⟩
    · exact ⟨_, _, rfl, .subtree, .same⟩

private theorem unique {add x i xs ys} (a : Appends add x i xs ys) :
    ∀ zs, Appends add x i xs zs → zs = ys := by
  induction a with
  | done => intro zs b; cases b; rfl
  | last => intro zs b; cases b; rfl
  | before e _ _ ih =>
    intro zs b; cases b with
    | before _ _ rest => exact congrArg (List.cons e) (ih _ rest)
  | copy e _ _ ih =>
    intro zs b; cases b with
    | copy _ _ rest => exact congrArg (List.cons e) (ih _ rest)
  | insert e yes _ _ ih =>
    intro zs b; cases b with
    | insert _ _ _ rest => rw [ih _ rest]
    | skip _ no _ _ => cases yes.symm.trans no
  | skip e no _ _ ih =>
    intro zs b; cases b with
    | insert _ yes _ _ => cases yes.symm.trans no
    | skip _ _ _ rest => exact ih _ rest

theorem deterministic {add ys zs} (a : Built cmp xs x add ys)
    (b : Built cmp xs x add zs) : zs = ys := by
  obtain ⟨i, flag, pos, result⟩ := a
  obtain ⟨j, seen, found, other⟩ := b
  cases Option.some.inj (pos.symm.trans found)
  by_cases same : add = flag
  · rw [ite_eq_left same] at result other; exact other.trans result.symm
  · rw [ite_eq_right same] at result other; exact unique result _ other

private theorem copyTurn (add : Bool) : if add then Code.AddTurn false else Code.KeepTurn true := by
  cases add
  · exact Code.rebuild.2.1 true
  · exact Code.build.2.1 false

private theorem suffix (add x) (xs : Rows) : Appends add x none xs xs := by
  induction xs with
  | nil => exact .done (fun _ => Code.build.2.2 false)
  | cons e _ ih => exact .copy e (copyTurn _) ih

private theorem prefixTurns (add x) (l : Rows) {r ys}
    (rest : Appends add x (some 0) r ys) :
    Appends add x (some l.length) (l ++ r) (l ++ ys) := by
  induction l with
  | nil => exact rest
  | cons e _ ih => exact .before e (copyTurn _) ih

-- The same position returned by the search determines the copy count.
-- After the gap or skipped slot, all remaining turns are plain copies.
theorem build {add} (split : Cut c cmp xs x (write add))
    (unit : ∀ b, lookup x xs = some b → b = []) :
    Built cmp xs x add (edit cmp x (write add) xs) := by
  obtain ⟨l,r,pos,old,new,_,_⟩ := split
  refine ⟨_, _, pos, ?_⟩
  rw [new]
  cases h : lookup x xs with
  | none =>
    rw [h] at old
    cases add with
    | false => exact old.symm
    | true =>
      rw [old]
      apply prefixTurns true x l
      cases r with
      | nil => exact .last rfl (Code.build.2.2 true)
      | cons e es => exact .insert e rfl (Code.build.2.1 true) (suffix _ _ _)
  | some b =>
    rw [h] at old
    cases unit b h
    cases add with
    | true => exact old.symm
    | false =>
      rw [old]
      exact prefixTurns false x l (.skip _ rfl (Code.rebuild.2.1 false) (suffix _ _ _))

theorem edits : Edits := by
  constructor
  · intro c v key value d after xs k x raw adding tree keys vals valid frame unit serialize
    have sorted := groupOrder keys valid k
    obtain ⟨asc, get⟩ := MapProof.ordered_edit vals sorted x (write adding)
    have split := cut vals sorted x (write adding)
    have built := build split unit
    have pub := publish keys valid frame asc (serialize _ built)
    refine ⟨route _ _ _ _ _, returns adding tree d (lookup k xs) x _,
      built, fun _ other => deterministic built other, split, physical vals _ _ _, pub, ?_,
      count (MapProof.edit_count vals sorted _ _) pub.balance, ?_⟩
    · cases adding <;> exact existsRow vals sorted x
    · intro y
      rw [pub.read, ← existsRow vals asc, ← existsRow vals sorted]
      unfold hit
      rw [get]
      by_cases eq : y = x
      · rw [ite_eq_left eq, ite_eq_left eq]; cases adding <;> simp [write]
      · rw [ite_eq_right eq, ite_eq_right eq]
  · intro c v key d after xs k keys valid frame
    have pub := publish keys valid frame (ys := []) (raw := []) .nil
      (fun ne => False.elim (ne rfl))
    have bal : total after (edit key k none xs) = total d xs - (group d xs k).length :=
      (Nat.sub_eq_of_eq_add pub.balance.symm).symm
    refine ⟨?_, pub, ?_, bal⟩
    · cases lookup k xs with
      | none => exact Code.takeMissing
      | some => exact ⟨Code.takeInline, Code.takeTree⟩
    · rw [bal]; unfold group
      cases lookup k xs with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some => exact ⟨rfl, rfl, rfl⟩

end Ordered.Multimap
