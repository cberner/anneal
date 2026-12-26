-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafBase

@[expose] public section

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

structure Args where
  accessor : Val
  accessorTag : TbTagVal
  query : Val
  queryTag : TbTagVal

structure Frame where
  entry : Nat
  fixed : Bool
  link : Link
  args : Args

noncomputable abbrev Frame.prog (a : Frame) := entryProgForBody program a.entry
abbrev Frame.positionId (a : Frame) := if a.fixed then 16 else 15
abbrev Frame.findId (a : Frame) := if a.fixed then 13 else 12

-- Use one common layout for the two monomorphisations. The slots from
-- 3 through 25 include the search bounds and the per-iteration scratch.
abbrev Args.locals (a : Args) (x : LocalSlot) (middle : List LocalSlot)
    (scratch : LocalSlot := dead) :=
  x :: live a.accessor :: live a.query :: (middle ++
    [unset, dead, unset, dead, dead, dead, dead, dead, dead, dead, dead, dead,
     dead, dead, unset] ++ assertEqSlots ++ [scratch] ++ assertEqCopies)

abbrev Args.tags (a : Args) (out : TbTagVal := .none) (key : TbTagVal := .none) :=
  out :: a.accessorTag :: a.queryTag :: List.replicate 11 .none ++
    (key :: List.replicate 37 .none)

abbrev blank (l h : LocalSlot) : List LocalSlot :=
  [l, h, dead, unit, unit, dead, dead, dead, dead, dead, dead,
   dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]

abbrev Frame.head (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.positionId 2 0
    (a.args.locals unset (blank (word lo) (word hi))) a.args.tags

abbrev Frame.exit (a : Frame) (s : StateTb) (r : Nat × Bool) :=
  a.link.atPc s a.positionId 19 0
    (a.args.locals (live (pairVal r.1 r.2))
      [dead, dead, dead, dead, unit, dead, dead, dead, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset])
    (a.args.tags pairTag)

abbrev Frame.atGuard (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.positionId 2 5
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, word lo, word hi, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]) a.args.tags

abbrev Frame.guarded (a : Frame) (s : StateTb) (lo hi : Nat) (test : Bool) :=
  a.link.atPc s a.positionId 2 6
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, flag test, unset, unset, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]) a.args.tags

abbrev Frame.branch (a : Frame) (s : StateTb) (lo hi b : Nat) :=
  a.link.atPc s a.positionId b 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, unset, unset, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]) a.args.tags

abbrev Frame.atMid (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.positionId 3 7
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, unset, word lo, word hi,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]) a.args.tags

abbrev Frame.probe (a : Frame) (s : StateTb) (lo hi mid : Nat) :=
  a.link.atPc s a.positionId 4 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, word mid, unset, unset,
       dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]) a.args.tags

abbrev Frame.key (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val) (t : TbTagVal) :=
  a.link.atPc s a.positionId 5 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, word mid, dead, dead,
       live v, unset, unset, dead, dead, dead, unset, dead, unset, dead, dead, unset])
    (a.args.tags .none t)

abbrev Frame.compared (a : Frame) (s : StateTb) (lo hi mid : Nat)
    (v : Val) (t : TbTagVal) (ord : OrderingVal) :=
  a.link.atPc s a.positionId 6 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, word mid, dead, dead,
       live v, dead, dead, live (.ordering ord), unset, unset, unset, dead, unset, dead, dead, unset])
    (a.args.tags .none t)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

theorem probe_copy (a : Frame) (s : StateTb) (lo hi : Nat)
    (lower : lo ≤ 65535) (upper : hi ≤ 65535) :
    Steps a.prog (a.head s lo hi) (a.atGuard s lo hi) := by
  unfold Frame.head Frame.atGuard Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt (x := usize lo) (tag := .none) rfl rfl rfl rfl rfl rfl rfl (small lower) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt (x := usize hi) (tag := .none) rfl rfl rfl rfl rfl rfl rfl (small upper) rfl rfl rfl rfl))

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

theorem eval_guard (a : Frame) (s : StateTb) (lo hi : Nat) (v : Bool)
    (e : evalBinOp .lt (usize lo) (usize hi) = .ok (.bool v)) :
    Steps a.prog (a.atGuard s lo hi) (a.guarded s lo hi v) := by
  unfold Frame.atGuard Frame.guarded Frame.positionId
  cases a.fixed <;> exact Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl e) rfl rfl rfl rfl rfl)

theorem take_guard (a : Frame) (s : StateTb) (lo hi : Nat) (v : Bool) :
    Steps a.prog (a.guarded s lo hi v) (a.branch s lo hi (if v then 3 else 13)) := by
  unfold Frame.guarded Frame.branch Frame.positionId
  cases a.fixed <;> cases v <;> exact Steps.one rfl

theorem guardMoves (a : Frame) (s : StateTb) {lo hi : Nat} {ks : List Bytes}
    (range : lo ≤ hi) (upper : hi ≤ ks.length) (count : ks.length ≤ 65535) :
    Steps a.prog (a.head s lo hi) (a.branch s lo hi (if lo < hi then 3 else 13)) := by
  have check := exec_guard (r := (lo, false)) (lo := lo) (hi := hi)
    ⟨Nat.le_refl _, range, (fun h => by cases h), upper⟩ count
  have le := Nat.le_trans upper count
  apply Steps.thenDo (probe_copy a s lo hi (Nat.le_trans range le) le)
  apply Steps.thenDo (eval_guard a s lo hi _ check)
  have h := take_guard a s lo hi (decide (lo < hi))
  cases Nat.lt_or_ge lo hi with
  | inl gt =>
    rw [decide_eq_true gt] at h ⊢
    rw [ite_eq_left gt]
    exact h
  | inr ge =>
    rw [decide_eq_false (Nat.not_lt_of_le ge)] at h ⊢
    rw [ite_eq_right (Nat.not_lt_of_le ge)]
    exact h

theorem to_mid (a : Frame) (s : StateTb) (lo hi : Nat)
    (lower : lo ≤ 65535) (upper : hi ≤ 65535) :
    Steps a.prog (a.branch s lo hi 3) (a.atMid s lo hi) := by
  unfold Frame.branch Frame.atMid Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small lower) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (small upper) rfl rfl rfl rfl))

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

abbrev Frame.arm (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (ord : OrderingVal) (b : Nat) :=
  a.link.atPc s a.positionId b 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, word mid, dead, dead,
       live v, dead, dead, live (.ordering ord), dead, dead, unset, dead, unset, dead, dead, unset])
    (a.args.tags .none t)

def dispatch : OrderingVal → Nat
  | .less => 10
  | .equal => 9
  | .greater => 8

theorem order_jump (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (ord : OrderingVal) :
    Steps a.prog (a.compared s lo hi mid v t ord)
      (a.arm s lo hi mid v t ord (dispatch ord)) := by
  unfold Frame.compared Frame.arm Frame.positionId
  cases a.fixed <;> cases ord <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem follow_less (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (fit : mid ≤ 65535) :
    Steps a.prog (a.compared s lo hi mid v t .less) (a.head s lo mid) := by
  apply Steps.thenDo (order_jump a s lo hi mid v t .less)
  unfold Frame.arm Frame.head Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

theorem validPair {n : Nat} (fit : n ≤ 65535) (hit : Bool) :
    checkValV2 (pairVal n hit) pair = true := by
  change (checkValV2 (usize n) uint && true) = true
  rw [small fit]
  rfl

theorem pair_ops {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    {s : StateTb} {ops : List Operand} {n : Nat} {hit : Bool} (fit : n ≤ 65535)
    (read : evalArgOperandsTb tys ls ts s ops =
      .ok ([(uint, usize n), (.bool, .bool hit)], [.none, .none], ls', ts', s)) :
    evalRvalueTb {} (some 0) tys ls ts s pair (.aggregateTuple ops) [] =
      .ok (pairVal n hit, pairTag, ls', ts', s) := by
  dsimp only [evalRvalueTb, pair]
  rw [read]
  change (if !(checkValV2 (usize n) uint && true) then
    Except.error FaultKind.unsupported else
    .ok (pairVal n hit, pairTag, ls', ts', s)) = _
  rw [small fit]
  rfl

theorem follow_equal (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (fit : mid ≤ 65535) :
    Steps a.prog (a.compared s lo hi mid v t .equal) (a.exit s (mid, true)) := by
  apply Steps.thenDo (order_jump a s lo hi mid v t .equal)
  unfold Frame.arm Frame.exit Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (pair_ops (hit := true) fit rfl) (validPair fit true) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem follow_greater (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (fit : mid + 1 ≤ 65535)
    (inc : evalBinOp .addWithOverflow (usize mid) (usize 1) =
      .ok (pairVal (mid + 1) false)) :
    Steps a.prog (a.compared s lo hi mid v t .greater)
      (a.head s (mid + 1) hi) := by
  apply Steps.thenDo (order_jump a s lo hi mid v t .greater)
  unfold Frame.arm Frame.head Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl
      (small (Nat.le_of_succ_le fit)) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr rfl) rfl rfl inc) (validPair fit false) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

private abbrev clearGuard (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.positionId 13 5
    (a.args.locals unset ((blank (word lo) (word hi)).set 5 unset)) a.args.tags

private abbrev remaining (lo hi : Nat) :=
  (blank (word lo) (word hi)).set 3 dead

private abbrev skipDebug (a : Frame) (s : StateTb) (lo hi : Nat) :=
  let ls := [unset,live a.args.accessor,live a.args.query] ++ remaining lo hi ++
    [unset, dead, unset, unit, flag false, dead, dead, dead, dead, dead, dead, dead,
     dead, dead, unset] ++ assertEqSlots ++ [dead] ++ assertEqCopies
  a.link.atPc s a.positionId 13 10 ls a.args.tags

private abbrev exhausted (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.positionId 18 2 (a.args.locals unset (remaining lo hi)) a.args.tags

private theorem discard (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog (a.branch s lo hi 13) (clearGuard a s lo hi) := by
  unfold Frame.branch clearGuard Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

-- The debug check is behind a literal-false switch in this capture.
private theorem debug_flag (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog (a.branch s lo hi 13) (skipDebug a s lo hi) := by
  refine Steps.thenDo (discard a s lo hi) ?_
  unfold clearGuard skipDebug Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt (x := .bool false) (tag := .none) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl))

private theorem drain (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog (a.branch s lo hi 13) (exhausted a s lo hi) := by
  refine Steps.thenDo (debug_flag a s lo hi) ?_
  unfold skipDebug exhausted Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem miss (a : Frame) (s : StateTb) (lo hi : Nat) (fit : lo ≤ 65535) :
    Steps a.prog (a.branch s lo hi 13) (a.exit s (lo, false)) := by
  refine Steps.thenDo (drain a s lo hi) ?_
  unfold exhausted Frame.exit Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (pair_ops (hit := false) fit rfl) (validPair fit false) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

theorem midpoint (a : Frame) (s : StateTb) (lo hi : Nat) (running : lo < hi) (fit : hi ≤ 65535) :
    Steps a.prog (a.atMid s lo hi) (a.probe s lo hi (Nat.div (lo + hi) 2)) := by
  let st := a.atMid s lo hi
  have small' := small (Nat.le_trans (Nat.le_of_lt (midpoint_bounds running).2) fit)
  change Steps a.prog st (a.probe st lo hi (Nat.div (lo + hi) 2))
  unfold st Frame.atMid Frame.probe Frame.positionId
  cases a.fixed <;> refine Steps.one (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (midpointResult _ running fit) ?_) <;>
    (apply write_at small' <;> rfl)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

structure Context where
  frame : Frame
  ord : KeyOrder
  query : Bytes
  keys : List Bytes
  bound : keys.length ≤ 65535
  ready : StateTb → Prop
  slice : StateTb → Val → TbTagVal → Bytes → Prop

structure Calls (c : Context) : Prop where
  key : ∀ {s lo hi mid bytes}, c.ready s →
    lo ≤ mid → mid < hi → hi ≤ c.keys.length → readAt c.keys mid = some bytes →
    ∃ s' v t, Steps c.frame.prog (c.frame.probe s lo hi mid)
        (c.frame.key s' lo hi mid v t) ∧
      c.ready s' ∧ c.slice s' v t bytes
  compare : ∀ {s lo hi mid bytes v t}, c.ready s →
    lo ≤ mid → mid < hi → hi ≤ c.keys.length → c.slice s v t bytes →
    ∃ s', Steps c.frame.prog (c.frame.key s lo hi mid v t)
        (c.frame.compared s' lo hi mid v t (order c.ord c.query bytes)) ∧
      c.ready s'

private theorem finish {c : Context} {s : StateTb} {lo hi : Nat} {r : Nat × Bool}
    (run : Steps c.frame.prog (c.frame.head s lo hi) (c.frame.branch s lo hi 13))
    (ok : c.ready s) (fit : lo ≤ 65535)
    (he : some (lo, false) = some r) :
    ∃ s', Steps c.frame.prog (c.frame.head s lo hi) (c.frame.exit s' r) ∧ c.ready s' := by
  rw [← Option.some.inj he]
  exact ⟨s, Steps.thenDo run (miss _ _ _ _ fit), ok⟩

theorem loop_exact {c : Context} (spec : Calls c)
    (fuel : Nat) {lo hi : Nat} {r : Nat × Bool} {s : StateTb}
    (ok : c.ready s) (range : lo ≤ hi) (upper : hi ≤ c.keys.length)
    (answer : loop c.ord c.query c.keys fuel lo hi = some r) :
    ∃ s', Steps c.frame.prog (c.frame.head s lo hi) (c.frame.exit s' r) ∧ c.ready s' := by
  induction fuel generalizing s lo hi with
  | zero =>
    have guard := guardMoves c.frame s range upper c.bound
    rw [loop] at answer
    cases Nat.lt_or_ge lo hi with
    | inl lt => rw [ite_eq_left lt] at answer; cases answer
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_le ge)] at guard answer
      exact finish guard ok (Nat.le_trans range (Nat.le_trans upper c.bound)) answer
  | succ fuel ih =>
    have guard := guardMoves c.frame s range upper c.bound
    have hi_fit := Nat.le_trans upper c.bound
    have lo_fit := Nat.le_trans range hi_fit
    rw [loop] at answer
    cases Nat.lt_or_ge lo hi with
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_le ge)] at guard answer
      exact finish guard ok lo_fit answer
    | inl lt =>
      rw [ite_eq_left lt] at guard answer
      let a := c.frame
      let mid := Nat.div (lo + hi) 2
      let ⟨low, high⟩ := midpoint_bounds lt
      have succ : mid + 1 ≤ 65535 := Nat.le_trans (Nat.succ_le_of_lt high) hi_fit
      let ⟨_, ⟨k, key⟩, add⟩ := exec_probe (r := (lo, false))
        ⟨Nat.le_refl _, range, (fun h => by cases h), upper⟩ c.bound lt s.mem
      have atMid := Steps.thenDo guard (to_mid a s lo hi lo_fit hi_fit)
      have started := Steps.thenDo atMid (midpoint a s lo hi lt hi_fit)
      let ⟨st, v, t, go, live, slice⟩ := spec.key ok low high upper key
      let ⟨u, compare, ready⟩ := spec.compare live low high upper slice
      have checked := Steps.thenDo started (Steps.thenDo go compare)
      dsimp only at answer
      rw [key] at answer
      dsimp only at answer
      unfold order at checked
      cases left : c.ord.lt c.query k with
      | true =>
        rw [ite_bool_true left] at answer checked
        let ⟨s', tail, done⟩ := ih ready low (Nat.le_trans (Nat.le_of_lt high) upper) answer
        exact ⟨s', Steps.thenDo checked (Steps.thenDo
          (follow_less a u lo hi mid v t (Nat.le_of_succ_le succ)) tail), done⟩
      | false =>
        rw [ite_bool_false left] at answer checked
        cases right : c.ord.lt k c.query with
        | true =>
          rw [ite_bool_true right] at answer checked
          let ⟨s', tail, done⟩ := ih ready (Nat.succ_le_of_lt high) upper answer
          exact ⟨s', Steps.thenDo checked (Steps.thenDo
            (follow_greater a u lo hi mid v t succ add) tail), done⟩
        | false =>
          rw [ite_bool_false right] at answer checked
          rw [← Option.some.inj answer]
          exact ⟨u, Steps.thenDo checked (follow_equal a u lo hi mid v t
            (Nat.le_of_succ_le succ)), ready⟩

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

abbrev Args.initial (a : Args) (x y z : LocalSlot) :=
  a.locals unset [x, y, z, dead, unit, dead, dead, dead, dead, dead, dead,
    dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]

abbrev Args.inputs (a : Args) := [a.accessor, a.query]

abbrev Frame.positionBegin (a : Frame) (s : StateTb) :=
  a.link.atPc s a.positionId 0 0 (a.args.initial dead dead dead) a.args.tags

abbrev Frame.count (a : Frame) (s : StateTb) :=
  a.link.atPc s a.positionId 0 4 (a.args.initial (word 0) unset unset) a.args.tags

abbrev Frame.counted (a : Frame) (s : StateTb) (n : Nat) :=
  a.link.atPc s a.positionId 1 0 (a.args.initial (word 0) (word n) unset) a.args.tags

theorem setup (a : Frame) (s : StateTb) :
    Steps a.prog (a.positionBegin s) (a.count s) := by
  unfold Frame.positionBegin Frame.count Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem counted (a : Frame) (s : StateTb) (n : Nat) :
    Steps a.prog (a.counted s n) (a.head s 0 n) := by
  unfold Frame.counted Frame.head Frame.positionId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

def CountCall (c : Context) : Prop :=
  ∀ {s}, c.ready s → ∃ s', Steps c.frame.prog (c.frame.count s)
    (c.frame.counted s' c.keys.length) ∧ c.ready s'

theorem position_exact {c : Context} (spec : Calls c) (count : CountCall c)
    (sorted : Sorted c.ord c.keys) {s : StateTb} (ok : c.ready s) :
    ∃ s', Steps c.frame.prog (c.frame.positionBegin s)
      (c.frame.exit s' (rank c.ord c.query c.keys)) ∧ c.ready s' := by
  let ⟨u, start, live⟩ := count ok
  let ⟨t, run, ready⟩ := loop_exact spec 16 live (Nat.zero_le _) (Nat.le_refl _)
    (position_correct sorted c.bound c.query)
  exact ⟨t, Steps.thenDo (setup _ _) (Steps.thenDo start
    (Steps.thenDo (counted _ _ _) run)), ready⟩

theorem init3 (a : Args) :
    initLocalsLoop body_15 a.inputs 0 body_15.locals = a.initial dead dead dead := by rfl

theorem init4 (a : Args) :
    initLocalsLoop body_16 a.inputs 0 body_16.locals = a.initial dead dead dead := by rfl

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

abbrev Frame.findBegin (a : Frame) (s : StateTb) :=
  a.link.atPc s a.findId 0 0
    [unset, live a.args.accessor, live a.args.query, dead, dead, dead, dead, dead, dead, dead]
    [.none, a.args.accessorTag, a.args.queryTag, .none, .none, .none, .none, .none, .none, .none]

abbrev Frame.positioned (a : Frame) (s : StateTb) (r : Nat × Bool) :=
  a.link.atPc s a.findId 1 0
    [unset, live a.args.accessor, live a.args.query, dead, dead,
     live (pairVal r.1 r.2), unset, unset, dead, dead]
    [.none, a.args.accessorTag, a.args.queryTag, .none, .none, pairTag, .none, .none, .none, .none]

abbrev Frame.test (a : Frame) (s : StateTb) (i : Nat) (hit : Bool) :=
  a.link.atPc s a.findId 1 10
    [unset, live a.args.accessor, live a.args.query, word i, flag hit, dead, dead, dead, flag hit, dead]
    [.none, a.args.accessorTag, a.args.queryTag, .none, .none, .none, .none, .none, .none, .none]

abbrev resultTag : Option Nat → TbTagVal
  | none => .none
  | some _ => .some .none

abbrev Frame.returned (a : Frame) (s : StateTb) (r : Option Nat) :=
  a.link.atPc s a.findId 4 3
    [live (.optionVal (r.map usize)), live a.args.accessor, live a.args.query,
     dead, dead, dead, dead, dead, dead, dead]
    [resultTag r, a.args.accessorTag, a.args.queryTag, .none, .none, .none, .none, .none, .none, .none]

private abbrev indexRead (a : Frame) (s : StateTb) (n : Nat) (hit : Bool) :=
  a.link.atPc s a.findId 1 5
    [unset, live a.args.accessor, live a.args.query, word n, dead,
     live (pairVal n hit), dead, dead, dead, dead]
    [.none, a.args.accessorTag, a.args.queryTag, .none, .none, pairTag, .none, .none, .none, .none]

private theorem read_index (a : Frame) (s : StateTb) (n : Nat) (hit : Bool) (fit : n ≤ 65535) :
    Steps a.prog (a.positioned s (n, hit)) (indexRead a s n hit) := by
  unfold Frame.positioned indexRead Frame.findId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl))

theorem positioned (a : Frame) (s : StateTb) (n : Nat) (hit : Bool) (fit : n ≤ 65535) :
    Steps a.prog (a.positioned s (n, hit)) (a.test s n hit) := by
  refine Steps.thenDo (read_index a s n hit fit) ?_
  unfold indexRead Frame.test Frame.findId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt (x := .bool hit) (tag := .none) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt (x := .bool hit) (tag := .none) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl))

theorem find_miss (a : Frame) (s : StateTb) (n : Nat) :
    Steps a.prog (a.test s n false) (a.returned s none) := by
  unfold Frame.test Frame.returned Frame.findId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

abbrev hitLocals (a : Frame) (n : Nat) (last : LocalSlot) :=
  [unset, live a.args.accessor, live a.args.query, word n, flag true, dead, dead, dead, unset, last]

abbrev hitTags (a : Frame) : List TbTagVal :=
  [.none, a.args.accessorTag, a.args.queryTag, .none, .none, .none, .none, .none, .none, .none]

theorem hit_value (a : Frame) {s : StateTb} {n : Nat} (fit : n ≤ 65535) :
    evalRvalueTb {} (some 0) body_12.locals (hitLocals a n (word n)) (hitTags a) s
      (.option uint) (.aggregateOption 1 uint (some (.move (localPlace 9)))) [] =
      .ok (.optionVal (some (usize n)), .some .none, hitLocals a n unset, hitTags a, s) := by
  change (if !true || !checkValV2 (usize n) uint then Except.error FaultKind.unsupported else
    .ok (Val.optionVal (some (usize n)), TbTagVal.some .none, hitLocals a n unset, hitTags a, s)) = _
  rw [small fit]
  rfl

theorem find_hit (a : Frame) (s : StateTb) (n : Nat) (fit : n ≤ 65535) :
    Steps a.prog (a.test s n true) (a.returned s (some n)) := by
  have valid : checkValV2 (.optionVal (some (usize n))) (.option uint) = true := small fit
  unfold Frame.test Frame.returned Frame.findId
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl (hit_value a fit) valid rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

private theorem rank_fit (ord : KeyOrder) (q : Bytes) (ks : List Bytes) :
    (rank ord q ks).1 ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [rank]
    cases ord.lt k q with
    | false => exact Nat.zero_le _
    | true => exact Nat.succ_le_succ ih

theorem find_result (a : Frame) (s : StateTb) (r : Nat × Bool) (fit : r.1 ≤ 65535) :
    Steps a.prog (a.positioned s r) (a.returned s (found r)) := by
  cases r with
  | mk n b =>
    apply Steps.thenDo (positioned a s n b fit)
    cases b with
    | false => exact find_miss _ _ _
    | true => exact find_hit _ _ _ fit

/-- The call and return obligations are separate from the executions of the
two Rust bodies. In particular neither obligation assumes how a search ends. -/
structure PositionBoundary (a : Frame) (c : Context) (s : StateTb) (post : StateTb → Prop) : Prop where
  prog : c.frame.prog = a.prog
  enter : ∃ u, Steps a.prog (a.findBegin s) (c.frame.positionBegin u) ∧ c.ready u
  leave : ∀ (v : StateTb) (r : Nat × Bool), c.ready v → r.1 ≤ 65535 →
    ∃ t, Steps a.prog (c.frame.exit v r) (a.positioned t r) ∧ post t

theorem find_key_exact {c : Context} (spec : Calls c) (count : CountCall c)
    {a : Frame} {s : StateTb} {post : StateTb → Prop} (call : PositionBoundary a c s post)
    {xs : List Entry}
    (sorted : Ascending c.ord xs) (data : c.keys = keys xs) :
    ∃ t i, Steps a.prog (a.findBegin s) (a.returned t i) ∧ post t ∧
      findKey c.ord c.query xs = some i ∧ valueAt xs i = some (lookup c.ord c.query xs) := by
  have ordered : Sorted c.ord c.keys := by rw [data]; exact keys_sorted sorted
  let ⟨u, init, ready⟩ := call.enter
  let ⟨v, loopRun, live⟩ := position_exact spec count ordered ready
  rw [call.prog] at loopRun
  have fit := Nat.le_trans (rank_fit c.ord c.query c.keys) c.bound
  let ⟨t, resume, post'⟩ := call.leave v _ live fit
  let i := found (rank c.ord c.query c.keys)
  have result : findKey c.ord c.query xs = some i := by
    unfold findKey
    rw [← data, position_correct ordered c.bound]
    rfl
  have map := rank_lookup sorted c.query
  rw [← data] at map
  exact ⟨t, i, Steps.thenDo init (Steps.thenDo loopRun (Steps.thenDo resume
    (find_result a t _ fit))), post', result, map⟩

end Search
