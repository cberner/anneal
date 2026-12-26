-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search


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
abbrev Frame.id (a : Frame) := if a.fixed then 2 else 1

-- Slots 3 to 21 hold the loop bounds, guard, midpoint and key probe.
-- Slots 24 to 28 are used for child_page on an equality hit, slots
-- 54 to 58 for the final child_page call on exhaustion.
abbrev Args.locals (a : Args) (out : LocalSlot) (middle : List LocalSlot)
    (hit : List LocalSlot := List.replicate 5 dead)
    (miss : List LocalSlot := List.replicate 5 dead) :=
  out :: live a.accessor :: live a.query :: (middle ++ [dead,unset] ++ hit ++
    [dead,unset,unset,dead,unset,
     dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,
     unset] ++ assertEqSlots ++ miss ++ assertEqCopies)

abbrev Args.tags (a : Args) (out : TbTagVal := .none) (key : TbTagVal := .none) :=
  out :: a.accessorTag :: a.queryTag :: List.replicate 14 .none ++
    (key :: List.replicate 43 .none)

abbrev blank (l h : LocalSlot) : List LocalSlot :=
  [l,h,dead,unit,unit,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,
   dead,dead,unset]

abbrev Frame.head (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.id 2 0 (a.args.locals unset (blank (word lo) (word hi))) a.args.tags

abbrev answer (i : Nat) (v : Val) := Val.tuple [usize i,v]
abbrev answerTag (t : TbTagVal) := TbTagVal.seq [.none,t]
abbrev Args.ended (a : Args) (i : Nat) (v : Val) :=
  a.locals (live (answer i v))
    [dead,dead,dead,dead,unit,dead,dead,dead,dead,dead,dead,dead,dead,dead,
     dead,dead,dead,dead,unset]

abbrev Frame.exit (a : Frame) (s : StateTb) (i : Nat) (v : Val) (t : TbTagVal) :=
  a.link.atPc s a.id 24 0 (a.args.ended i v) (a.args.tags (answerTag t))

abbrev Frame.atGuard (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.id 2 5
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, word lo, word hi, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, dead, unset]) a.args.tags

abbrev Frame.guarded (a : Frame) (s : StateTb) (lo hi : Nat) (test : Bool) :=
  a.link.atPc s a.id 2 6
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, flag test, unset, unset, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, dead, unset]) a.args.tags

abbrev Frame.branch (a : Frame) (s : StateTb) (lo hi b : Nat) :=
  a.link.atPc s a.id b 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, unset, unset, dead, dead, dead,
       dead, dead, dead, dead, dead, dead, dead, unset]) a.args.tags

abbrev Frame.atMid (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.id 3 7
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, unset, word lo, word hi,
       dead, dead, dead, dead, dead, dead, dead, unset]) a.args.tags

abbrev Frame.probe (a : Frame) (s : StateTb) (lo hi mid : Nat) :=
  a.link.atPc s a.id 4 0
    (a.args.locals unset
      [word lo, word hi, dead, unit, unit, unset, dead, dead, word mid, unset, unset,
       dead, dead, dead, dead, dead, dead, dead, unset]) a.args.tags

abbrev Frame.compared (a : Frame) (s : StateTb) (lo hi mid : Nat)
    (v : Val) (t : TbTagVal) (ord : OrderingVal) :=
  a.link.atPc s a.id 7 0
    (a.args.locals unset
      [word lo,word hi,dead,unit,unit,unset,dead,dead,word mid,dead,dead,
        live (.ordering ord),unset,unset,live v,dead,dead,dead,unset])
    (a.args.tags .none t)

abbrev Frame.arm (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (ord : OrderingVal) (b : Nat) :=
  a.link.atPc s a.id b 0
    (a.args.locals unset
      [word lo,word hi,dead,unit,unit,unset,dead,dead,word mid,dead,dead,
        live (.ordering ord),dead,dead,live v,dead,dead,dead,unset])
    (a.args.tags .none t)

theorem probe_copy (a : Frame) (s : StateTb) (lo hi : Nat)
    (lower : lo ≤ 65535) (upper : hi ≤ 65535) :
    Steps a.prog (a.head s lo hi) (a.atGuard s lo hi) := by
  unfold Frame.head Frame.atGuard Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt (x := usize lo) (tag := .none) rfl rfl rfl rfl rfl rfl rfl (small lower) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt (x := usize hi) (tag := .none) rfl rfl rfl rfl rfl rfl rfl (small upper) rfl rfl rfl rfl))

theorem eval_guard (a : Frame) (s : StateTb) (lo hi : Nat) (v : Bool)
    (e : evalBinOp .lt (usize lo) (usize hi) = .ok (.bool v)) :
    Steps a.prog (a.atGuard s lo hi) (a.guarded s lo hi v) := by
  unfold Frame.atGuard Frame.guarded Frame.id
  cases a.fixed <;> exact Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl e) rfl rfl rfl rfl rfl)

theorem take_guard (a : Frame) (s : StateTb) (lo hi : Nat) (v : Bool) :
    Steps a.prog (a.guarded s lo hi v) (a.branch s lo hi (if v then 3 else 16)) := by
  unfold Frame.guarded Frame.branch Frame.id
  cases a.fixed <;> cases v <;> exact Steps.one rfl

theorem guardMoves (a : Frame) (s : StateTb) {lo hi : Nat} {ks : List Bytes}
    (range : lo ≤ hi) (upper : hi ≤ ks.length) (count : ks.length ≤ 65535) :
    Steps a.prog (a.head s lo hi) (a.branch s lo hi (if lo < hi then 3 else 16)) := by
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
  unfold Frame.branch Frame.atMid Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (small lower) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (small upper) rfl rfl rfl rfl))

theorem midpoint (a : Frame) (s : StateTb) (lo hi : Nat) (running : lo < hi) (fit : hi ≤ 65535) :
    Steps a.prog (a.atMid s lo hi) (a.probe s lo hi (Nat.div (lo + hi) 2)) := by
  let st := a.atMid s lo hi
  have small' := small (Nat.le_trans (Nat.le_of_lt (midpoint_bounds running).2) fit)
  change Steps a.prog st (a.probe st lo hi (Nat.div (lo + hi) 2))
  unfold st Frame.atMid Frame.probe Frame.id
  cases a.fixed <;> refine Steps.one (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (midpointResult _ running fit) ?_) <;>
    (apply write_at small' <;> rfl)

def dispatch : OrderingVal → Nat
  | .less => 11
  | .equal => 10
  | .greater => 9

theorem order_jump (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (ord : OrderingVal) :
    Steps a.prog (a.compared s lo hi mid v t ord)
      (a.arm s lo hi mid v t ord (dispatch ord)) := by
  unfold Frame.compared Frame.arm Frame.id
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
  unfold Frame.arm Frame.head Frame.id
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

theorem validPair {n : Nat} (fit : n ≤ 65535) (hit : Bool) :
    checkValV2 (pairVal n hit) pair = true := by
  change (checkValV2 (usize n) uint && true) = true
  rw [small fit]
  rfl

theorem follow_greater (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val)
    (t : TbTagVal) (fit : mid + 1 ≤ 65535)
    (inc : evalBinOp .addWithOverflow (usize mid) (usize 1) =
      .ok (pairVal (mid + 1) false)) :
    Steps a.prog (a.compared s lo hi mid v t .greater)
      (a.head s (mid + 1) hi) := by
  apply Steps.thenDo (order_jump a s lo hi mid v t .greater)
  unfold Frame.arm Frame.head Frame.id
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

inductive Stop where
  | hit (lo hi mid : Nat) (v : Val) (t : TbTagVal)
  | miss (lo hi : Nat)

abbrev Stop.index : Stop → Nat
  | .hit _ _ i _ _ | .miss i _ => i

abbrev Stop.atExit (stop : Stop) (a : Frame) (s : StateTb) :=
  match stop with
  | .hit lo hi mid v t => a.arm s lo hi mid v t .equal 10
  | .miss lo hi => a.branch s lo hi 16

structure Context where
  frame : Frame
  ord : KeyOrder
  query : Bytes
  keys : List Bytes
  bound : keys.length ≤ 65535
  ready : StateTb → Prop
  child : Nat → Val → TbTagVal → Prop

structure Calls (c : Context) : Prop where
  probe : ∀ {s lo hi mid key}, c.ready s →
    lo ≤ mid → mid < hi → hi ≤ c.keys.length → readAt c.keys mid = some key →
    ∃ u v t, Steps c.frame.prog (c.frame.probe s lo hi mid)
      (c.frame.compared u lo hi mid v t (order c.ord c.query key)) ∧ c.ready u
  selectChild : ∀ {s} (stop : Stop), c.ready s → stop.index ≤ c.keys.length →
    ∃ u v t, Steps c.frame.prog (stop.atExit c.frame s) (c.frame.exit u stop.index v t) ∧
      c.ready u ∧ c.child stop.index v t

private theorem finish {c : Context} {s : StateTb} {lo hi : Nat} {r : Nat × Bool}
    (spec : Calls c)
    (run : Steps c.frame.prog (c.frame.head s lo hi) (c.frame.branch s lo hi 16))
    (ok : c.ready s) (fit : lo ≤ c.keys.length)
    (he : some (lo,false) = some r) :
    ∃ u v t, Steps c.frame.prog (c.frame.head s lo hi) (c.frame.exit u r.1 v t) ∧
      c.ready u ∧ c.child r.1 v t := by
  rw [← Option.some.inj he]
  let ⟨u,v,t,selection,ready,child⟩ := spec.selectChild (.miss lo hi) ok fit
  exact ⟨u,v,t,Steps.thenDo run selection,ready,child⟩

theorem loop_exact {c : Context} (spec : Calls c)
    (fuel : Nat) {lo hi : Nat} {r : Nat × Bool} {s : StateTb}
    (ok : c.ready s) (range : lo ≤ hi) (upper : hi ≤ c.keys.length)
    (answer : loop c.ord c.query c.keys fuel lo hi = some r) :
    ∃ u v t, Steps c.frame.prog (c.frame.head s lo hi) (c.frame.exit u r.1 v t) ∧
      c.ready u ∧ c.child r.1 v t := by
  induction fuel generalizing s lo hi with
  | zero =>
    have guard := guardMoves c.frame s range upper c.bound
    rw [loop] at answer
    cases Nat.lt_or_ge lo hi with
    | inl lt => rw [ite_eq_left lt] at answer; cases answer
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_le ge)] at guard answer
      exact finish spec guard ok (Nat.le_trans range upper) answer
  | succ fuel ih =>
    have guard := guardMoves c.frame s range upper c.bound
    have hi_fit := Nat.le_trans upper c.bound
    have lo_fit := Nat.le_trans range hi_fit
    rw [loop] at answer
    cases Nat.lt_or_ge lo hi with
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_le ge)] at guard answer
      exact finish spec guard ok (Nat.le_trans range upper) answer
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
      let ⟨u,v,t,probe,ready⟩ := spec.probe ok low high upper key
      have checked := Steps.thenDo started probe
      dsimp only at answer
      rw [key] at answer
      dsimp only at answer
      unfold order at checked
      cases left : c.ord.lt c.query k with
      | true =>
        rw [ite_bool_true left] at answer checked
        let ⟨s',result,tag,tail,done⟩ := ih ready low (Nat.le_trans (Nat.le_of_lt high) upper) answer
        exact ⟨s',result,tag,Steps.thenDo checked (Steps.thenDo
          (follow_less a u lo hi mid v t (Nat.le_of_succ_le succ)) tail), done⟩
      | false =>
        rw [ite_bool_false left] at answer checked
        cases right : c.ord.lt k c.query with
        | true =>
          rw [ite_bool_true right] at answer checked
          let ⟨s',result,tag,tail,done⟩ := ih ready (Nat.succ_le_of_lt high) upper answer
          exact ⟨s',result,tag,Steps.thenDo checked (Steps.thenDo
            (follow_greater a u lo hi mid v t succ add) tail), done⟩
        | false =>
          rw [ite_bool_false right] at answer checked
          rw [← Option.some.inj answer]
          let ⟨out,result,tag,selection,pres,child⟩ := spec.selectChild
            (.hit lo hi mid v t) ready (Nat.le_trans (Nat.le_of_lt high) upper)
          exact ⟨out,result,tag,Steps.thenDo checked (Steps.thenDo
            (order_jump a u lo hi mid v t .equal) selection),pres,child⟩

abbrev Args.initial (a : Args) (x y z : LocalSlot) :=
  a.locals unset [x,y,z,dead,unit,dead,dead,dead,dead,dead,dead,dead,dead,
    dead,dead,dead,dead,dead,unset]

abbrev Args.inputs (a : Args) := [a.accessor, a.query]

abbrev Frame.positionBegin (a : Frame) (s : StateTb) :=
  a.link.atPc s a.id 0 0 (a.args.initial dead dead dead) a.args.tags

abbrev Frame.count (a : Frame) (s : StateTb) :=
  a.link.atPc s a.id 0 4 (a.args.initial (word 0) unset unset) a.args.tags

abbrev Frame.counted (a : Frame) (s : StateTb) (n : Nat) :=
  a.link.atPc s a.id 1 0 (a.args.initial (word 0) (word n) unset) a.args.tags

theorem setup (a : Frame) (s : StateTb) :
    Steps a.prog (a.positionBegin s) (a.count s) := by
  unfold Frame.positionBegin Frame.count Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem counted (a : Frame) (s : StateTb) (n : Nat) :
    Steps a.prog (a.counted s n) (a.head s 0 n) := by
  unfold Frame.counted Frame.head Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

def CountCall (c : Context) : Prop :=
  ∀ {s}, c.ready s → ∃ s', Steps c.frame.prog (c.frame.count s)
    (c.frame.counted s' c.keys.length) ∧ c.ready s'

theorem run {c : Context} (spec : Calls c) (count : CountCall c)
    (sorted : Sorted c.ord c.keys) {s : StateTb} (ok : c.ready s) :
    ∃ u v t, Steps c.frame.prog (c.frame.positionBegin s)
      (c.frame.exit u (rank c.ord c.query c.keys).1 v t) ∧ c.ready u ∧
      c.child (rank c.ord c.query c.keys).1 v t := by
  let ⟨u,start,live⟩ := count ok
  let ⟨z,v,t,steps,ready,child⟩ := loop_exact spec 16 live (Nat.zero_le _) (Nat.le_refl _)
    (position_correct sorted c.bound c.query)
  exact ⟨z,v,t,Steps.thenDo (setup _ _) (Steps.thenDo start
    (Steps.thenDo (counted _ _ _) steps)),ready,child⟩

end Branch
