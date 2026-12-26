-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceWalk

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

structure Iter where
  c : Config
  fs : List Frame
  count : Nat
  delta : Nat
  old : Data
  root : Page

variable {c : Config} {p : Page} {xs : List Arm} {x : Arm} {i : Nat}
  {rest : List Event} {old : Data} {delta count : Nat} {root : Page}
  {gone : List Page} {a : Frame} {fs : List Frame} {k : Option Bytes} {r : Iter}

def walkLoop (r : Iter) (xs : List Arm) (gone : List Page) (i : Nat) :=
  route r.root (r.count + r.delta) 38 (Dispatch.pack
    [(1, helper r.c), (4, .word r.delta), (17, .word r.count),
     (30, Level.vector xs), (61, .vector (gone.map num)),
     (64, path r.fs), (73, .range i r.fs.length), (1000, r.old)])

def select (r : Iter) (a : Frame) (xs : List Arm) (gone : List Page) (i : Nat) :=
  route r.root (r.count + r.delta) 46 (Dispatch.pack
    [(1, helper r.c), (4, .word r.delta), (17, .word r.count),
     (30, Level.vector xs), (61, .vector (gone.map num)),
     (64, path r.fs), (73, .range i r.fs.length), (81, a.p.a.old),
     (82, .word a.p.i), (94, .word (xs.map Level.elem).length), (1000, r.old)])

def full (r : Iter) (a : Frame) (xs : List Arm) (gone : List Page) (i : Nat) :=
  route r.root (r.count + r.delta) 85 (Dispatch.pack
    [(1, helper r.c), (4, .word r.delta), (17, .word r.count),
     (30, Level.vector xs), (61, .vector (gone.map num)),
     (64, path r.fs), (73, .range i r.fs.length), (81, a.p.a.old),
     (82, .word a.p.i), (1000, r.old)])

def swap (r : Iter) (a : Frame) (x : Arm) (gone : List Page) (i : Nat)
    (k : Option Bytes) :=
  route r.root (r.count + r.delta) 68 (Dispatch.pack
    [(1, helper r.c), (4, .word r.delta), (17, .word r.count),
     (30, Level.vector [x]), (61, .vector (gone.map num)),
     (64, path r.fs), (73, .range i r.fs.length), (81, a.p.a.old),
     (82, .word a.p.i), (117, Level.opt k), (1000, r.old)])

theorem pull (take : i < r.fs.length) (small : r.fs.length < 2 ^ 63)
    (next : select r a xs gone (i+1) rest) :
    walkLoop r xs gone i (depth r.fs :: read r.fs i a :: rest) := by
  have safe := Nat.not_le_of_lt (Nat.lt_of_le_of_lt take
    (Nat.lt_trans small (by decide : 2 ^ 63 < 2 ^ 64)))
  have pos := Nat.not_lt_of_ge take
  refine .more rfl take (.jump rfl (.call rfl (.check rfl safe (.check rfl pos
    (.call rfl (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 94, 1000] ?_)))))))
  exact next

theorem stop (stop : r.fs.length ≤ i)
    (next : rootLoop r.c xs gone r.count r.delta r.old r.root rest) :
    walkLoop r xs gone i rest := by
  refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 4, 17, 30, 61, 1000] ?_))))
  exact next

theorem replaceLevel (config : a.p.c = r.c) (room : gone.length < 2^63)
    (next : walkLoop r (a.rebuild xs).nodes
      (gone ++ (a.rebuild xs).releases) i rest) :
    full r a xs gone i ((a.rebuild xs).events ++ rest) := by
  have safe : (gone.map num).length < 2^63 := by rw [List.length_map]; exact room
  have eq : helper r.c = helper a.p.c := congrArg helper config.symm
  unfold Frame.rebuild at next
  unfold walkLoop at next
  rw [List.map_append, eq] at next
  unfold full
  rw [eq]
  refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.check rfl safe
    (.jump rfl (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 1000] ?_))))))))
  exact next

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p : Page} {x : Arm} {i : Nat} {rest : List Event}
  {gone : List Page} {a : Frame} {k : Option Bytes} {r : Iter}

theorem shortcut (config : a.p.c = r.c) (room : gone.length < 2 ^ 63)
    (next : walkLoop r (a.direct x k).nodes
      (gone ++ (a.direct x k).releases) i rest) :
    swap r a x gone i k ((a.direct x k).events ++ rest) := by
  have safe : (gone.map num).length < 2^63 := by rw [List.length_map]; exact room
  have eq : helper r.c = helper a.p.c := congrArg helper config.symm
  have get : ([x].map Level.elem)[0]? = some (Level.elem x) := rfl
  have cap : ([] : List Data).length < 1 := Nat.lt_succ_self _
  let u := a.redir x
  change walkLoop r [⟨u.returned a.own, stale, k⟩]
    (gone ++ if u.copied a.own then [a.p.parent] else []) i rest at next
  change swap _ _ _ _ _ _
    (a.p.a.readNumber :: .call Site.redirect u.args
      (success (.fields [num (u.returned a.own), boolean (u.copied a.own)])) :: rest)
  unfold walkLoop at next
  unfold swap
  rw [eq] at next ⊢
  cases copy : u.copied a.own with
  | false =>
    rw [copy, ite_eq_right (by decide : ¬false = true), List.append_nil] at next
    refine .call rfl (.index rfl get (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.check rfl cap (.jump rfl
      (.trim [1, 4, 17, 30, 61, 64, 73, 1000] ?_)))))))))))
    exact next
  | true =>
    rw [copy, ite_eq_left rfl, List.map_append] at next
    refine .call rfl (.index rfl get (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.check rfl safe (.jump rfl (.jump rfl (.jump rfl (.check rfl cap
      (.jump rfl (.trim [1, 4, 17, 30, 61, 64, 73, 1000] ?_))))))))))))
    exact next

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p : Page} {xs : List Arm} {x : Arm} {i : Nat}
  {rest : List Event} {old : Data} {delta count : Nat} {root : Page}
  {gone : List Page} {a : Frame} {fs : List Frame} {k : Option Bytes} {r : Iter}

def comparing (r : Iter) (a : Frame) (x : Arm) (gone : List Page) (i : Nat)
    (k : Option Bytes) :=
  route r.root (r.count + r.delta) 50 (Dispatch.pack
    [(1, helper r.c), (4, .word r.delta), (17, .word r.count),
     (30, Level.vector [x]), (61, .vector (gone.map num)),
     (64, path r.fs), (73, .range i r.fs.length), (81, a.p.a.old),
     (82, .word a.p.i), (100, Level.opt k), (1000, r.old)])

theorem multi (many : (xs.map Level.elem).length ≠ 1) (next : full r a xs gone i rest) :
    select r a xs gone i rest := by
  refine .no rfl many (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 1000] ?_))
  exact next

theorem inspectOne (next : comparing r a x gone i a.stored rest) :
    select r a [x] gone i (a.check ++ rest) := by
  have one : ([x].map Level.elem).length = 1 := rfl
  refine .yes rfl one (.call rfl (.call rfl (.call rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 100, 1000] ?_))))
  exact next

theorem missing (next : swap r a x gone i x.k rest) :
    comparing r a x gone i none (Level.owned x.k :: rest) := by
  have get : ([x].map Level.elem)[0]? = some (Level.elem x) := rfl
  cases x with
  | mk p sum key =>
    cases key with
    | none =>
      refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.index rfl get (.call rfl (.jump rfl
        (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 117, 1000] ?_)))))))))
      exact next
    | some =>
      refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.index rfl get (.call rfl (.jump rfl
        (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 117, 1000] ?_)))))))))
      exact next

theorem unknown {sum : BitVec 128} {key : Bytes}
    (next : swap r a ⟨p, sum, none⟩ gone i none rest) :
    comparing r a ⟨p, sum, none⟩ gone i (some key) rest := by
  let y : Arm := ⟨p, sum, none⟩
  have get : ([y].map Level.elem)[0]? = some (Level.elem y) := rfl
  refine .jump rfl (.index rfl get (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 117, 1000] ?_))))))))))
  exact next

theorem covered {sum : BitVec 128} {key stored : Bytes}
    (yes : a.routes key stored = true)
    (next : swap r a ⟨p, sum, some key⟩ gone i none rest) :
    comparing r a ⟨p, sum, some key⟩ gone i (some stored)
      (a.compareKeys key stored :: rest) := by
  let y : Arm := ⟨p, sum, some key⟩
  have get : ([y].map Level.elem)[0]? = some (Level.elem y) := rfl
  refine .jump rfl (.index rfl get (.jump rfl (.jump rfl (.call rfl (.jump rfl
    (.jump rfl (.yes rfl yes (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 117, 1000] ?_))))))))))))
  exact next

theorem uncovered {sum : BitVec 128} {key stored : Bytes}
    (no : ¬a.routes key stored = true)
    (next : full r a [⟨p, sum, some key⟩] gone i rest) :
    comparing r a ⟨p, sum, some key⟩ gone i (some stored)
      (a.compareKeys key stored :: rest) := by
  let y : Arm := ⟨p, sum, some key⟩
  have get : ([y].map Level.elem)[0]? = some (Level.elem y) := rfl
  refine .jump rfl (.index rfl get (.jump rfl (.jump rfl (.call rfl (.jump rfl
    (.jump rfl (.no rfl no (.jump rfl
    (.trim [1, 4, 17, 30, 61, 64, 73, 81, 82, 1000] ?_)))))))))
  exact next

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p q : Page} {xs ys : List Arm} {x : Arm} {i : Nat}
  {rest : List Event} {gone : List Page} {a : Frame} {r : Iter}

theorem selected (config : a.p.c = r.c) (room : gone.length < 2 ^ 63)
    (next : walkLoop r (a.action xs).nodes
      (gone ++ (a.action xs).releases) i rest) :
    select r a xs gone i
      ((a.routeAt xs).1 ++ ((a.action xs).events ++ rest)) := by
  match xs with
  | [] => exact multi (by decide : 0 ≠ 1) (replaceLevel config room next)
  | x :: y :: ys =>
    have many : (List.map Level.elem (x :: y :: ys)).length ≠ 1 :=
      Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
    exact multi many (replaceLevel config room next)
  | [x] =>
    unfold Frame.action at next ⊢
    rw [Frame.routeAt, Frame.decideOne] at next ⊢
    cases e : a.stored with
    | none =>
      rw [e] at next
      apply inspectOne
      rw [e]
      exact missing (shortcut config room next)
    | some stored =>
      rw [e] at next
      cases x with
      | mk q sum key =>
        cases key with
        | none =>
          apply inspectOne
          rw [e]
          exact unknown (shortcut config room next)
        | some key =>
          dsimp only at next ⊢
          rw [List.append_assoc]
          apply inspectOne
          rw [e]
          cases ok : a.routes key stored with
          | true =>
            rw [ok] at next
            exact covered ok (shortcut config room next)
          | false =>
            rw [ok] at next
            exact uncovered (by rw [ok]; decide) (replaceLevel config room next)

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p : Page} {xs : List Arm} {i : Nat} {rest : List Event}
  {old : Data} {delta count : Nat} {root : Page} {gone : List Page} {a : Frame}
  {as_ fs : List Frame} {r : Iter}

theorem oneRelease (a : Frame) (xs : List Arm) :
    (a.action xs).releases.length ≤ 1 := by
  unfold Frame.action
  cases (a.routeAt xs).2 with
  | none => exact Nat.le_refl _
  | some pair =>
    change (if (a.redir pair.1).copied a.own then [a.p.parent] else []).length ≤ 1
    cases (a.redir pair.1).copied a.own with
    | false => exact Nat.zero_le _
    | true => exact Nat.le_refl _

theorem up (small : r.fs.length < 2^63)
    (steps : Stages r.c as_ xs) (size : i + as_.length = r.fs.length)
    (bound : gone.length ≤ i + 1)
    (next : rootLoop r.c (ascendPath r.fs as_ i xs).nodes
      (gone ++ (ascendPath r.fs as_ i xs).releases)
      r.count r.delta r.old r.root rest) :
    walkLoop r xs gone i ((ascendPath r.fs as_ i xs).events ++ rest) := by
  induction as_ generalizing xs i gone with
  | nil =>
    change rootLoop _ xs (gone ++ []) _ _ _ _ _ at next
    rw [List.append_nil] at next
    exact stop (Nat.le_of_eq size.symm) next
  | cons a more ih =>
    have rem : i + 1 + more.length = r.fs.length := by
      rw [Nat.add_right_comm]
      exact size
    have take : i < r.fs.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    have room := Nat.lt_of_le_of_lt bound (Nat.lt_of_le_of_lt take small)
    have keep : (gone ++ (a.action xs).releases).length ≤ i + 1 + 1 := by
      rw [List.length_append]
      exact Nat.add_le_add bound (oneRelease a xs)
    have tail := ih steps.2.2.2.2 rem keep
    rw [List.append_assoc] at tail
    rw [ascendPath]
    dsimp only
    rw [List.cons_append, List.cons_append, List.append_assoc, List.append_assoc]
    exact pull take small (selected steps.1 room (tail next))

end TreeFlow.SpliceRun
