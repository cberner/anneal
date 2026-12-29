-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStackSpec
import FrameInsert
import EntryReads
import GuardCarry

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog Direct

theorem replay {b : Trusted.MirAst.Body} {start : Start} {xs : List Action} {x : Data}
    (inputs : xs.filterMap Action.reply = start.inputs)
    (witness : ∀ out, Runs b out xs start.pc start.regs ↔ out = x) :
    ∀ out, Executes ⟨b, start⟩ out ↔ out = x := by
  have ran := (witness _).mpr rfl
  intro out
  constructor
  · rintro ⟨as, replies, called⟩
    exact unique called ran (replies.trans inputs.symm)
  · intro eq
    subst out
    exact ⟨_, inputs, ran⟩

variable {p : Code} {ps : List Code} {v : Data}

theorem answer (head : ∀ y, Executes p y ↔ y = v)
    (rest : ∃ ys, Reports ps ys) : Answers (p :: ps) v := by
  obtain ⟨ys, ran⟩ := rest
  refine ⟨⟨v :: ys, (head v).mpr rfl, ran⟩, ?_⟩
  intro seen obs
  cases seen with
  | nil => exact False.elim obs
  | cons x xs => exact congrArg some ((head x).mp obs.1)

private theorem forwardReply {d l r u ts} (g : Data)
    (step : Return l r d u ts) :
    Return l (received g r) d (received g u) ts := by
  obtain ⟨same, all⟩ := Guard.sent step
  unfold received
  rw [same]
  cases h : r.old with
  | none =>
    have top := same.trans h
    have eq : { u with old := none } = u := by
      rw [← top]
    have sub : { r with old := none } = r := by
      rw [← h]
    change Return l { r with old := none } d { u with old := none } ts
    rw [eq, sub]
    exact step
  | some v => exact all g

-- Build the frame inputs from local reads and grants. The tip, its
-- request prefix and the routing decisions come from the same descent.
theorem rooted {fixed : Bool} {d : Directory} {s : Store} {pick}
    {w : Reads.Path} (prior : Data) (pages : PageLog.Law)
    (input : RemovePath.Inputs w.up.a.c d s)
    (answers : w.Allowed pick d s) :
    ∃ ps, Issued (!fixed) prior d s w.tip w.base.2 w.up.a w.up.right w.up.ids w.up.rs ps ∧
      Layers (!fixed) prior s w ps ∧ Answers ps (success (received prior w.up.r).arg) := by
  induction w with
  | leaf t e =>
    obtain ⟨op, found, reply⟩ := answers
    have choice := (Reads.Leaf.checked found reply).1
    have start : t.Start d s :=
      ⟨input.1, input.2.1, input.2.2, op.whereAt, op.saved, op.input⟩
    obtain ⟨home, ran⟩ := AtLeaf.editsWith prior (!fixed) (LeafCall.law pages) start op choice
    have last : t.x.i = LeafCall.n t.a → t.r = [] := by
      have facts := (Tip.checks (LeafCall.law pages) start op).1
      have len : Rebuild.advance t.x + t.r.length = LeafCall.n t.a :=
        Rebuild.countRows (x := t.x) (kv := t.kv) (l := t.l) (r := t.r) facts rfl
      intro endAt
      have le : t.x.i ≤ Rebuild.advance t.x := by
        unfold Rebuild.advance
        split
        · exact Nat.le_succ _
        · exact Nat.le_refl _
      have bound := Nat.le_trans (Nat.add_le_add_right le t.r.length)
        (Nat.le_of_eq (len.trans endAt.symm))
      exact List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left bound))
    obtain ⟨x, leaf, enter, run⟩ := edited home last ran
    have ready := enter run
    obtain ⟨acts, flow, out⟩ := run
    exact ⟨_, .tip t op found leaf ready, .tip t e leaf,
      answer (replay (start := x) flow out) ⟨[], trivial⟩⟩
  | branch l e lower ih =>
    obtain ⟨op, slot, descent, src, right, apart, reply⟩ := answers
    have base : RemovePath.Inputs lower.up.a.c d s := by rw [src]; exact input
    have earlier := ih base descent
    rw [src, right] at earlier
    obtain ⟨ps, lowerStack, layers, child⟩ := earlier
    have seen : Lift.Visited l := Lift.visited pages (d := d) (s := s)
      ⟨input.1, input.2.1, input.2.2, op.whereAt, op.saved, op.child⟩
    have step := forwardReply prior (Reads.BranchRead.checked reply).1
    obtain ⟨x, rise, run⟩ := joined (Rise.joined (!fixed) seen step)
    have ready := parentEntry seen rise run
    obtain ⟨acts, flow, out⟩ := run
    exact ⟨_, .up l _ op slot apart lowerStack child rise ready,
      .up l e layers child rise,
      answer (replay (start := x) flow out) child.1⟩

theorem issued {fixed : Bool} {d : Directory} {s : Store} {pick}
    {w : Reads.Path} (prior : Data) (pages : PageLog.Law)
    (input : RemovePath.Inputs w.up.a.c d s)
    (answers : w.Allowed pick d s) :
    Insertion fixed d s w.tip w.base.2 w.up.a w.up.right w.up.ids w.up.rs
      prior (received prior w.up.r) := by
  obtain ⟨ps, sent, _, answered⟩ := rooted (fixed := fixed) prior pages input answers
  exact ⟨ps, sent, answered⟩

private theorem restore {byte l r rs x} (ctrl : Parent byte l r rs x) :
    let code : Code := ⟨Path.insert byte, x⟩
    deliver code (success r.arg) = some code := by
  cases ctrl with
  | same | patch | clone => rfl
  | single k y g child | both k y g _ child =>
    cases r with
    | mk left sibling inserted old =>
      change sibling = some (k, y) at child
      subst sibling
      rfl

theorem pushing {byte prior d s t base a right ids rs ps}
    (calls : Issued byte prior d s t base a right ids rs ps) :
    ∀ ys, Reports ps ys ↔ pushed ps ys := by
  induction calls with
  | tip =>
    intro ys
    cases ys with
    | nil => exact Iff.rfl
    | cons v ys =>
      cases ys with
      | nil => exact ⟨fun h => ⟨trivial, h.1⟩, fun h => ⟨h.2, trivial⟩⟩
      | cons _ _ => exact ⟨fun h => False.elim h.2, fun h => False.elim h.1⟩
  | up l r opened slot outside lower child controller _ ih =>
    intro ys
    cases ys with
    | nil => exact Iff.rfl
    | cons v ys =>
      cases ys with
      | nil =>
        constructor
        · intro h
          cases child.2 [] h.2
        · intro h
          cases child.2 [] ((ih _).mpr h.1)
      | cons x xs =>
        rw [Reports.eq_2, pushed.eq_3]
        constructor
        · rintro ⟨ran, rest⟩
          have delivered : x = success r.arg := Option.some.inj (child.2 _ rest)
          subst x
          exact ⟨(ih _).mp rest, _, restore controller, ran⟩
        · rintro ⟨sent, q, eq, done⟩
          have rest := (ih _).mpr sent
          have delivered : x = success r.arg := Option.some.inj (child.2 _ rest)
          subst x
          cases Option.some.inj ((restore controller).symm.trans eq)
          exact ⟨done, rest⟩

private theorem liftReports {p q : Code} {ps qs : List Code}
    (head : ∀ y, Executes p y ↔ Executes q y)
    (tail : ∀ ys, Reports ps ys ↔ Reports qs ys) :
    ∀ ys, Reports (p :: ps) ys ↔ Reports (q :: qs) ys := by
  intro ys
  cases ys with
  | nil => exact Iff.rfl
  | cons y ys =>
    rw [Reports.eq_2, Reports.eq_2]
    exact and_congr (head y) (tail ys)

-- Recover the executions starting at entry before using the
-- continuation decoder to read the publication log.
private theorem begun {byte prior d s t base a right ids rs ps}
    (calls : Issued byte prior d s t base a right ids rs ps) :
    ∃ es, Entered byte t a right ps es ∧
      ∀ ys, Reports es ys ↔ Reports ps ys := by
  induction calls with
  | tip t opened key leaf start =>
    exact ⟨_, .leaf _, liftReports start.2 (fun _ => Iff.rfl)⟩
  | up l r opened slot outside lower child controller start ih =>
    obtain ⟨es, ran, matchLower⟩ := ih
    obtain ⟨⟨ys, seen⟩, all⟩ := child
    have replies : Answers es (success r.arg) :=
      ⟨⟨ys, (matchLower _).mpr seen⟩, fun xs got => all _ ((matchLower xs).mp got)⟩
    exact ⟨_, .parent l r _ ran replies, liftReports start matchLower⟩

theorem fromRoot {byte prior d s t base a right ids rs ps}
    (calls : Issued byte prior d s t base a right ids rs ps) :
    ∃ es, Entered byte t a right ps es ∧
      ∀ ys, Reports es ys ↔ pushed ps ys := by
  obtain ⟨es, entered, full⟩ := begun calls
  exact ⟨es, entered, fun ys => (full ys).trans (pushing calls ys)⟩

private theorem receiveParent (byte : Bool) (l : Lift.Layer) (r : Result) (x : Start) :
    let p := launch byte l.parent l.right (Direct.Path.route byte l r) x
    receive p (some (success r.arg)) = some p := by
  dsimp only [receive, launch, Direct.Path.route]
  cases byte <;> cases h : l.right <;> rfl

theorem Entered.nested {byte t a right ps es}
    (stack : Entered byte t a right ps es) : ∀ ys, Nested es ys ↔ Reports es ys := by
  induction stack with
  | leaf x =>
    intro ys
    cases ys with
    | nil => exact Iff.rfl
    | cons v ys =>
      cases ys with
      | nil =>
        constructor
        · rintro ⟨_, q, same, exec⟩
          cases Option.some.inj same
          exact ⟨exec, trivial⟩
        · exact fun seen => ⟨trivial, _, rfl, seen.1⟩
      | cons u ys =>
        exact ⟨fun h => False.elim h.1, fun h => False.elim h.2⟩
  | parent l r x below reply ih =>
    intro ys
    cases ys with
    | nil => exact Iff.rfl
    | cons y ys =>
      rw [Nested, Reports, ih]
      constructor
      · rintro ⟨seen, q, recv, exec⟩
        rw [reply.2 ys seen, receiveParent] at recv
        cases Option.some.inj recv
        exact ⟨exec, seen⟩
      · rintro ⟨exec, seen⟩
        exact ⟨seen, _, by rw [reply.2 ys seen, receiveParent], exec⟩

end Update.Frame
