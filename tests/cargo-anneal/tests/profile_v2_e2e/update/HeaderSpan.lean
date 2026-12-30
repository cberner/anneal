-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderEntry
import EditFrame

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Caller
open Spec Dispatch TreeFlow

variable {σ : Type} {e : Engine σ} {s : Service σ}
    {x y z : σ} {path : List (σ × σ)} {entry : Nat}

-- Follow the segment up to, but excluding, the pop. A service
-- may intervene only where this interpreter refuses to step.
private theorem finalEdge {n d} (external : External e s)
    (span : Segment e s d x y path) (size : path.length = n + 1)
    (run : steps e n x = some z) : path.getLast? = some (z, y) := by
  induction span generalizing n with
  | stop step depth =>
    cases n with
    | zero => cases run; rfl
    | succ => cases size
  | @more a b c rest move deeper tail ih =>
    cases n with
    | zero =>
      have empty := List.eq_nil_of_length_eq_zero (Nat.succ.inj size)
      cases empty
      cases tail
    | succ n =>
      rw [steps] at run
      cases move with
      | tick tick =>
        rw [tick] at run
        have eq := ih (Nat.succ.inj size) run
        cases rest with
        | nil => cases eq
        | cons => exact eq
      | external call act =>
        rw [external _ _ _ call act] at run
        cases run

private theorem frameEq {f : FrameState} {v d j} (name : f.defId = 51)
    (pc : f.blockIdx = 0) (pos : f.stmtIdx = 0) (ls : f.locals = slots v 0)
    (plain : f.sysrootOp? = none) (dst : f.retDst? = d) (target : f.retTarget? = j) :
    f = frame v d j 0 := by
  cases f
  simp only at name pc pos ls plain dst target
  rw [name, pc, pos, ls, plain, dst, target]
  rfl

private theorem execute {v : Fields} {args dst j}
    (actual : Plan.Installed entry e)
    (site : CallPush.Site e z 51 args dst j)
    (tick : e.tick z = .step x)
    (head : e.active x = some (frame v (some dst) (some j) 0))
    (ok : v.valid = true) :
    ∃ last, steps e 10 x = some last ∧ returned e last = some (.fields v.args) := by
  cases actual with
  | ordinary =>
    change x.frames.head? = _ at head
    cases x with
    | mk fs cm m =>
      cases fs with
      | nil => cases head
      | cons f rest =>
        change some f = _ at head
        cases Option.some.inj head
        exact ⟨_, plain entry v _ _ rest cm m ok, rfl⟩
  | tagged =>
    obtain ⟨f, rest, a, b, c, stack, ready, shape⟩ := fresh site tick
    change x.frames.head?.map FrameTb.frame = _ at head
    rw [stack] at head
    change some f.frame = _ at head
    let k : Anneal.MirWp.Borrowed.Link := ⟨f.frameId, some dst, some j, rest⟩
    have eq : x = k.atPc x 51 0 0 (slots v 0) (tags a b c 0) := by
      have clean : f = k.frame 51 0 0 (slots v 0) (tags a b c 0) := by
        cases f with
        | mkState fid g ts pending =>
          change pending = none at ready
          change ts = _ at shape
          change some g = _ at head
          cases ready
          cases shape
          cases Option.some.inj head
          rfl
      change x = { x with frames := k.frame 51 0 0 (slots v 0) (tags a b c 0) :: rest }
      rw [← clean, ← stack]
    refine ⟨k.atPc x 51 0 10 (slots v 10) (tags a b c 10), ?_, rfl⟩
    exact (congrArg (steps (borrows entry) 10) eq).trans (tagged entry v k x a b c ok)

-- Derive the value at the caller from the physical copy and the
-- ten constructor instructions. No callback result is an input.
theorem result {a : Layout σ} {xs : List Data} {dst : Nat}
    (actual : Plan.Installed entry e) (external : External e s)
    (args : Incoming e a z xs)
    (span : Segment e s (e.depth z) z y path)
    (checked : observed e a xs dst y path = true) :
    a.reg y dst = some (.fields xs) := by
  cases span with
  | stop step depth =>
    unfold observed at checked
    cases active : e.active y <;> simp only [active, List.getLast?_nil] at checked <;>
      cases checked
  | @more _ start _ rest first deep tail =>
    have tick : e.tick z = .step start := by
      cases first with
      | tick step => exact step
      | external called _ =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, equal⟩ := called
        exact False.elim ((Nat.ne_of_lt deep) equal.symm)
    obtain ⟨f, b, bb, callee, ops, out, j, frameAt, plain, body, loc, endAt, op, _⟩ :=
      args
    have site : CallPush.Site e z callee ops out j :=
      ⟨f, b, bb, frameAt, plain, body, loc, endAt, op⟩
    have entered := CallPush.installed actual site
    rw [tick] at entered
    cases entered with
    | enter head _ user id pc stmt place target =>
      simp only [observed, head] at checked
      split at checked
      · rename_i f' last exit same doneAt
        cases Option.some.inj same
        split at checked
        · rename_i v parts
          simp only [Bool.and_eq_true, Nat.beq_eq] at checked
          obtain ⟨⟨⟨⟨label, len⟩, valid⟩, data⟩, copy⟩ := checked
          cases id.symm.trans label
          have startAt : _ = slots v.val 0 := v.property
          have ready : e.active start = some (frame v.val (some out) (some j) 0) := by
            rw [head]
            exact congrArg some (frameEq label pc stmt startAt user place target)
          obtain ⟨r, ran, read⟩ := execute actual site tick ready valid
          have found := finalEdge external tail len ran
          cases Option.some.inj (doneAt.symm.trans found)
          rw [← EditCheck.same data]
          exact (EditCheck.consistent copy).trans read
        · cases checked
      · cases checked

end Update.Machine.Header
