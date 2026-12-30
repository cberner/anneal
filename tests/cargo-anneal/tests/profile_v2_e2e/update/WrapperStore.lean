-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WrapperStoreSpec
import ExitSpec
import ReturnBlocks
import EditFrame

namespace Update.Machine.Caller.WrapperStore
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
    {id pc : Nat} {m : Call.Method} {l : Call.Layer} {input : σ → Prop}
    {s t : Regs} {x y z : σ} {v : Data} {due : Bool}
    {reads : σ → σ → Regs → Data → Prop} {reader : σ → Option Out}

private def Live (abi : Layout σ) (x : σ) (s : Regs) :=
  abi.cell x = s 1000 ∧ ∀ v, s 0 = some v → abi.reg x 0 = some v

private theorem moved {b : Body} {abi : Layout σ}
    (h : Live abi x s) (move : Across e abi b pc x s y t) : Live abi y t := by
  obtain ⟨slot, cell, valid⟩ := move
  refine ⟨cell.trans (h.1.trans slot.symm), ?_⟩
  intro v now
  rcases valid v now with ⟨old, keep⟩ | ⟨bb, _, wrote⟩
  · exact keep.trans (h.2 v old)
  generalize bb.statements = ops at wrote
  clear h valid cell slot now
  induction wrote with
  | write _ _ stored same => exact same.trans stored
  | next _ _ _ ih => exact ih

-- The finite checker reads the destination and cleanup on its path.
-- For the unbounded rule derive both from the installed bodies.
structure Linked (e : Engine σ) (a : Adapter σ τ) (id : Nat) (m : Call.Method)
    (l : Call.Layer) (input : σ → Prop) : Prop extends Links e a id m l input where
  child : ∀ {pc s x t args dst j z},
    Seen e a id m l input pc s true x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z → Destination t dst
  ending : ∀ {pc s x t v z}, Seen e a id m l input pc s false x →
    step l.body pc s = some (t, .done v) → Lead e id pc 0 x z →
    lastBlock l.body pc = true

theorem linked (links : Links e a id m l input)
    (code : ReturnBlocks.Wrapper e id m l) : Linked e a id m l input :=
  ⟨links, fun path op _ => (code.entry.destination path op).1,
    fun _ step lead => (code.close step lead).2⟩

private theorem live (links : Linked e a id m l input)
    (base : FrameRules e a id m l input reads)
    (path : Seen e a id m l input pc s due x) : due = false → Live a.abi x s := by
  induction path with
  | first => intro impossible; cases impossible
  | jump path step lead tick ih =>
    intro off
    cases off
    exact moved (ih rfl) ((links.jump path step lead tick).2 rfl)
  | other path step other call lead span ih =>
    intro off
    cases off
    exact moved (ih rfl) ((links.other path step other call lead span).2 rfl)
  | @back pc s x t args dst j z y last v cell w path step pre tick exit pop ih =>
    intro _
    obtain ⟨away, place⟩ := links.child path step pre
    have back := base.back _ _ _ _ _ _ _ _ _ _ _ _ path step pre tick exit
    obtain ⟨_, _, _, result, root, _⟩ := back.2 w (.tick pop)
    constructor
    · simp only [resumeAt, Dispatch.put, ite_eq_right (Ne.symm away), ite_true, root]
    · intro u value
      by_cases zero : dst = 0
      · subst dst
        simp only [resumeAt, Dispatch.put, ite_true] at value
        exact result.trans value
      · have distinct : 0 ≠ 1000 := by decide
        simp only [resumeAt, Dispatch.put, ite_eq_right (Ne.symm zero),
          ite_eq_right distinct, place.resolve_left zero] at value
        cases value

private theorem kept {ops : List StatementKind}
    (ok : ops.all cleanup = true) (done : statements s ops = some t) :
    t 0 = s 0 ∧ t 1000 = s 1000 := by
  induction ops generalizing s with
  | nil => cases done; exact ⟨rfl, rfl⟩
  | cons op tail ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨first, rest⟩ := ok
    cases op <;> try cases first
    rename_i i
    unfold cleanup at first
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at first
    have zero : 0 ≠ i := fun eq => by subst i; cases first.1
    have root : 1000 ≠ i := fun eq => by subst i; cases first.2
    change statements (Dispatch.put s i none) tail = some t at done
    simpa only [Dispatch.put, ite_eq_right zero, ite_eq_right root] using ih rest done

private theorem finalValues {b : Body} (last : lastBlock b pc = true)
    (step : step b pc s = some (t, .done v)) : s 0 = some v ∧ t 1000 = s 1000 := by
  unfold lastBlock at last
  split at last
  · rename_i block found
    split at last
    · rename_i ret
      rw [Dispatch.step, found] at step
      dsimp only [bind, Option.bind] at step
      cases ran : statements s block.statements with
      | none => rw [ran] at step; cases step
      | some u =>
        rw [ran, ret] at step
        have same := kept last ran
        cases val : u 0 with
        | none =>
          change (do some (u, Dispatch.Exit.done (← u 0))) = _ at step
          rw [val] at step
          cases step
        | some r =>
          change (do some (u, Dispatch.Exit.done (← u 0))) = _ at step
          rw [val] at step
          cases step
          exact ⟨same.1.symm.trans val, same.2⟩
    · cases last
  · cases last

-- At a reached return the value seen on entry to this block
-- already agrees with the projected result. Derive the equality
-- before making any use of the local observations at the exit.
private theorem transport {next : σ → σ → Regs → Data → Prop}
    (links : Linked e a id m l input) (base : FrameRules e a id m l input reads)
    (change : ∀ x z u v, a.abi.reg x 0 = some v → a.abi.cell x = read u slot →
      reads x z u v → next x z u v) :
    FrameRules e a id m l input next := by
  refine ⟨base.jump, base.other, base.child, base.back, ?_⟩
  intro pc s due x t v z seen step lead
  obtain ⟨rfl, ret, close⟩ := base.close _ _ _ _ _ _ _ seen step lead
  obtain ⟨cell, answer⟩ := live links base seen rfl
  obtain ⟨value, same⟩ := finalValues (links.ending seen step lead) step
  exact ⟨rfl, ret, change _ _ _ _ (answer v value) (cell.trans same.symm) close⟩

-- A nonempty segment ends with exactly this step, even if it
-- traverses other calls first. Carry the actual incoming state.
private theorem lastStep {x y : σ} {path d}
    (seg : Segment e a.service d x y path) :
    ∃ last, path.getLast? = some (last, y) ∧ Next e a.service last y := by
  induction seg with
  | stop step _ => exact ⟨_, rfl, step⟩
  | @more x mid z path _ _ _ ih =>
    obtain ⟨last, endAt, step⟩ := ih
    refine ⟨last, ?_, step⟩
    cases path with
    | nil => cases endAt
    | cons => exact endAt

-- The saved caller is relevant only when the first step enters
-- the callee. A one-step reply must come from a service at this
-- exact call. It cannot come from an interpreter push.
theorem continued {z y : σ} {dst j path}
    (push : CallPush.Law e) (pop : CallPop.Law e)
    (observed : EditCheck.callback e id dst j z path = true)
    (seg : Segment e a.service (e.depth z) z y path) :
    Here e id j 0 y := by
  unfold EditCheck.callback at observed
  split at observed
  · rename_i f first more active
    split at observed
    · rename_i body plain source
      split at observed
      · rename_i bb pos
        split at observed
        · rename_i raw args out next direct
          simp only [Bool.and_eq_true, Nat.beq_eq] at observed
          obtain ⟨⟨⟨⟨nm, atEnd⟩, rfl⟩, rfl⟩, ok⟩ := observed
          have site : CallPush.Site e z raw args ⟨out, []⟩ next :=
            ⟨_, _, _, active, plain, source, pos, atEnd, direct⟩
          cases seg with
          | stop step depth =>
            cases step with
            | tick tick =>
              have pushed := push site
              rw [tick] at pushed
              cases pushed with
              | enter _ grew =>
                exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (depth.symm.trans grew))
            | external call _ =>
              obtain ⟨_, _, _, _, _, _, start, _, bodyAt, blockAt, _, op, _, here, _⟩ :=
                call
              cases Option.some.inj (active.symm.trans start)
              cases Option.some.inj (source.symm.trans bodyAt)
              cases Option.some.inj (pos.symm.trans blockAt)
              cases direct.symm.trans op
              rw [nm] at here
              exact here
          | more _ _ rest =>
            obtain ⟨last, got, step⟩ := lastStep (a := a) rest
            rw [got] at ok
            have facts := Bool.and_eq_true _ _ |>.mp ok
            simp only [activeFrameBody, plain, nm, standardIndex] at source
            have moved := CallPop.moves (h := a.service) pop
              (EditCheck.returned facts.1) facts.2 source pos direct
            exact (moved.2 y step).2.2
        · cases observed
      · cases observed
    · cases observed
  · cases observed

private theorem recover (code : ReturnBlocks.Wrapper e id m l)
    (links : Links e a id m l input)
    (base : FrameLocal e a id m l input .installed (fun _ => reads)) :
    FrameRules e a id m l input reads := by
  constructor
  · intro pc s due x t j z seen step lead
    have next := code.jump (h := a.service) step lead fun _ tick =>
      (links.jump seen step lead tick).1
    refine ⟨next.1, ?_⟩
    intro y go
    obtain ⟨tick, same, here⟩ := next.2 y go
    exact ⟨tick, same, base.jump _ _ _ _ _ _ _ seen step lead y tick, here⟩
  · intro pc s due x t name args dst j v edit z seen step diff call lead
    obtain ⟨_, site, _⟩ := code.call step lead
    obtain ⟨inputs, after⟩ :=
      base.other _ _ _ _ _ _ _ _ _ _ _ _ seen step diff call lead
    refine ⟨⟨CallPush.stays code.motion site, inputs⟩, ?_⟩
    intro y path seg
    obtain ⟨value, held⟩ := after y path seg
    refine ⟨value, held, ?_⟩
    rcases (links.other seen step diff call lead seg).1 with checked | here
    · exact continued (a := a) code.motion code.pop checked seg
    · exact here
  · intro pc s due x t args dst j z seen step lead
    obtain ⟨_, site, _⟩ := code.call step lead
    obtain ⟨inputs, keep⟩ := base.child _ _ _ _ _ _ _ _ _ seen step lead
    have down := CallPush.push (h := a.service) code.motion site code.privateChild
    refine ⟨code.entry.single seen step, inputs, down.1, ?_⟩
    intro y move
    obtain ⟨tick, grows, here, f, active, place, next⟩ := down.2 y move
    exact ⟨tick, grows, keep y f tick active place next, here⟩
  · intro pc s x t args dst j z y last v cell seen step lead tick exit
    obtain ⟨_, _, pop⟩ := code.call step lead
    have move : Moves e a.service last fun w =>
        e.tick last = .step w ∧ e.depth y = e.depth w + 1 ∧ Here e id j 0 w := by
      rcases links.back seen step lead tick exit with ready | prior
      · rw [← exit.2.1]
        exact pop exit.2.2.1 ready
      · refine ⟨prior.1, ?_⟩
        intro w go
        cases go with
        | tick next => exact ⟨next, prior.2 w next⟩
        | external call _ => exact False.elim (ReturnSlot.noCall exit.2.2.1 call)
    refine ⟨move.1, ?_⟩
    intro w go
    obtain ⟨next, depth, here⟩ := move.2 w go
    obtain ⟨state, value, root⟩ :=
      base.back _ _ _ _ _ _ _ _ _ _ _ _ seen step lead tick exit w next
    exact ⟨next, depth, state, value, root, here⟩
  intro pc s due x t v z seen step lead
  exact ⟨code.entry.finished seen step, (code.close step lead).1,
    base.close _ _ _ _ _ _ _ seen step lead⟩

private theorem observe (base : FrameRules e a id m l input reads) :
    FrameLocal e a id m l input .installed (fun _ => reads) :=
  by
    constructor
    · intro _ _ _ _ _ _ _ path step lead y tick
      have go := base.jump _ _ _ _ _ _ _ path step lead
      exact (go.2 y (.tick tick)).2.2.1
    · intro _ _ _ _ _ _ _ _ _ _ _ _ path step diff call lead
      obtain ⟨⟨_, sent⟩, after⟩ :=
        base.other _ _ _ _ _ _ _ _ _ _ _ _ path step diff call lead
      refine ⟨sent, ?_⟩
      intro y path seg
      obtain ⟨value, held, _⟩ := after y path seg
      exact ⟨value, held⟩
    · intro _ _ _ _ _ _ _ _ _ path step lead
      obtain ⟨_, sent, down⟩ := base.child _ _ _ _ _ _ _ _ _ path step lead
      exact ⟨sent, fun y _ tick _ _ _ => (down.2 y (.tick tick)).2.2.1⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ path step lead tick exit w next
      have go := base.back _ _ _ _ _ _ _ _ _ _ _ _ path step lead tick exit
      obtain ⟨_, _, state, reg, cell, _⟩ := go.2 w (.tick next)
      exact ⟨state, reg, cell⟩
    intro _ _ _ _ _ _ _ path step lead
    exact (base.close _ _ _ _ _ _ _ path step lead).2.2

theorem Kept.complete (h : Kept e a id m l input)
    (tail : ReturnBlocks.Wrapper e id m l) : FrameABI e a id m l input := by
  apply transport (linked h.1 tail) (recover tail h.1 h.2)
  intro x z t v reg cell seen
  exact ⟨seen.1, seen.2.1, seen.2.2.1.trans reg, seen.2.2.2.trans cell⟩

theorem keptAt (links : Linked e a id m l input) (base : FrameABI e a id m l input) :
    Kept e a id m l input := by
  refine ⟨links.toLinks, observe (transport links base ?_)⟩
  intro x z t v reg cell seen
  exact ⟨seen.1, seen.2.1, seen.2.2.1.trans reg.symm, seen.2.2.2.trans cell.symm⟩

theorem Read.complete (h : Read e a id m input reader)
    (tail : ReturnBlocks.Wrapper e id m m.outer) :
    ReturnSlot.Frame e a id m input reader := by
  apply transport (linked h.1 tail) (recover tail h.1 h.2)
  intro x z t v reg cell seen
  refine ⟨seen.1, ?_⟩
  intro out raw
  obtain ⟨held, got, saved⟩ := seen.2 out raw
  exact ⟨held, got.trans reg, saved.trans cell⟩

theorem readAt (links : Linked e a id m m.outer input)
    (base : ReturnSlot.Frame e a id m input reader) :
    Read e a id m input reader := by
  refine ⟨links.toLinks, observe (transport links base ?_)⟩
  intro x z t v reg cell seen
  refine ⟨seen.1, ?_⟩
  intro out raw
  obtain ⟨held, got, saved⟩ := seen.2 out raw
  exact ⟨held, got.trans reg.symm, saved.trans cell.symm⟩

end Update.Machine.Caller.WrapperStore
