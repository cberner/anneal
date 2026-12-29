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
    exact moved (ih rfl) (links.jump path step lead tick)
  | other path step other call lead span ih =>
    intro off
    cases off
    exact moved (ih rfl) (links.other path step other call lead span)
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

private theorem recover (code : ReturnBlocks.Wrapper e id m l)
    (base : FrameLocal e a id m l input .installed (fun _ => reads)) :
    FrameRules e a id m l input reads := by
  refine ⟨base.jump, ?_, ?_, base.back, ?_⟩
  · intro pc s due x t name args dst j v edit z seen step diff call lead
    obtain ⟨_, site⟩ := code.call step lead
    obtain ⟨inputs, after⟩ :=
      base.other _ _ _ _ _ _ _ _ _ _ _ _ seen step diff call lead
    exact ⟨⟨CallPush.stays code.motion site, inputs⟩, after⟩
  · intro pc s due x t args dst j z seen step lead
    obtain ⟨_, site⟩ := code.call step lead
    obtain ⟨inputs, keep⟩ := base.child _ _ _ _ _ _ _ _ _ seen step lead
    have down := CallPush.push (h := a.service) code.motion site code.privateChild
    refine ⟨code.entry.single seen step, inputs, down.1, ?_⟩
    intro y move
    obtain ⟨tick, grows, here, f, active, place, next⟩ := down.2 y move
    exact ⟨tick, grows, keep y f tick active place next, here⟩
  intro pc s due x t v z seen step lead
  exact ⟨code.entry.finished seen step, (code.close step lead).1,
    base.close _ _ _ _ _ _ _ seen step lead⟩

private theorem observe (base : FrameRules e a id m l input reads) :
    FrameLocal e a id m l input .installed (fun _ => reads) :=
  by
    refine ⟨base.jump, ?_, ?_, base.back, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ path step diff call lead
      obtain ⟨⟨_, sent⟩, after⟩ :=
        base.other _ _ _ _ _ _ _ _ _ _ _ _ path step diff call lead
      exact ⟨sent, after⟩
    · intro _ _ _ _ _ _ _ _ _ path step lead
      obtain ⟨_, sent, down⟩ := base.child _ _ _ _ _ _ _ _ _ path step lead
      exact ⟨sent, fun y _ tick _ _ _ => (down.2 y (.tick tick)).2.2.1⟩
    intro _ _ _ _ _ _ _ path step lead
    exact (base.close _ _ _ _ _ _ _ path step lead).2.2

theorem Kept.complete (h : Kept e a id m l input)
    (tail : ReturnBlocks.Wrapper e id m l) : FrameABI e a id m l input := by
  apply transport (linked h.1 tail) (recover tail h.2)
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
  apply transport (linked h.1 tail) (recover tail h.2)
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
