-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotVisit
import ExitChanges

namespace Update.Descent.Versioned.Slot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History)
open EditCheck

variable {σ τ : Type} {w : EditCheck.Worker σ} {t : Case σ}
    {m : Call.Method} {init : Regs} {x z : σ} {reader : σ → Option Out}
    {db : Direct.Backend τ} {h : History τ} {k : Bytes} {d : Subcall}

-- Instantiate the same block rules for the caller's private store.
-- Use only the independently checked slot at the public interface.
private theorem present (t : Case σ) (h : History τ) (publish : σ × σ → List Request)
    {enter : σ → Prop} :
    WrapperRules t.e (t.viewWith h.state publish) t.id m m.outer
      (PathWith t t.id m m.outer enter (Reads t reader)) enter
      (fun x z u v => Memory.first t.e t.id z = false ∧
        ∀ out, reader z = some out →
          (t.viewWith h.state publish).held out.callerMem =
            (t.viewWith h.state publish).state x ∧
          (t.viewWith h.state publish).abi.returned out = some v ∧
          (t.viewWith h.state publish).abi.header out.callerMem = read u slot) := by
  apply wrapperUsing h.state publish
  intro x z u v seen
  refine ⟨seen.1, ?_⟩
  intro out got
  obtain ⟨saved, value, root⟩ := seen.2.2 _ got
  refine ⟨?_, value, root⟩
  rw [t.account]
  exact congrArg h.state saved

private theorem localized {r} (ok : w.Prepared m db h)
    (path : visit w m init reader w.t.saved x = some r)
    (more : Evidence w init k d db h (CalledFrom w.t.e (w.journal h) m.outer.target m m.inner
      (CalledFrom w.t.e (w.journal h) w.t.id m m.outer (fun y => y = x)))) :
    Local k d w.t.e (w.journal h) db h w.t.visible w.t.id m w.b init w.q x (some reader) := by
  let inner := LayerPath w.t m.outer.target m m.inner (Initial w init)
  let outer := PathWith w.t w.t.id m m.outer (beginAt m m.inner inner) (Reads w.t reader)
  have start : ∀ y, y = x → beginAt m m.outer outer y := by
    intro y eq
    cases eq
    exact (checked ok.target path).2
  have first := present (reader := reader) (m := m) (enter := beginAt m m.inner inner)
    w.t h (Payment.charges w.q w.t.visible)
  have second := wrapperWith (t := w.t) (m := m) (l := m.inner)
    (id := m.outer.target) (enter := Initial w init) h.state (Payment.charges w.q w.t.visible)
  have child := Witness.enters EditCheck.one first start
  have active := Witness.enters EditCheck.one second child
  refine ⟨WrapperStore.readAt (onLinks first start)
      (Witness.layerUsing EditCheck.one first start markedPath),
    WrapperStore.keptAt (onLinks second child)
      (Witness.layer EditCheck.one second child EditCheck.Worker.marked),
    onFrames first start (fun _ _ _ _ got => got.2.1),
    onFrames second child (fun _ _ _ _ got => got.2.2.2), ?_⟩
  rw [ok.config, ok.fixed, ok.target]
  refine observe (ws := h.writes) ok ⟨[], (List.append_nil _).symm⟩ active more
    (Publications.project (Witness.worker EditCheck.one (EditCheck.Worker.controller ok)
      ?_ EditCheck.Worker.located))
  intro y beginHere
  obtain ⟨zero, blocks⟩ := active y beginHere
  refine ⟨?_, blocks⟩
  rw [Payment.pending, zero, List.drop_zero]

-- The installed engine starts with one live frame. This prefix
-- witnesses a readable result before using a successful invocation.
theorem readable (target : m.inner.target = w.id)
    (installed : ReturnSlot.Installed w.t.id w.t.e reader)
    (success : check w m init reader = true) :
    ∃ out, ReturnSlot.CanRead w.t.id w.t.e reader w.t.f w.t.q out := by
  have origin : Rooted w.t.e w.t.id := by
    generalize w.t.e = e at installed ⊢
    cases installed with
    | ordinary => exact initialSeq
    | borrows => exact initialTb
  unfold check at success
  split at success
  · rename_i x vs boot args
    have seen := (Bool.and_eq_true _ _ |>.mp success).2
    obtain ⟨r, path⟩ := Option.isSome_iff_exists.mp seen
    obtain ⟨z, out, pre, depth, ret, raw⟩ := (checked target path).1
    exact ⟨out, x, z, boot, Past.follow .first pre, ret,
      depth.trans (origin _ _ boot).1, raw⟩
  · cases success

-- The worker may supply observations of a nested call. No observation
-- requires a tick at the caller's last instruction.
theorem aligned (ok : w.Prepared m db h)
    (success : check w m init reader = true)
    (extra : ∀ x, w.t.e.boot w.t.q = .ok x →
      Evidence w init k d db h (CalledFrom w.t.e (w.journal h) m.outer.target m m.inner
        (CalledFrom w.t.e (w.journal h) w.t.id m m.outer (fun y => y = x)))) :
    Aligned k d w.t.e w.t.id m w.b init db h w.t.visible (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q (some reader) := by
  unfold check at success
  split at success
  · rename_i x vs boot args
    simp only [Bool.and_eq_true, Nat.beq_eq] at success
    obtain ⟨⟨⟨key, old⟩, before⟩, seen⟩ := success
    unfold Aligned
    rw [boot]
    refine ⟨congrArg h.state before, ok.owner, args.trans (congrArg some (same key)),
      matched old, ?_⟩
    cases path : visit w m init reader w.t.saved x with
    | none => rw [path] at seen; cases seen
    | some r =>
      rw [ok.config, ok.fixed]
      exact localized ok path (extra x boot)
  · cases success

theorem ready (ok : w.Prepared m db h) (success : check w m init reader = true)
    (none : w.q.events.filterMap Descent.selected = []) :
    Recorded k w.t.e w.t.id m w.b init db h w.t.visible (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q (some reader) := by
  constructor
  intro d
  apply aligned ok success
  intro x boot pc s f xs v es ds y t dst j z target path reached _ test _ _
  have mem := member (remains reached (List.Mem.head _)) test
  rw [none] at mem
  cases mem

-- Match the observed descent to the worker entry, then inspect the
-- caller's own return register before the final step.
theorem checkedAt (ok : w.Prepared m db h)
    (cert : check w m init reader = true)
    (sample : ∃ x dst y path, Client.locate w m init = some (x, dst) ∧
      w.t.trail (w.t.e.depth x) w.fuel x = some (y, path) ∧
      Physical.Seen w.t.fixed w.t.c k d db h w.t.visible w.t.e
        (w.journal h).abi x y path dst) :
    h.Valid db ∧
    Versioned.Aligned k d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q (w.adapter h) w.t.pages w.t.f w.t.q (some reader) := by
  obtain ⟨x, dst, y, path, found, ran, native⟩ := sample
  refine ⟨ok.physical, aligned ok cert ?_⟩
  intro z boot
  exact Client.covers (w := w) (start := x) (slot := dst)
    rfl (Client.locatedAt rfl found boot) ⟨y, path, ran, native⟩

-- Check block entries and page versions for a full descent. Record
-- the destination in the caller independently of each callee slot.
noncomputable def measure (w : EditCheck.Worker σ) (m : Call.Method) (init : Regs)
    (h : History τ) :
    Option (List Blocks.Sample × Option Data × List (Nat × Nat) × Nat × Nat × Bool) := do
  let (x, dst) ← Client.locate w m init
  let (y, path) ← w.t.trail (w.t.e.depth x) w.fuel x
  let a := (w.journal h).abi
  some (Blocks.samples w.t.fixed w.t.e a path, a.reg y dst,
    (Physical.windows w.t.fixed w.t.e a w.t.visible (w.t.visible y) 0 path).reverse,
    w.t.visible x, w.t.visible y, path.all (Payment.ordered w.t.visible))

-- The descent trace is independent of how the public result is read.
-- Share the frame and page evidence with the ordinary worker check.
theorem sampled {frames : List Blocks.Sample} {times : List (Nat × Nat)} {stop : Nat}
    (seen : measure w m init h =
      some (frames, Blocks.read frames, (stop, stop) :: times, 0, stop, true))
    (ids : frames.map Blocks.Sample.id = d.frames.map (native w.t.fixed))
    (paid : Physical.Reads db w.t.c h
      (Blocks.rules w.t.fixed w.t.c k d) frames times) :
    ∃ x dst y path, Client.locate w m init = some (x, dst) ∧
      w.t.trail (w.t.e.depth x) w.fuel x = some (y, path) ∧
      Physical.Seen w.t.fixed w.t.c k d db h w.t.visible w.t.e
        (w.journal h).abi x y path dst := by
  unfold measure at seen
  cases found : Client.locate w m init with
  | none => rw [found] at seen; cases seen
  | some p =>
    obtain ⟨x, dst⟩ := p
    simp only [found, Option.bind_eq_bind, Option.bind_some] at seen
    cases ran : w.t.trail (w.t.e.depth x) w.fuel x with
    | none => rw [ran] at seen; cases seen
    | some result =>
      obtain ⟨y, path⟩ := result
      rw [ran] at seen
      obtain ⟨timing, replies⟩ := Prod.mk.inj (Option.some.inj seen)
      obtain ⟨delivered, readings⟩ := Prod.mk.inj replies
      obtain ⟨windows, counts⟩ := Prod.mk.inj readings
      obtain ⟨zero, stop⟩ := Prod.mk.inj counts
      obtain ⟨last, up⟩ := Prod.mk.inj stop
      refine ⟨x, dst, y, path, rfl, ran, ?_⟩
      unfold Physical.Seen
      rw [timing, delivered, windows, zero, last]
      exact ⟨ids, rfl, rfl, up, _, rfl, paid⟩

theorem measured {frames : List Blocks.Sample} {times : List (Nat × Nat)} {stop : Nat}
    (ok : w.Prepared m db h)
    (cert : check w m init reader = true)
    (seen : measure w m init h =
      some (frames, Blocks.read frames, (stop, stop) :: times, 0, stop, true))
    (ids : frames.map Blocks.Sample.id = d.frames.map (native w.t.fixed))
    (paid : Physical.Reads db w.t.c h
      (Blocks.rules w.t.fixed w.t.c k d) frames times) :
    h.Valid db ∧
    Versioned.Aligned k d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q (w.adapter h) w.t.pages w.t.f w.t.q (some reader) :=
  checkedAt ok cert (sampled seen ids paid)

end Update.Descent.Versioned.Slot
