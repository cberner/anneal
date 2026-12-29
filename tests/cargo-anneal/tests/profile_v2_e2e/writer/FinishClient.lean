-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec
import VersionedClient
import VersionedFinish

namespace Update.Descent.Finisher
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine PlanDelete
open EditCheck.Witness (samePath)

variable {σ τ : Type} {w : EditCheck.Worker σ} {m : Call.Method} {init : Regs}
    {db : Direct.Backend τ} {h : Payment.History τ} {input : σ → Prop}
    {k : Bytes} {d : Subcall} {src : Supply} {xs : List Data} {r : Sample}

-- Stop before the finisher. Read both traces and the two cell
-- observations from one path through the native interpreter.
noncomputable def read (w : EditCheck.Worker σ) (m : Call.Method) (init : Regs)
    (h : Payment.History τ) (xs : List Data) : Option Sample := do
  let (z, dst) ← Client.locate w m init true
  let (y, path) ← w.t.trail (w.t.e.depth z) w.fuel z
  inspect w.t.fixed w.t.visible w.t.e (w.journal h).abi z y path xs dst

private theorem check {start : σ} {slot : Nat}
    (entered : ∀ x, input x → Client.At true w start slot
      ⟨0, init, w.q.events, w.q.drops, x⟩)
    (sample : ∃ y path, w.t.trail (w.t.e.depth start) w.fuel start = some (y, path) ∧
      Seen src w.t.fixed w.t.c db h w.t.visible w.t.e (w.journal h).abi
        start y path xs slot)
    (only : ∀ arg n, Driver.finish w.t.c arg n ∈ w.q.events →
      xs = [helper w.t.c, arg, .word n])
    (work : Versioned.Worker w.t.fixed k d w.t.e (w.journal h) db h w.t.visible
      w.t.c w.id w.b init w.q input) :
    Versioned.Worker w.t.fixed k d w.t.e (w.journal h) db h w.t.visible
      w.t.c w.id w.b init w.q input (some src) := by
  refine ⟨work.start, ?_, work.stores, work.exit⟩
  intro pc s es ds x t op j u tail rest z arrived step take lead
  intro y path segment
  obtain ⟨ok, same⟩ := work.advance _ _ _ _ _ _ _ _ _ _ _ _
    arrived step take lead y path segment
  refine ⟨?_, same⟩
  cases take with
  | jump | drop | check | call => exact ok
  | @finish arg n dst j new es ds effect write =>
    have here := Client.currentRow (a := w.journal h) rfl entered arrived
    have action := Client.skip here step (.finish effect write) lead segment
    obtain ⟨rfl, rfl⟩ := action.2 rfl
    obtain ⟨out, edges, trail, seen⟩ := sample
    obtain ⟨rfl, rfl⟩ := samePath EditCheck.one (EditCheck.Case.crossed trail) segment
    rw [only arg n (remains arrived (.head _))] at seen
    exact seen

theorem checked {reader : Option (σ → Option Out)}
    (ok : w.Prepared m db h)
    (old : h.Valid db ∧ Versioned.Aligned k d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q (w.adapter h) w.t.pages w.t.f w.t.q reader)
    (only : ∀ arg n, Driver.finish w.t.c arg n ∈ w.q.events →
      xs = [helper w.t.c, arg, .word n])
    (found : read w m init h xs = some r)
    (valid : r.Valid src w.t.fixed w.t.c db h xs) :
    h.Valid db ∧ Versioned.Aligned k d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q (w.adapter h) w.t.pages w.t.f w.t.q reader (some src) := by
  obtain ⟨physical, old⟩ := old
  refine ⟨physical, ?_⟩
  unfold Versioned.Aligned at old ⊢
  cases boot : w.t.e.boot w.t.q with
  | error => rw [boot] at old; exact False.elim old
  | ok x =>
    rw [boot] at old
    obtain ⟨start, owner, args, root, outer, inner, top, mid, work⟩ := old
    refine ⟨start, owner, args, root, outer, inner, top, mid, ?_⟩
    rw [ok.fixed, ok.config, ok.target] at work ⊢
    unfold read at found
    cases loc : Client.locate w m init true with
    | none => rw [loc] at found; cases found
    | some p =>
      obtain ⟨z, dst⟩ := p
      simp only [loc, Option.bind_eq_bind, Option.bind_some] at found
      apply check (xs := xs) (Client.locatedAt rfl loc boot) _ only work
      cases ran : w.t.trail (w.t.e.depth z) w.fuel z with
      | none => rw [ran] at found; cases found
      | some pair =>
        obtain ⟨y, path⟩ := pair
        rw [ran] at found
        exact ⟨_, _, rfl, r, found, valid⟩

-- Read the three parts of the replay from the same answer that
-- selected the public deletion. Match the logged writes and cell
-- with the independently measured sample.
def Replayed (src : Supply) (fixed : Bool) (c : Config) (arg : Data)
    (n : Nat) (r : Sample) (ops : List Request) :=
  Publish.services (!fixed) c n src.job.a.p src.grant.p arg = some r.replay ∧
  Publish.root src.job.xs src.grant.buf r.replay arg = some ops ∧
  Direct.Replay.Ended (!fixed) (Direct.Replay.tick (!fixed) 0
    (Finish.initial c r.initial arg n)) r.replay r.cell

theorem replayed {fixed c q arg n}
    (ready : src.Ready fixed c q) (member : Driver.finish c arg n ∈ q.events)
    (before : src.before = r.initial) (events : q.finish = r.replay)
    (after : q.effect = some r.cell) :
    Replayed src fixed c arg n r q.root := by
  obtain ⟨calls, root, cell, ran, ok⟩ := ready arg n member
  rw [before, events, Option.some.inj (ok.symm.trans after)] at ran
  rw [events] at calls root
  exact ⟨calls, root, ran⟩

-- Apply the rule to the same key, primitive plan and history as
-- the invocation. The frame sequence and reservation are fixed by
-- those inputs before inspecting the caller's result.
theorem invoke {s : Table.Snapshot τ} {ins del : Direct.Instance}
    {f : Feed.Supply} {pick : Separator} {fixed : Bool} {cmp : Compare}
    {c : Config} {q : Schedule} {t : View} {g : Rebuild.Grant}
    {job : RemovePath.Job} {cuts : Direct.Cuts.Path}
    {i : Table.Invocation σ τ} {out : Out} {reader : σ → Option Out}
    {pos : σ → Nat} {budget : Nat}
    (law : Table.Recursive fixed c cmp pick ins del db s f k none q)
    (selected : ∀ sub, BoundTo fixed c cmp pick db s f k none sub → sub = d)
    (tree : s.tree = some t) (found : lookup k t.rows ≠ none)
    (issued : Direct.Primitive.delete (f.input c cmp) pick s.directory
      (db.read s.version) c s.height t.root k true (fun z => z = (job, cuts, g)))
    (mode : Caller.ReturnSlot.Installed (removeId fixed) i.e reader)
    (valid : h.Valid db ∧ Table.FromVersions d fixed c ins del db s k none q
      i h pos (some reader) (some ⟨job, g, s.header⟩))
    (run : Caller.invoke i.e i.handler i.input budget = some out) :
    Supply.Ready ⟨job, g, s.header⟩ fixed c q ∧ Caller.ReturnSlot.Law ∧
    Table.Result fixed c cmp db s k none q i out ∧
    Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
    Versioned.Counted i.e i.handler i.input out pos q.requests.length ∧
    Caller.ReturnSlot.AtReturn (removeId fixed) i.e reader i.handler i.input out := by
  obtain ⟨sub, link, _, _, ⟨_, _, _, _, finish⟩, _⟩ := law
  cases selected sub link
  obtain ⟨j, path, grant, ret, ready, exit, useSlot⟩ := finish t tree rfl found
  have same : (j, path, grant) = (job, cuts, g) :=
    (ret (fun z => z = (job, cuts, g))).mp issued
  obtain ⟨rfl, pair⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  exact ⟨ready, exit, useSlot σ i h pos reader mode valid.1 valid.2 budget out run⟩

end Update.Descent.Finisher
