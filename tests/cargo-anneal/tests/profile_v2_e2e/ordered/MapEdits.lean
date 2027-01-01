-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MapEditResult
import MapEditProgress
import UpdateVerify

namespace Ordered.Edit
open Trusted.MirSemantics
open Spec Dispatch TreeFlow PageLog Update Update.Machine Update.Table

variable {σ τ : Type} {fixed : Bool} {c : Config} {cmp : Compare}
    {db : Direct.Backend τ} {s : Snapshot τ} {k : Bytes} {value : Option Bytes}
    {ins del : Direct.Instance} {pick : Separator} {f : Feed.Supply}
    {q : Schedule} {task : Descent.Subcall}

-- Reading a later version of the same page is insufficient. Cut the
-- publication log at this particular return, preserving all intermediate
-- writes and retirements to the same address.
private theorem accepted {h : Payment.History τ} {held : τ}
    (paid : Descent.Versioned.Returned db c q h held) :
    q.requests.length ≤ h.writes.length ∧
      (through h q.requests.length).accepts db c q = true := by
  obtain ⟨⟨_, bound, exactBytes⟩, _⟩ := paid
  rw [List.drop_zero, Nat.sub_zero] at exactBytes
  exact ⟨bound, exactBytes⟩

theorem native (order : KeyOrder c cmp) (reads : Ordered.Law fixed c cmp)
    (ready : Ready db c s)
    (history : ByHistory task fixed c cmp ins del db s k value q) :
    Native fixed c cmp ins del db s k value q task := by
  intro σ i x h pos installed initial external valid localABI out run leased
  obtain ⟨z, path, last⟩ := Caller.Restrict.endpoint run
  have past := Caller.Past.follow .first path
  obtain ⟨outcome, read, paid, start, stop, _⟩ :=
    history σ i x h pos none none installed (by intro _ eq; cases eq)
      (by intro _ eq; cases eq) valid initial external localABI z out past last
  have owed : ∃ due, Memory.owed i.pages out = some due := by
    obtain ⟨_, _, _, _, due, _, _, _, charge, _⟩ := outcome
    exact ⟨due, charge⟩
  refine ⟨z, past, last, start, stop, ?_⟩
  rw [stop]
  exact ⟨(accepted paid).1, (accepted paid).2, paid.2,
    result order reads ready outcome (live read leased owed)⟩

theorem completes (known : Direct.Constructors (!fixed) q.events)
    (all : Publications.Complete q) (explains : Descent.Explains fixed c k q task)
    (plan : WorkerPlan fixed c ins del s k value q)
    (raw : Native fixed c cmp ins del db s k value q task) :
    Completes fixed c cmp ins del db s k value q task := by
  intro σ i x h pos installed initial valid localABI
  constructor
  · intro enough
    obtain ⟨out, run, paid⟩ := returned known all explains plan installed initial
      valid localABI enough
    obtain ⟨n, stable⟩ := Caller.finite run
    refine ⟨out, n, ?_, ?_, (accepted paid).2, paid.2, ?_⟩
    · intro j
      rw [Caller.invoke, initial]
      exact stable j
    · intro j v invoked
      rw [Caller.invoke, initial] at invoked
      obtain ⟨m, works⟩ := Caller.finite (Caller.sound invoked)
      have same := works n
      rw [Nat.add_comm, stable] at same
      exact Option.some.inj same.symm
    · intro leased
      obtain ⟨_, _, _, _, _, _, _, _, result⟩ :=
        raw σ i.serviceCall x h pos installed initial (fun _ _ _ _ r => r.2)
          valid localABI out run leased
      exact result
  · rintro ⟨out, n, stable, _⟩
    have run := stable 0
    rw [Caller.invoke, initial] at run
    exact available (Caller.sound run)

theorem checked (order : KeyOrder c cmp) (reads : Ordered.Law fixed c cmp)
    (ready : Ready db c s)
    (call : Table.Checked fixed c cmp pick ins del db s f k value q) :
    Checked fixed c cmp pick ins del db s f k value q := by
  intro σ t h budget a valid initial fits
  obtain ⟨out, n, all, only, saved, _, _, available, _, answer⟩ :=
    call σ t h budget valid initial fits
  refine ⟨replay (i := invocation t h q) (all 0), ⟨n + 0, out, all 0⟩, ?_⟩
  intro j v raw
  cases only j v raw
  exact ⟨saved, result order reads ready answer available⟩

theorem edits (order : KeyOrder c cmp) (reads : Ordered.Law fixed c cmp)
    (calls : Table.Plans fixed c cmp pick ins del) :
    Edits fixed c cmp pick ins del := by
  intro τ db contract s f k value ready space
  obtain ⟨⟨q, issued, all, ⟨_, check⟩, task, bound, explains, _, ⟨⟨_, history⟩, _⟩, _⟩,
      code⟩ := calls τ db contract s f k value ready space
  obtain ⟨known, plan⟩ := code q issued
  have raw := native order reads ready history
  exact ⟨q, task, issued, bound, explains, raw, completes known all explains plan raw,
    checked order reads ready check⟩

theorem law (tables : Table.Issued) (reads : Ordered.Production) : Law :=
  ⟨fun c => edits (WordOrder.total { c with valueWidth := some 8 })
      (reads.2.2.2.2.2.2.1 c) (tables.1 c),
   fun c => edits (ByteKeys.total { c with keyWidth := none, valueWidth := none })
      (reads.2.2.2.2.2.2.2 c) (tables.2 c)⟩

end Ordered.Edit
