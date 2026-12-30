-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyEdit
import EditProof
import UpdateVerify

namespace EmptyEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine

-- Demand a uniform fuel threshold and uniqueness, including successes
-- below that threshold. The caller supplies no terminal state.
def Invoked {σ : Type} (e : Engine σ) (f : Stub σ) (q : Query) (out : Out) :=
  (∃ n, ∀ k, Caller.invoke e f q (n+k) = some out) ∧
  (∀ k v, Caller.invoke e f q k = some v → v = out) ∧
  Caller.invoke e f q 3600 = some out ∧ Caller.heights e f q 3600 = true

-- Recover the public result, stack bound and exact service sequence
-- from one recorded call on either machine.
theorem recordedCall {σ : Type} {e : Engine σ} {f : Stub σ}
    {q ids out} (seen : record e f q ids = some out) :
    Invoked e f q out ∧
    ∃ x, e.initial q x ∧ Calls e f out ids x := by
  unfold record at seen
  cases start : e.boot q with
  | error => rw [start] at seen; cases seen
  | ok x =>
    rw [start] at seen
    obtain ⟨trace, ok, levels⟩ := inspect seen
    unfold Invoked Caller.invoke Caller.heights
    rw [start]
    exact ⟨⟨Caller.finite trace.run,
      fun _ _ run => trace.agrees (Caller.sound run), ok, levels⟩,
      x, start, trace⟩

theorem invoke {σ τ : Type} {e : Engine σ} {id : Nat} {m : Call.Method}
    {b : Direct.Instance} {init : Regs} {db : Direct.Backend τ} {before : τ}
    {q : Schedule} {a : Adapter σ τ} {pages : Memory.Pages}
    {input : Query} {x : σ} {post : τ → Result → Prop}
    (f : Stub σ) (law : Caller.Certified e id m b init db before q post)
    (ready : Memory.Start e id m b init db before q a pages input x ∧
      Caller.Aligned e id m b init db before q a pages f input)
    (service : a.service = Caller.serve e f)
    (reverse : Caller.FromReturn e id m b init db before q post)
    {ids : List Nat} (paid : (record e f input ids).isSome = true) :
    (∃ out, Run e a.service (.done (.returned out)) x) ∧
    Caller.Shape e a.service x ∧
    ∀ out, Run e a.service (.done (.returned out)) x →
      let held := a.held out.callerMem
      Invoked e f input out ∧ Direct.Run db m.config before q.requests held ∧
      post held (Memory.result pages e.program id input out) ∧
      Memory.Observes e.program id m.fixed pages input (db.read held) out := by
  obtain ⟨boot, _, state, _, owner, args, header, _, blocks⟩ := ready.1
  have enabled : Caller.Prepared e id m b init db before q a pages f input := by
    unfold Caller.Prepared
    rw [boot]
    refine ⟨state, owner, args, header, ?_⟩
    rw [← service]
    exact blocks
  obtain ⟨v, n, done, unique, _⟩ := law.2 a pages f input enabled
  have forward := done 0
  unfold Caller.invoke at forward
  rw [boot] at forward
  rw [service]
  have run := (law.1 f x v).1 _ forward
  have ⟨_, shape⟩ := reverse.1 f _ x v forward
  refine ⟨⟨v, run⟩, shape, ?_⟩
  intro out raw
  have got := (measured paid boot raw).1
  obtain ⟨depth, _, same, rest⟩ := reverse.2 _ _ _ _ ready.2 _ out got
  have eq := unique _ _ got
  subst v
  exact ⟨⟨⟨n, done⟩, same, got, depth⟩, rest⟩

def emptyStore : Direct.Backend Unit :=
  ⟨fun _ _ => none, fun _ _ => none, fun _ _ _ _ => False⟩

-- Extract the checker directly from the update receipt.
theorem checker : EditCheck.Worker.Law := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Update.verify
  exact checked.2.1

theorem plans : Update.Plan.Law := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Update.verify
  exact checked.2.2.1

theorem tables : Update.Table.Law := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, checked, _⟩ := Update.verify
  exact checked.2.2.2

end EmptyEdit

-- Both interpreters start the insertion examples with the same empty table.
namespace TableBytes
open Spec Update
open Direct.Example (Cache backend dir initialCache)

def empty : Table.Snapshot Cache := ⟨initialCache, dir, 0, none, 0⟩

theorem fresh {c : Config} (h : TreeFlow.RemovePath.Inputs c dir
    (backend.read initialCache)) : Table.Ready backend c empty :=
  ⟨fun _ => rfl, h, rfl, by decide, fun _ e => by cases e⟩

end TableBytes
