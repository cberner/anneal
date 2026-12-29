-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyStart
import OrderedVerify

namespace EmptyEdit
open EditCheck (Case)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

def base : Config := ⟨4096, none, none, fun _ _ => False⟩

noncomputable def word :=
  witnessCase (sequential 11) 11 true (Direct.words base)
    resume (call WriteSeq.body_11 true)

noncomputable def slice :=
  witnessCase (sequential 10) 10 false (Direct.slices base)
    resume (call WriteSeq.body_10 false)

noncomputable def wordTb :=
  witnessCase (borrows 11) 11 true (Direct.words base)
    resumeTb (call WriteMir.body_11 true)

noncomputable def sliceTb :=
  witnessCase (borrows 10) 10 false (Direct.slices base)
    resumeTb (call WriteMir.body_10 false)

theorem wordCheck : check word Direct.Calls.deleteWord = true := by
  redb_kernel_refl

theorem sliceCheck : check slice Direct.Calls.deleteBytes = true := by
  redb_kernel_refl

theorem wordTbCheck : check wordTb Direct.Calls.deleteWord = true := by
  redb_kernel_refl

theorem sliceTbCheck : check sliceTb Direct.Calls.deleteBytes = true := by
  redb_kernel_refl

end EmptyEdit

namespace EmptyEdit
open EditCheck (Case)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

-- Exercise the actual receipt. Prove that its local premises hold
-- for this call, obtain a raw machine return, then observe the map
-- law, value and root on *every* raw return.
def ExampleRun {σ : Type} (t : Case σ) (b : Direct.Instance) (post : Post) :=
  ∃ q : Schedule, q.requests = [] ∧ q.Straight [] [] ∧
    ∃ x, (Memory.Start t.e t.id (Call.cut t.fixed t.c absent bytes) b
      (Driver.initial t.c bytes true absent) emptyStore () q (adapter t) t.pages t.q x ∧
      Caller.Aligned t.e t.id (Call.cut t.fixed t.c absent bytes) b
        (Driver.initial t.c bytes true absent) emptyStore () q (adapter t) t.pages t.f t.q) ∧
      Caller.Shape t.e (adapter t).service x ∧
      (∃ out, Run t.e (adapter t).service (.done (.returned out)) x) ∧
      ∀ out, Run t.e (adapter t).service (.done (.returned out)) x →
        Invoked t.e t.f t.q out ∧
        out.ret = success ∧ Memory.value t.pages (emptyStore.read ()) out = some none ∧
        Memory.root t.e.program t.id t.q out.callerMem = some none ∧
        Memory.owed t.pages out = some none ∧
        post (emptyStore.read ()) 0 none bytes none none (emptyStore.read ()) none 0

private theorem applyLaw {σ : Type} {t : Case σ} {b : Direct.Instance}
    {q : Schedule} {post : Post}
    (rs : q.requests = []) (idle : q.Straight [] [])
    (cert : check t b = true)
    (law : Caller.Certified t.e t.id (Call.cut t.fixed t.c absent bytes) b
      (Driver.initial t.c bytes true absent) emptyStore () q
      (fun y r => y = () ∧ r.Reads t.fixed (emptyStore.read y) none ∧
        r.header = some absent ∧ post (emptyStore.read ()) 0 none bytes none none
          (emptyStore.read y) none 0))
    (back : Caller.FromReturn t.e t.id (Call.cut t.fixed t.c absent bytes) b
      (Driver.initial t.c bytes true absent) emptyStore () q
      (fun y r => y = () ∧ r.Reads t.fixed (emptyStore.read y) none ∧
        r.header = some absent ∧ post (emptyStore.read ()) 0 none bytes none none
          (emptyStore.read y) none 0))
    (paid : (record t.e t.f t.q [15]).isSome = true) :
    ExampleRun t b post := by
  obtain ⟨x, witness⟩ := ready rs idle cert
  obtain ⟨out, shape, all⟩ := invoke t.f law witness rfl back paid
  refine ⟨q, rs, idle, x, witness, shape, out, ?_⟩
  intro out raw
  obtain ⟨ran, _, ⟨_, old, header, map⟩, value, root, drops⟩ := all out raw
  exact ⟨ran, old, value none old, (root none header).1, drops.1 old, map⟩

theorem exercise :
    let u := Output true (Direct.words base) compareWords
    let v := Output false (Direct.slices base) compareBytes
    (ExampleRun word Direct.Calls.deleteWord u ∧
     ExampleRun wordTb Direct.Calls.deleteWord u) ∧
    (ExampleRun slice Direct.Calls.deleteBytes v ∧
     ExampleRun sliceTb Direct.Calls.deleteBytes v) := by
  obtain ⟨_, _, _, _, _, _, _, updates, _⟩ := Ordered.verify
  obtain ⟨_, _, _, _, _, words, slices⟩ := updates
  obtain ⟨_, rs, idle, ⟨⟨_, _, s, t⟩, seq, tb⟩, _⟩ :=
    (words base).1 Unit emptyStore () bytes (fun _ => rfl)
  obtain ⟨_, rs', idle', ⟨⟨_, _, u, v⟩, seq', tb'⟩, _⟩ :=
    (slices base).1 Unit emptyStore () bytes (fun _ => rfl)
  exact ⟨⟨applyLaw rs idle wordCheck seq s (congrArg Option.isSome wordRecord),
    applyLaw rs idle wordTbCheck tb t (congrArg Option.isSome wordTbRecord)⟩,
    ⟨applyLaw rs' idle' sliceCheck seq' u (congrArg Option.isSome sliceRecord),
    applyLaw rs' idle' sliceTbCheck tb' v (congrArg Option.isSome sliceTbRecord)⟩⟩

end EmptyEdit
