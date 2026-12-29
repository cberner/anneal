-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableContinue
import FlowFields
import FieldBounds

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {s : Snapshot τ} {f : Feed.Supply}
    {k : Bytes} {v : Option Bytes} {root : Option Child} {n : Nat}

-- Job is internal to the deletion proof. Once the guard is observed,
-- the backend has exactly the same choices using the guard alone.
theorem obligation {j : RemovePath.Job} {i : Nat} {held : τ} {old}
    (slot : j.a.ids = [i]) (item : j.xs[i]? = some (k, old))
    (progress : ∃ y, Direct.Release db c held j y)
    (pending : ∀ y, Direct.Release db c held j y →
      j.delayed = true → Guard.Pending c j (db.read held) (db.read y)) :
    let due := Memory.due c j.a.p i (Guard.source j)
    Deferred k (some old) due j.pending ∧
      ∀ y, Release db c held due y ↔ Direct.Release db c held j y := by
  dsimp only
  cases late : j.delayed with
  | false =>
    unfold Guard.source RemovePath.Job.pending
    rw [late]
    constructor
    · cases j.own <;> rfl
    · intro y
      rw [Direct.Release, late]
      cases j.own <;> rfl
  | true =>
    obtain ⟨after, drop⟩ := progress
    obtain ⟨_, _, _, image, _⟩ := pending after drop late
    have debt : j.pending = [⟨j.a.p, .erase j.xs [i] true⟩] := by
      rw [RemovePath.Job.pending, late, slot]
      rfl
    have exactWrite :
        effect c (db.read held) j.a.p (.erase j.xs j.a.ids true) =
          some (some (Guard.erased c j.a.page i)) := by
      rw [effect, image, slot]
      rfl
    unfold Guard.source
    rw [late]
    refine ⟨⟨j.xs, old, item, rfl, debt⟩, ?_⟩
    intro y
    rw [Direct.Release, late]
    constructor
    · rintro ⟨_, page, read, publish⟩
      cases Option.some.inj (image.symm.trans read)
      exact ⟨_, exactWrite, publish⟩
    · rintro ⟨out, wrote, publish⟩
      cases Option.some.inj (exactWrite.symm.trans wrote)
      exact ⟨rfl, _, image, publish⟩

-- The decoder accepts a returned value with no pending removal
-- only if its release field is empty. Replay the quiet destructor on
-- that guard, regardless of whether it owns or borrows the value.
theorem quietDrop {held : τ} {pages : Memory.Pages} {out : Out} {old}
    (debt : Memory.owed pages out = some none) :
    GuardDrop fixed c db held k old pages out none := by
  unfold Memory.owed at debt
  split at debt
  · rename_i ret
    exact Or.inl ret
  · rename_i raw ret
    change (Memory.loan pages out.callerMem raw).bind Memory.Loan.owed = _ at debt
    cases read : Memory.loan pages out.callerMem raw with
    | none => rw [read] at debt; cases debt
    | some g =>
      rw [read] at debt
      change g.owed = some none at debt
      refine Or.inr ⟨raw, g.data, ret, ?_, ?_⟩
      · rw [read]; rfl
      obtain ⟨src, lo, n, release⟩ := g
      have plain : release = absent := by
        dsimp only [Memory.Loan.owed] at debt
        split at debt <;> cases debt
        rfl
      subst release
      cases fixed <;> exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))
  · cases debt

-- Keep the actual guard while removing the internal job from the
-- result. The destructor and the physical request name the same slot
-- and the same bytes in the caller's private version.
theorem removedDrop {j : RemovePath.Job} {i : Nat} {held : τ} {old}
    {pages : Memory.Pages} {out : Out} {program id input}
    (slot : j.a.ids = [i]) (item : j.xs[i]? = some (k, old))
    (got : (Memory.result pages program id input out).Delivers
      (Guard.payload c j.a.p j.a.page i old (Guard.source j)))
    (debt : Memory.owed pages out = some (Memory.due c j.a.p i (Guard.source j)))
    (drops : Guard.Drops fixed c
      (Guard.payload c j.a.p j.a.page i old (Guard.source j)) j i)
    (progress : ∃ y, Direct.Release db c held j y)
    (release : ∀ y, Release db c held (Memory.due c j.a.p i (Guard.source j)) y ↔
      Direct.Release db c held j y)
    (finish : ∀ y, Direct.Release db c held j y →
      Direct.Run db c held j.pending y ∧
      (j.delayed = true → Guard.Pending c j (db.read held) (db.read y))) :
    GuardDrop fixed c db held k (some old) pages out
      (Memory.due c j.a.p i (Guard.source j)) := by
  cases late : j.delayed with
  | false =>
    unfold Guard.source at debt ⊢
    rw [late] at debt ⊢
    cases own : j.own <;> rw [own] at debt <;> exact quietDrop debt
  | true =>
    unfold Guard.source at got drops release ⊢
    rw [late] at got drops release ⊢
    rw [Guard.Drops, late] at drops
    obtain ⟨raw, ret, decoded⟩ := got
    obtain ⟨route, list⟩ := drops
    obtain ⟨y, dropped⟩ := progress
    obtain ⟨idx, same, _, image, count, _, offsets, valid, trace⟩ :=
      (finish y dropped).2 late
    have eq := (List.cons.inj (same.symm.trans slot)).1
    subst idx
    obtain ⟨page, atPage, fields⟩ := Fields.leaf_fields valid
    cases Option.some.inj (atPage.symm.trans image)
    refine ⟨raw, j.a.page, j.xs, old, ret, decoded, image, rfl, item, rfl,
      count, route, offsets, valid, TreeFlow.entry fields item, trace, ?_⟩
    intro after drop
    obtain ⟨run, pending⟩ := finish after ((release _).mp drop)
    rw [list] at run
    obtain ⟨idx, same, _, _, _, wrote, _⟩ := pending late
    have eq := (List.cons.inj (same.symm.trans slot)).1
    subst idx
    exact ⟨run, wrote⟩

end Update.Table
