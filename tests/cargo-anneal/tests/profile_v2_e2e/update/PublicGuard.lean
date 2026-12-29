-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAdapterSpec
import Init.RCases

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics
open Spec Dispatch TreeFlow

theorem encoded {x y : Option Root} (h : encode x = encode y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => cases h
  | some l =>
    cases y with
    | none => cases h
    | some r =>
      obtain ⟨⟨p, i, o⟩, c, n⟩ := l
      obtain ⟨⟨p', i', o'⟩, c', n'⟩ := r
      have checksum : c.toNat = c'.toNat := by
        simp only [encode, present, header, num, Data.tagged.injEq, Data.fields.injEq,
          List.cons.injEq, Data.word.injEq] at h
        exact h.2.1.2.1
      have eq : c = c' := by
        obtain ⟨⟨x, _⟩⟩ := c
        obtain ⟨⟨y, _⟩⟩ := c'
        change x = y at checksum
        cases checksum
        rfl
      cases eq
      cases h
      rfl

theorem image (s : Store) (g : Loan) :
    Guard.value s g.data =
      (g.backing.image s).bind (Guard.extract g.offset g.length) := by
  obtain ⟨src, lo, n, action⟩ := g
  cases src <;> rfl

private theorem current (s : Store) (src : Source)
    (ok : src.agrees s = true) : src.image s = some src.live := by
  cases src with
  | pending page bs =>
    change (s page == some bs) = true at ok
    exact eq_of_beq ok
  | pinned | owned | shared => rfl

theorem fromHandle (a : Pages) (s : Store) (out : Out)
    (ok : agrees a s out = true) : live a out = value a s out := by
  unfold live value readWith
  unfold agrees at ok
  split <;> try rfl
  rename_i raw ret
  rw [ret] at ok
  cases got : loan a out.callerMem raw with
  | none => rfl
  | some g =>
    change (match loan a out.callerMem raw with
      | some z => z.backing.agrees s | none => false) = true at ok
    rw [got] at ok
    simp only [Option.bind_eq_bind, Option.bind_some, current s g.backing ok]

private theorem owedBy (g : Loan) (c : Config) (p : Page)
    (bs : Bytes) (i : Nat) (v : Bytes) (kind : Guard.Kind)
    (same : g.data = Guard.payload c p bs i v kind) :
    g.owed = some (due c p i kind) := by
  obtain ⟨src, lo, n, action⟩ := g
  cases src with
  | pending page _ =>
    obtain ⟨region, index, order⟩ := page
    cases kind <;> cases same <;> rfl
  | pinned page image =>
    obtain ⟨region, index, order⟩ := page
    cases kind <;> cases same <;> rfl
  | owned | shared => cases kind <;> cases same <;> rfl

private theorem releases (p : Program) (id : Nat) (a : Pages)
    (input : Query) (out : Out) : Releases a (result a p id input out) := by
  constructor
  · intro empty
    change out.ret = _ at empty
    change owed a out = _
    rw [owed, empty]
    rfl
  · intro c page bs i v kind returned
    obtain ⟨raw, ret, read⟩ := returned
    change out.ret = _ at ret
    change (loan a out.callerMem raw).map Loan.data =
      some (Guard.payload c page bs i v kind) at read
    change owed a out = _
    rw [owed, ret]
    change (loan a out.callerMem raw).bind Loan.owed = _
    cases got : loan a out.callerMem raw with
    | none => rw [got] at read; cases read
    | some g =>
      rw [got] at read
      exact owedBy g c page bs i v kind (Option.some.inj read)

theorem observe (p : Program) (id : Nat) (fixed : Bool) (a : Pages)
    (input : Query) (s : Store) (out : Out) : Observes p id fixed a input s out := by
  refine ⟨?_, ?_, releases p id a input out⟩
  · intro old seen
    cases old with
    | none =>
      have h : out.ret = .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) := seen
      rw [value, readWith, h]
      rfl
    | some v =>
      obtain ⟨raw, g, success, read, _, ok⟩ := seen
      change out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) at success
      change (loan a out.callerMem raw).map Loan.data = some g at read
      cases fetched : loan a out.callerMem raw with
      | none => rw [fetched] at read; cases read
      | some l =>
        rw [fetched] at read
        cases read
        rw [image] at ok
        rw [value, readWith, success]
        change ((loan a out.callerMem raw).bind fun z =>
          (z.backing.image s).bind fun ys =>
            (Guard.extract z.offset z.length ys).bind fun x =>
              some (some x)) = some (some v)
        rw [fetched]
        cases data : l.backing.image s with
        | none => rw [data] at ok; cases ok
        | some bs =>
          rw [data] at ok
          change Guard.extract l.offset l.length bs = some v at ok
          change ((l.backing.image s).bind fun ys =>
            (Guard.extract l.offset l.length ys).bind fun x =>
              some (some x)) = some (some v)
          rw [data]
          change ((Guard.extract l.offset l.length bs).bind fun x =>
            some (some x)) = some (some v)
          rw [ok]
          rfl
  · intro h returned
    change (root p id input out.callerMem).map encode = some (encode h) at returned
    cases actual : root p id input out.callerMem with
    | none => rw [actual] at returned; cases returned
    | some r =>
      rw [actual] at returned
      have eq : r = h := encoded (Option.some.inj returned)
      cases eq
      exact ⟨rfl, rfl⟩

end Update.Machine.Memory
