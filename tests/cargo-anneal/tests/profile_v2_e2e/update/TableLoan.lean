-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicGuard
import TableRunSpec

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Machine

-- Use the forward implications only. Direct case analysis keeps
-- quotient soundness out of the receipt.
private theorem boundSome {α β : Type} {a : Option α} {f : α → Option β} {b : β}
    (ok : a.bind f = some b) : ∃ x, a = some x ∧ f x = some b := by
  cases a with
  | none => cases ok
  | some x => exact ⟨x, rfl, ok⟩

private theorem mappedSome {α β : Type} {a : Option α} {f : α → β} {b : β}
    (ok : a.map f = some b) : ∃ x, a = some x ∧ f x = b := by
  cases a with
  | none => cases ok
  | some x => exact ⟨x, rfl, Option.some.inj ok⟩

-- A successful decode with no outstanding removal cannot expose
-- the private image of a pending page. All other sources contain
-- their own live bytes, independently of the current transaction.
theorem available {pages out} (s : Store) (empty : Memory.owed pages out = some none) :
    Memory.agrees pages s out = true := by
  unfold Memory.agrees
  split
  · rename_i raw ret
    unfold Memory.owed at empty
    rw [ret] at empty
    change (Memory.loan pages out.callerMem raw).bind Memory.Loan.owed = _ at empty
    obtain ⟨g, read, due⟩ := boundSome empty
    rw [read]
    obtain ⟨src, _, _, release⟩ := g
    cases src <;> try rfl
    unfold Memory.Loan.owed at due
    split at due <;> cases due
    rename_i impossible
    exact False.elim (impossible _ _ rfl)
  · rfl

variable {a : Memory.Pages} {cm : CallerMemory} {raw : Val}
    {p : Page} {current : Bytes} {lo n : Nat} {action : Data}

private theorem resolved (ok : Memory.source a cm raw = some (.pending p current)) :
    ∃ h, raw = .adtVal 1 (.tuple [.bytes h]) ∧ h.length = 48 ∧
      a.writable cm h = some (p, current) := by
  unfold Memory.source at ok
  split at ok
  · split at ok
    · obtain ⟨_, _, bad⟩ := mappedSome ok
      cases bad
    · cases ok
  · split at ok
    · rename_i len
      obtain ⟨⟨_, _⟩, read, same⟩ := mappedSome ok
      cases same
      exact ⟨_, rfl, Nat.eq_of_beq_eq_true len, read⟩
    · cases ok
  · split at ok
    · obtain ⟨_, _, bad⟩ := mappedSome ok
      cases bad
    · cases ok
  · split at ok
    · obtain ⟨_, _, bad⟩ := mappedSome ok
      cases bad
    · cases ok
  · cases ok

private theorem token
    (ok : Memory.loan a cm raw = some ⟨.pending p current, lo, n, action⟩) :
    ∃ h, (∃ start len drop, raw = .tuple [.adtVal 1 (.tuple [.bytes h]),
      start, len, drop, .unit]) ∧ h.length = 48 ∧ a.writable cm h = some (p, current) := by
  unfold Memory.loan at ok
  split at ok
  · obtain ⟨src, read, ok⟩ := boundSome ok
    obtain ⟨_, _, same⟩ := boundSome ok
    cases same
    obtain ⟨h, rfl, len, reply⟩ := resolved read
    exact ⟨h, ⟨_, _, _, rfl⟩, len, reply⟩
  · cases ok

private theorem pending {r : Memory.Removal} {g : Memory.Loan}
    (due : g.owed = some (some r)) :
    ∃ b lo n, g = ⟨.pending r.page b, lo, n,
      .tagged 1 [.word r.slot, .column r.width]⟩ := by
  obtain ⟨src, lo, n, action⟩ := g
  dsimp only [Memory.Loan.owed] at due
  split at due <;> cases due
  exact ⟨_, _, _, rfl⟩

theorem readback {store : Store} {out : Out} {old : Option Bytes}
    (seen : Memory.value a store out = some old) : Readback a store out old := by
  constructor
  · intro clear
    exact (Memory.fromHandle _ _ _ (available store clear)).trans seen
  intro r due
  unfold Memory.owed at due
  split at due <;> try cases due
  rename_i raw ret
  obtain ⟨g, read, owed⟩ := boundSome due
  obtain ⟨bs, start, size, rfl⟩ := pending owed
  obtain ⟨h, shape, width, handle⟩ := token read
  rw [Memory.value, Memory.readWith, ret] at seen
  change ((Memory.loan a out.callerMem raw).bind fun z =>
    (z.backing.image store).bind fun ys =>
      (Memory.select z.offset z.length ys).bind fun x => some (some x)) = some old at seen
  rw [read] at seen
  change ((store r.page).bind fun ys =>
    (Memory.select start size ys).bind fun x => some (some x)) = some old at seen
  obtain ⟨image, saved, value⟩ := boundSome seen
  obtain ⟨v, slice, same⟩ := boundSome value
  cases same
  refine ⟨raw, start, size, h, bs, image, v, ret, read, shape, width,
    handle, rfl, saved, slice, ?_, ?_⟩
  · rw [Memory.agrees, ret]
    change (match Memory.loan a out.callerMem raw with
      | some z => z.backing.agrees store | none => false) = true ↔ _
    rw [read]
    change ((store r.page == some bs) = true) ↔ image = bs
    rw [saved, beq_iff_eq, Option.some.injEq]
  · rw [Memory.live, Memory.readWith, ret]
    change ((Memory.loan a out.callerMem raw).bind fun z =>
      (Memory.select z.offset z.length z.backing.live).bind fun x =>
        some (some x)) = some (some v) ↔ _
    rw [read]
    change ((Memory.select start size bs).bind fun x =>
      some (some x)) = some (some v) ↔ _
    cases Memory.select start size bs <;> simp only [
      Option.bind_none, Option.bind_some, Option.some.injEq, reduceCtorEq]

end Update.Table
