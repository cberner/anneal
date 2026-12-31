-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutGuardSpec
import GuardRemove

namespace MutCursor
open Spec
open Scan (Data ok present)

variable {a : Profile} {i : Image} {e : Entry} {s : Store} {fixed : Bool}

private theorem passive (fixed : Bool) (back : Dispatch.Data) (lo n : Nat) :
    Update.Guard.Quiet fixed (Update.oldGuard back lo n Point.absent) := by
  cases fixed <;> exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))

private theorem owned_reads {bs} (s : Store) (read : OwnedRead fixed bs) :
    ReadsGuard fixed s
      (Update.oldGuard (.tagged 2 [.page bs]) 0 bs.length Point.absent) bs := by
  refine ⟨?_, _, _, _, read.1.1, read.1.2, read.2⟩
  change Update.Guard.extract 0 bs.length bs = some bs
  rw [Update.Guard.extract, Nat.zero_add, ite_eq_left (Nat.le_refl _),
    List.drop_zero, List.take_of_length_le (Nat.le_refl _)]

private theorem pinned {g : Point.Guard} {bs} (s : Store)
    (d : Point.Delivers fixed g bs) : ReadsGuard fixed s g.repr bs := by
  have tr := d.2 _ (.cloned (.clone 0))
  refine ⟨?_, _, _, _, tr.1, tr.2.1, tr.2.2⟩
  change Update.Guard.extract g.offset g.size g.source.image = some bs
  have bytes := d.1.bytes
  rw [Nat.add_sub_cancel_left] at bytes
  rw [Update.Guard.extract, ite_eq_left d.1.bound, bytes]

private theorem decode_pair {k v key val}
    (left : decodeGuard s k = some key) (right : decodeGuard s v = some val) :
    decodePair s (ok (present (.fields [k, v]))) = some (key, val) := by
  rw [Scan.ok, Scan.present, decodePair, left, right]
  rfl

private theorem retained {p page} (held : s p = some page) (lo hi : Nat) :
    decodeGuard s (access p lo hi) =
      some (Point.guardAt ⟨p, page⟩ lo hi).repr := by
  rw [access, Scan.absent, Scan.unit, decodeGuard, held]
  rfl

private theorem shared_page {p page} (held : s p = some page) (lo hi : Nat) :
    decodeGuard s (arc p lo hi) =
      some (Update.oldGuard (.tagged 3 [.page page]) lo (hi - lo) Point.absent) := by
  rw [arc, Scan.absent, Scan.unit, decodeGuard, held]
  rfl

private theorem observed {out} (seen : Gives a i (some e) out) :
    ReturnedGuards a i (ok out) e (Update.Guard.Quiet a.fixed) := by
  cases seen with
  | page _ read =>
    obtain ⟨_, stored, k, v⟩ := read
    exact ⟨_, _, decode_pair (retained stored _ _) (retained stored _ _),
      pinned _ k, pinned _ v, passive _ _ _ _, passive _ _ _ _⟩
  | copy key value =>
    exact ⟨_, _, rfl, owned_reads _ key, owned_reads _ value,
      passive _ _ _ _, passive _ _ _ _⟩

-- Only a delayed removal gives its value exclusive use of the page.
-- In that case the key lives in a separate allocation.
private theorem pop_key {p : Plan} {n}
    (stored : i.db (p.guard n).page = some p.job.a.page)
    (range : Fields.Slice p.job.a.page (p.guard n).keyLo (p.guard n).keyHi e.1)
    (read : KeyReads a.fixed (p.guard n) p.job.a.page e.1) :
    ∃ k, decodeGuard i.db (p.key n e) = some k ∧
      ReadsGuard a.fixed i.db k e.1 ∧ Update.Guard.Quiet a.fixed k := by
  obtain ⟨copy, shared, held, decode⟩ := read
  unfold Plan.key
  cases p.job.delayed with
  | true =>
    exact ⟨_, rfl, owned_reads _ ⟨copy, decode⟩, passive _ _ _ _⟩
  | false =>
    let g := p.guard n
    have fits : g.keyLo + (g.keyHi - g.keyLo) ≤ p.job.a.page.length := by
      rw [Nat.add_sub_of_le (range.size ▸ Nat.le_add_right _ e.1.length)]
      exact range.bound
    have bytes : Update.Guard.extract g.keyLo (g.keyHi - g.keyLo)
        p.job.a.page = some e.1 := by
      rw [Update.Guard.extract, ite_eq_left fits, range.bytes]
    cases p.job.own with
    | false =>
      exact ⟨_, retained stored _ _,
        ⟨bytes, _, _, _, held.1, held.2, decode⟩, passive _ _ _ _⟩
    | true =>
      exact ⟨_, shared_page stored _ _,
        ⟨bytes, _, _, _, shared.1, shared.2, decode⟩, passive _ _ _ _⟩

private theorem removed {p : Plan} {n} (cfg : p.job.a.c = a.cfg)
    (slot : p.job.a.ids = [n]) (old : OldPair a i p n e) :
    ReturnedGuards a i (ok (present (p.guards n e))) e
      (fun v => Update.Guard.Drops a.fixed a.cfg v p.job n) := by
  obtain ⟨stored, _, slices, read, lo, hi, returned⟩ := old
  obtain ⟨key, keyOut, keyRead, keyDrop⟩ :=
    pop_key (a := a) (e := e) stored slices.1 read
  refine ⟨key, _, decode_pair keyOut ?_, keyRead,
    ⟨Update.Guard.bytesOf returned _ i.db (fun _ => stored),
      Update.Guard.reads returned _⟩, keyDrop,
    Update.Guard.drops slot a.fixed a.cfg e.2⟩
  dsimp only [Plan.value, Update.Guard.source]
  rw [lo, hi, cfg]
  cases p.job.delayed with
  | true => rfl
  | false =>
    cases p.job.own with
    | false => exact retained stored _ _
    | true => exact shared_page stored _ _

theorem guardLaw : GuardLaw where
  copy := by
    intro fixed s bs
    refine ⟨_, rfl, ?_⟩
    cases fixed <;> exact .jump rfl (.done rfl rfl)
  read _ _ _ _ := observed
  remove _ _ _ _ _ := removed

end MutCursor
