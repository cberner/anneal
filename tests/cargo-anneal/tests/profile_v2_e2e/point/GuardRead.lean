-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardSpec
import FieldBounds

namespace Point
open Spec Fields Dispatch

-- Even when another owner releases its handle, holding this clone
-- excludes the transition that would make the allocation reusable.
theorem Held.image {r b} (live : Held r b) :
    0 < b.count ∧ b.bytes = r.image := by
  induction live with
  | cloned step => cases step; exact ⟨Nat.succ_pos _, rfl⟩
  | later _ step pos ih =>
    refine ⟨pos, ?_⟩
    cases step with
    | retain => exact ih.2
    | drop => exact ih.2
    | reuse => exact False.elim ((Nat.lt_irrefl 0) ih.1)

theorem makeGuard (fixed : Bool) (r : Snapshot) (a : List Data)
    (i lo hi : Nat) : MakeGuard fixed r (.fields a) i lo hi := by
  cases fixed <;>
    exact ⟨.call rfl (.jump rfl (.call rfl (.call rfl (.done rfl rfl)))),
      .jump rfl (.done rfl rfl)⟩

theorem decode (fixed : Bool) (v : Bytes) (hv : typed fixed v) :
    Trace (if fixed then GetMir.body_21 else GetMir.body_20)
      [.bytes v] [] (asValue fixed v) := by
  cases fixed with
  | false => exact .done rfl rfl
  | true => exact .check rfl (hv rfl) (.jump rfl (.jump rfl (.done rfl rfl)))

private theorem value (fixed : Bool) (g : Guard) (v : Bytes)
    (slice : Slice g.source.image g.offset (g.offset + g.size) v)
    (bound : g.source.image.length < 18446744073709551616) :
    Trace (valueBody fixed) (valueArgs g)
      [.call 19 [.tagged 0 [g.source.handle]] (.page g.source.image),
        .call (if fixed then 21 else 20) [.bytes v] (asValue fixed v)]
      (asValue fixed v) := by
  have small : ¬2 ^ 64 ≤ g.offset + g.size :=
    Nat.not_le.mpr (Nat.lt_of_le_of_lt slice.bound bound)
  have ok := And.intro (Nat.le_add_right g.offset g.size) slice.bound
  have call : ∀ id result,
      Event.call id [.bytes v] result =
      Event.call id
        [.bytes ((g.source.image.drop g.offset).take
          (g.offset + g.size - g.offset))] result := by
    intro id result
    rw [slice.bytes]
  rw [call]
  cases fixed <;>
    exact .call rfl (.check rfl small
      (.check rfl ok (.call rfl (.done rfl rfl))))

theorem delivers {fixed v} (r : Snapshot) {lo hi : Nat}
    (bytes : Slice r.image lo hi v)
    (bound : r.image.length < 18446744073709551616)
    (hv : typed fixed v) :
    Delivers fixed (guardAt r lo hi) v := by
  have h : lo ≤ hi := bytes.size ▸ Nat.le_add_right _ _
  have slice : Slice r.image lo (lo + (hi - lo)) v := by
    rw [Nat.add_sub_of_le h]
    exact bytes
  refine ⟨slice, ?_⟩
  intro b live
  change Held r b at live
  unfold ValueRead
  rw [live.image.2]
  exact ⟨.jump rfl (.call rfl (.jump rfl (.done rfl rfl))),
    value fixed _ _ slice bound, decode fixed v hv⟩

end Point
