-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageEvents

namespace MVCC.PageEvents.Client
open Reclaim PublicMap TableBytes

-- Removing a committed page from a private tree does not release
-- its bytes. The transaction's new version and an older reader can
-- legitimately disagree over this page.
theorem delayed (law : Law) (f : File) (s : Spec.Store) (h : Work) (x : MemoryOps.State)
    (old : Consistent h.disk.arena.store s)
    (p : Spec.Page) (bs : Spec.Bytes) (live : s p = some bs)
    (openTable : x.user ≠ .closed) (shared : PageCalls.Removed x (number p) false) :
    let v := [Delivery.mk p none]
    MemoryOps.Run (api f).config h x h (x.queue (number p) .data) ∧
    (backend s).read v p = none ∧ store h.disk.arena.store p = some bs := by
  have prior := old p bs live
  have calls : Run f s h x [⟨p, none⟩] h (x.queue (number p) .data) :=
    .step .nil (.defer p prior.1 (by change s p ≠ none; rw [live]; intro bad; cases bad)
      openTable shared)
  refine ⟨((law f s).2.2 _ _ _ _ _ old calls).1, ?_, prior.2⟩
  change PageLog.put s p none p = none
  exact ite_eq_left ⟨rfl, rfl, rfl⟩

theorem changed (s : Spec.Store) (p : Spec.Page) (a b : Spec.Bytes) (ne : a ≠ b) :
    ¬(backend s).publish [] p (some a) [⟨p, some b⟩] := by
  intro call
  have eq : [Delivery.mk p (some b)] = [Delivery.mk p (some a)] := call
  exact ne (Option.some.inj (congrArg Delivery.image
    (List.cons.inj eq.symm).1))

-- An empty tree cannot be built just by overwriting a page already
-- held elsewhere. A grant must extend the ledger and update the set.
theorem first (law : Law) (f : File) (h : Work) (x : MemoryOps.State)
    (p : Spec.Page) (bs : Spec.Bytes) :
    ¬Apply f (fun _ => none) h x ⟨p, some bs⟩ (h.write (number p) (decode bs)) x := by
  intro call
  obtain ⟨_, _, _, _, _, _, eq, _⟩ := (law f _).2.1 _ _ _ _ _ _ rfl call
  have impossible := congrArg (fun a => a.ledger.members.length) eq
  exact Nat.ne_of_lt (Nat.lt_succ_self _) impossible

end MVCC.PageEvents.Client
