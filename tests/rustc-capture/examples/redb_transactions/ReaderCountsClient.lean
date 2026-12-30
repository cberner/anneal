-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCounts

namespace MVCC.ReaderCounts.Client

open Readers Flow

variable {M : Type}

-- These are actual event suffixes with the two releases interchanged,
-- or with the snapshot guard lost before addRef.
theorem header_first (s : Snapshot M) :
    MirView.fold (ReaderCalls.register (some s)) (.pinned s)
      [.drop (payload 1), .drop (payload 8)] = none := rfl

theorem tracker_before_add (s : Snapshot M) :
    MirView.fold (ReaderCalls.register (some s)) (.fetched s)
      (ReadCode.unlock ++ [arm 13 0, derefMut 32 (payload 8)]) = none := rfl

-- Close the parent transaction, then the table, with an iterator alive.
-- Its second strong reference does not count as a second registration.
-- A separate reader keeps the same id after the last iterator drops.
theorem retained (laws : Law) (s : Snapshot M) (p : Other) (r : Readers M)
    (good : Valid r)
    (h : r.active 0 =
      some ⟨s, [⟨2, .ownedRange⟩, ⟨1, .table⟩, ⟨0, .transaction⟩]⟩) :
    let g : Registration M := ⟨s, [⟨2, .ownedRange⟩, ⟨1, .table⟩, ⟨0, .transaction⟩]⟩
    let t := release r 0 g ⟨0, .transaction⟩
    let f : Registration M := ⟨s, [⟨2, .ownedRange⟩, ⟨1, .table⟩]⟩
    let u := release t 0 f ⟨1, .table⟩
    let last : Registration M := ⟨s, [⟨2, .ownedRange⟩]⟩
    let v := release u 0 last ⟨2, .ownedRange⟩
    live r p = live t p ∧ live t p = live u p ∧
      unpin p s.id (live u p) = some (live v p) ∧
      count u s.id = count v s.id + 1 ∧ v.active 0 = none ∧
      ∀ a, r.active 1 = some a → a.snap = s → Holds v s := by
  intro g t f u last v
  have a := (laws.2.2 M r p good).2 0 g ⟨0, .transaction⟩ h
    (.tail _ (.tail _ (.head _)))
  have b := (laws.2.2 M t p a.1.1.1).2 0 f ⟨1, .table⟩ rfl (.tail _ (.head _))
  have c := (laws.2.2 M u p b.1.1.1).2 0 last ⟨2, .ownedRange⟩ rfl (.head _)
  refine ⟨Option.some.inj a.1.2.2.2, Option.some.inj b.1.2.2.2,
    c.1.2.2.2, c.1.1.2.2.2.2.2.2.1, rfl, ?_⟩
  intro other here eq
  exact ⟨1, other, here, eq⟩

end MVCC.ReaderCounts.Client
