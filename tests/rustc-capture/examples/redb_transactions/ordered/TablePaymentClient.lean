-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TablePayment

namespace MVCC.TablePayment.Client
open PublicMap Reclaim PageEvents TableBytes

-- A first insertion never needs a second delivery to finish the
-- value guard. Use the concrete allocator steps already performed
-- by the caller. The returned root stays private to this writer.
theorem first (law : Law) {f now id h x a j y}
    (valid : Sound (api f).config now id h) (linked : MemoryOps.Aligned (api f).config h x)
    (ok : FiniteTable.Accepted f h.disk.arena.store none a)
    (empty : a.before.tree = none) (blank : start a = fun _ => none)
    (calls : PageEvents.Run f (start a) h x a.delivered j y) :
    ∃ q n out, ∃ result : TableCaller.Completion, let e := a.edit q n out
      FiniteTable.Returned a n out ∧ result.old = none ∧
      TableEvents.Call f h x none e result a.delivered j y ∧
      TableEvents.Installed f h x none e result a.delivered j y := by
  have scope : start a = PageScope.cache h.disk.arena.store a.before.tree := by
    rw [empty, blank]
    rfl
  obtain ⟨q, n, out, result, _, late, run, _, _, _, _, old, noneOwed, paid⟩ :=
    law f now id h x none a valid linked ok scope
  rw [empty] at old
  change result.old.map encode = none at old
  have missing : result.old = none := by
    cases back : result.old with
    | none => rfl
    | some => rw [back] at old; cases old
  cases noneOwed missing
  refine ⟨q, n, out, result, run, missing, ?_⟩
  have done := paid j y calls j y .nil
  rw [List.append_nil] at done
  exact done

-- A live pending erase precludes both skipping the callback and
-- choosing another physical page.
theorem erases {f cache due late} (drop : Drop f cache (some due) late) :
    late.map Delivery.target = [due.page] := by
  cases drop
  rfl

end MVCC.TablePayment.Client
