-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableEvents

namespace MVCC.TablePayment
open PublicMap Reclaim PageEvents TableBytes
open TableCaller (Completion)
open FiniteTable (Input)
open Update.Machine

-- A successful return can leave one last edit to the value guard.
-- Compute its page and image from the same memory and version. No
-- second call to the allocator can choose an alternative suffix.
inductive Drop (f : File) (cache : Spec.Store) : Option Memory.Removal → PageEvents.Version → Prop where
  | idle : Drop f cache none []
  | erase (d : Memory.Removal) {bs} (read : cache d.page = some bs) :
      Drop f cache (some d) [⟨d.page, some (Update.Guard.erased f.format bs d.slot)⟩]

def start (a : Input) := a.db.read a.before.version

def Paid (f : File) (h : Work) (x : MemoryOps.State) (r : Root) (a : Input)
    (e : TableCaller.Edit) (result : Completion) (late : PageEvents.Version) :=
  ∀ i z, PageEvents.Run f (start a) h x a.delivered i z →
    ∀ j y, PageEvents.Run f (readAt (start a) a.delivered) i z late j y →
      TableEvents.Call f h x r e result (a.delivered ++ late) j y ∧
      TableEvents.Installed f h x r e result (a.delivered ++ late) j y

-- Neither the old value, the returned root, the final transaction
-- state nor the actions of the guard are inputs. The service pays
-- the caller's log first, then whatever the returned guard requires.
def Law :=
  ∀ f now id h x r a, Sound (api f).config now id h →
    MemoryOps.Aligned (api f).config h x →
    FiniteTable.Accepted f h.disk.arena.store r a →
    start a = PageScope.cache h.disk.arena.store a.before.tree →
    ∃ q n out result due late, let e := a.edit q n out
      FiniteTable.Returned a n out ∧
      TableCaller.finish f e = some result ∧
      Memory.live a.test.pages out = some (result.old.map encode) ∧
      Memory.owed a.test.pages out = some due ∧
      Drop f (readAt (start a) a.delivered) due late ∧
      result.old.map encode = Spec.lookup (encode a.key) (Update.rows a.before.tree) ∧
      (result.old = none → late = []) ∧
      Paid f h x r a e result late

end MVCC.TablePayment
