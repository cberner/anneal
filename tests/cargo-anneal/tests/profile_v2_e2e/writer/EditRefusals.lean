-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditClient
import MergeEditClient

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Update Update.Machine
open Direct.Example (backend)
open Hit (c)
open WriterPage (raw)

-- Exchange the descent and the root build. There are still four
-- publications. They must be in the same order as the requests.
private noncomputable def swapped : Schedule :=
  let q := plan.q
  let es := q.events
  { q with events := (es.set 1 es[7]).set 7 es[1] }

example : Publications.Complete plan.q := by rfl

example : swapped.requests.length = 4 ∧
    (swapped.events.flatMap (Publications.writes swapped)).length = 4 ∧
    ¬ Publications.Complete swapped := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  have pages := congrArg (List.map PageLog.Request.target) same
  change [target 2, target 3, WriterPage.page, target 4] =
    [target 4, target 2, target 3, WriterPage.page] at pages
  cases pages

-- Changing a separator at byte 56 leaves both child numbers,
-- both checksums, the count and all leaf bytes intact.
private def wrongKey : Payment.History Direct.Example.Cache :=
  { history with writes := history.writes.take 3 ++
      [(target 4, some (branchBytes.set 56 2))] }

example : wrongKey.accepts backend c plan.q = false := by rfl

-- Keep the tracker and branch intact. A single changed value in
-- either published leaf must invalidate the public return.
private def reopened (l r : Spec.Bytes) : CallerMemory :=
  ⟨[⟨13, 0, .mut, [.init 4 none], true⟩, MergeEdit.live 2 l, MergeEdit.live 3 r,
    MergeEdit.live 4 branchBytes]⟩

example :
    savedOnReturn (reopened (leafBytes 0 8) (leafBytes 2 10)) = 4 := by rfl
example :
    savedOnReturn (reopened ((leafBytes 0 8).set 20 7)
      (leafBytes 2 10)) = 0 := by rfl
example :
    savedOnReturn (reopened (leafBytes 0 8)
      ((leafBytes 2 10).set 28 7)) = 0 := by rfl

-- A loan with the correct offset and size on the other new leaf
-- cannot witness the inserted value.
private def slot (i : UInt8) :=
  Val.tuple [lease i, raw .isize 20, raw .isize 8, .unit]

-- Expose both live leaves, even if the same bytes are supplied
-- for each. The lease must name the destination in the issued plan.
private noncomputable def both : Memory.Pages :=
  { splitPages with
    writable := fun cm h => do
      if WriterPage.token 48 2 h then
        some (target 2, ← Memory.buffer cm (EmptyEdit.ptr 15) 64)
      else splitPages.writable cm h }

-- Check that rejection below cannot be explained by a missing
-- handle, including when both pages expose the same image.
private noncomputable def resolved (left : Spec.Bytes) := do
  let .bytes h := lease 2 | none
  both.writable (reopened left (leafBytes 2 10)) h

example : resolved (leafBytes 0 8) = some (target 2, leafBytes 0 8) := by
  redb_kernel_refl
example : resolved (leafBytes 2 10) = some (target 2, leafBytes 2 10) := by
  redb_kernel_refl

private noncomputable def holds (left : Spec.Bytes) (i : UInt8) :=
  Memory.exclusive both (reopened left (leafBytes 2 10)) c
    plan.q.requests (key, value) (slot i)

example : holds (leafBytes 0 8) 3 = true := by redb_kernel_refl
example : holds (leafBytes 0 8) 2 = false := by redb_kernel_refl
example : holds (leafBytes 2 10) 3 = true := by redb_kernel_refl
example : holds (leafBytes 2 10) 2 = false := by redb_kernel_refl

end SplitEdit

namespace MergeEdit
open Update Update.Machine
open Direct.Example (backend)
open Hit (c)

-- The two remaining retirements must preserve the promoted page.
private def promoted (data : Spec.Bytes) : Trusted.MirSemantics.CallerMemory :=
  ⟨[⟨13, 0, .mut, [.init 4 none], true⟩, live 5 data]⟩

example : savedOnReturn (promoted result) = 4 := by rfl
example : savedOnReturn (promoted (result.set 28 7)) = 0 := by
      rfl

-- Promoting the sole child must also retire the old branch.
private def leaked : Payment.History Direct.Example.Cache :=
  { history with writes := history.writes.take 3 }

example : leaked.accepts backend c plan.q = false := by rfl

-- Retiring the sibling before storing its surviving rows changes
-- the service history even if the same final pages are live.
private def early : Payment.History Direct.Example.Cache :=
  { history with writes := [(right.root, none), (left.root, none),
    (grant.p, some result), (tree.root, none)] }

example : early.accepts backend c plan.q = false := by rfl

end MergeEdit
