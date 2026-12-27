-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRiseSpec

namespace Direct.Splice
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Lift PlanDelete

-- Read and emit the same stream used to build the page contents.
-- A saved child keeps its own checksum. A child split contributes
-- a new key between its two children.
def emit (a : Branch) : List Item → List Event
  | [] => []
  | .node x :: xs => Publish.push x :: emit a xs
  | .key k :: xs => pushKey 34 k :: emit a xs
  | .keep i p :: xs =>
    Repair.slot a i p :: Repair.sum a i :: Publish.push (p, a.sum i) :: emit a xs
  | .copy i k :: xs =>
    .call 138 [a.rd, .word i] (present (.bytes k)) :: pushKey 33 k :: emit a xs

def state (x : Add) :=
  [(1, helper x.l.c), (2, x.a.old), (590, x.a.rd), (594, .word x.l.i),
    (603, x.sibling.arg), (737, branchBuilder)]

def actions (b : Bool) (x : Add) (p : Page) (ps : List Page) :=
  Repair.count x.a :: (Repair.allocate b x.l.c (x.a.ps.length + 1) ++
    emit x.a (x.emit 0 p []) ++ Repair.count x.a ::
      emit x.a (x.tail 0 ps x.a.ks))

def Prepared (b : Bool) (x : Add) :=
  let body := Path.insert b
  ∃ p ps, x.a.ps = p :: ps ∧
    Resume.borrow body
      (Resume.untilCall body (actions b x p ps) (Saved body 386 0 (state x)))
      362 (Rise.start x.l x.sibling)

def test (x : Add) :=
  Event.call 173 [branchBuilder] (.test x.split)

def retire (b : Bool) (x : Add) :=
  [Repair.page b x.a, Path.release x.l.p x.a.page, Repair.close x.l.c x.l.p]

def Built (b : Bool) (x : Add) (p : Page) :=
  let body := Path.insert b
  let out := forward x.r (p, stale) none
  let es := test x :: (Repair.builder b p ++ retire b x)
  Resume.untilCall body es (Rise.finish b x.sibling.extra [] out)
    386 (Dispatch.pack (state x))

-- The split makes an owned copy of the promoted Cow before dropping
-- it and its page. Use the actual middle slot in the parent input.
def Split (b : Bool) (x : Add) (p q : Page) :=
  let body := Path.insert b
  let k := Cascade.middle x
  let out := forward x.r (p, stale) (some (k, q, stale))
  let es := [test x, .call 160 [branchBuilder]
    (success (.fields [writable p, .bytes k, writable q])), Repair.numberOf b p]
  let after := [Repair.numberOf b q, Repair.drop q, Repair.drop p] ++ retire b x
  Resume.untilCall body es
    (Resume.copyBytes body k
      (Resume.untilCall body after (Rise.finish b x.sibling.extra [] out)))
    386 (Dispatch.pack (state x))

end Direct.Splice
