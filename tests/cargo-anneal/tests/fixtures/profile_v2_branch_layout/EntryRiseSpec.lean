-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySendSpec

namespace Direct.Rise
open Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete Trusted.MirAst

-- Check the projected drop of the sibling field before discarding
-- the consumed tuple. It is empty for a redirect or no change.
-- The remaining cleanup reads the drop flags, including the one for
-- the old page. Moving the page into drop clears that flag.
def finish (b : Bool) (sibling : Data) (es : List Event) (out : Result)
    (pc : Nat) (s : Regs) :=
  let body := Path.insert b
  ∃ block t ty k,
    body.basicBlocks[pc]? = some block ∧
    statements s block.statements = some t ∧
    block.terminator =
      .drop ⟨603, [.field 2 ty]⟩ k .unreachable ∧
    atPlace t ⟨603, [.field 2 ty]⟩ = some sibling ∧
    Run body (success out.arg) k (put t 603 none) es

def start (l : Lift.Layer) (r : Result) := Dispatch.pack (Path.saved l r)

def same (b : Bool) (l : Lift.Layer) (r : Result) :=
  Resume.untilCall (Path.insert b) [Repair.page b l.a]
    (finish b absent [Path.release l.p l.a.page] (Lift.forward r l.root none))
    317 (start l r)

def patch (b : Bool) (l : Lift.Layer) (r : Result) (q : Page) :=
  let data := Data.page l.a.page
  let view := Data.fields [data]
  [Event.call 130 [writable q] data,
    .call 42 [data] view,
    .call 155 [view, .word l.i, num r.left.1, .word r.left.2.toNat] unit,
    Repair.numberOf b q]

def gate (b : Bool) (l : Lift.Layer) (own : Bool) :=
  [Repair.page b l.a, Repair.permit l.a own, Repair.page b l.a]

def installed (b : Bool) (l : Lift.Layer) (r : Result) :=
  Resume.untilCall (Path.insert b)
    (gate b l true ++
      [Path.release l.p l.a.page,
       Event.call 171 [allocator l.c, num l.p] (success (writable l.p))] ++
      patch b l r l.p ++ [Repair.drop l.p])
    (finish b absent [] (Lift.forward r (l.p, stale) none)) 324 (start l r)

def read (b : Bool) (l : Lift.Layer) :=
  Event.call (Path.memory b) [l.a.old] (.page l.a.page)

def clone (b : Bool) (l : Lift.Layer) (r : Result) (g : Rebuild.Grant) :=
  [Event.call 158 [allocator l.c, .word l.a.page.length, tracking]
      (success (writable g.p)),
    .call 130 [writable g.p] (.page g.buf), read b l,
    .copy g.buf 0 g.buf.length l.a.page] ++
  patch b l r g.p ++
  [Path.release l.p l.a.page, Repair.close l.c l.p, Repair.drop g.p]

def copied (b : Bool) (l : Lift.Layer) (r : Result) (g : Rebuild.Grant) :=
  let body := Path.insert b
  Resume.untilCall body (gate b l false ++ [read b l])
    (Resume.borrow body (Resume.untilCall body (clone b l r g)
      (finish b absent [] (Lift.forward r (g.p, stale) none)))) 324 (start l r)

end Direct.Rise
