-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySendSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

def saved (b : Bool) (a : Leaves) :=
  let n := Event.call 50 [a.cut.rd] (.word a.cut.n)
  Publish.read b a.cut ++
    [n, n, Event.call 115 [a.sel] (.word a.ids.length)]

def lookup (b : Bool) (a : Leaves) :=
  let q := a.m.q
  [count a.p.a, slot a.p.a a.p.neighbor q, Path.load a.c q a.peer,
     Event.call (Path.memory b) [a.m.peer] (.page a.peer),
     .call (Path.fixed b) [] (width a.c.keyWidth),
     .call (Path.fixed b) [] (width a.c.valueWidth),
     .call 49 [.page a.peer, width a.c.keyWidth, width a.c.valueWidth] a.rd,
     .call 172 [allocator a.c] (.word a.c.pageSize),
     .call 108 [a.rd, .word a.c.pageSize] (.test a.large)]

def makeLeaf (b : Bool) (a : Leaves) (n : Nat) :=
  [Event.call (Path.fixed b) [] (width a.c.keyWidth),
   .call (Path.fixed b) [] (width a.c.valueWidth),
   .call 69 [allocator a.c, tracking, .word n,
     width a.c.keyWidth, width a.c.valueWidth] leafBuilder]

def rows (a : Leaves) := Event.call 124 [leafBuilder, a.cut.rd, a.sel] unit

def mix (b : Bool) (a : Leaves) :=
  let all := Event.call 73 [leafBuilder, a.rd, absent] unit
  Event.call 50 [a.rd] (.word a.n) :: (makeLeaf b a (a.cut.kept + a.n) ++
    if a.p.i < a.p.neighbor then [rows a, all] else [all, rows a])

def Combined (b : Bool) (a : Leaves) (xs ys : List Entry) (x : Joined)
    (u : Reply) :=
  Finished b a.c (a.p.rebuilt x) u ∧
  Sweep b a.m u.arg (saved b a ++ (lookup b a ++ [count a.p.a]))
    (mix b a ++ deliver b a.m (Rebuild.divide a.c (together a xs ys)) x)

-- Keep the large singleton in its current slot. The parent builder
-- copies the old branch, then replaces only the edited child. The
-- old sibling remains live after the reader releases its lease.
def exchange (b : Bool) (a : Leaves) (out : Data) :=
  makeLeaf b a a.cut.kept ++ [rows a,
    .call 162 [leafBuilder] (success (writable a.q)),
    .call 146 [branchBuilder, a.p.a.rd] unit, numberOf b a.q,
    .call 40 [branchBuilder, .word a.p.i, num a.q, .word 999] unit] ++
    finish a.p out ++ retire a.p ++
    [drop a.q, Path.release a.m.q a.peer, .call 20 [.bytes a.page] unit]

def Spared (b : Bool) (a : Leaves) (u : Reply) :=
  Finished b a.c a.exchanged u ∧
  Started b a.p a.m.job.input
    (Resume.untilCall (repair b) (saved b a ++ lookup b a)
      (Resume.borrow (repair b)
        (Resume.returned (repair b) (exchange b a u.arg) (success u.arg))))

end Direct.Repair
