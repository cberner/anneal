-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPlanSpec

namespace Direct.CutPath
open Spec Dispatch TreeFlow PlanDelete PageLog

def number (b : Bool) (s : Single) :=
  Event.call (Path.number b) [s.a.old] (num s.p)

def shared (s : Single) := Event.call 129 [s.a.old] (.page s.page)

def pending (prior : Data) (b : Bool) (s : Single) :=
  [Event.call 66 [s.a.rd, .word s.i]
      (present (.fields [.word s.start, .word s.stop])),
   number b s, Path.release s.p s.page,
   .call 171 [allocator s.c, num s.p] (success (writable s.p)),
   .call (Path.fixed b) [] (width s.c.keyWidth),
   .call 21 [writable s.p, .word s.start, .word (s.stop - s.start),
     .word s.i, width s.c.keyWidth] prior]

def transfer (b : Bool) (s : Single) (own : Bool) (d : Disposition) :=
  let prepare := match d with
    | .delete => []
    -- The repair record carries the bytes read by the parent. The
    -- guard below keeps the page handle for its later memory call.
    | .merge => [Event.call 129 [s.a.old] (.bytes s.page)]
    | .rebuild =>
      [.call 163 [helper s.c, s.a.rd, .word s.a.kept, s.a.ix]
        (success (num s.q))]
  prepare ++
    .call 60 [s.a.rd, .word s.i] (present (.fields [s.keySpan, s.valueSpan])) ::
    if own then [number b s, shared s, Path.release s.p s.page] else []

-- The caller asks for the value only. An owned page is snapshotted
-- before release. A committed page is instead kept by the guard and
-- queued for a future release. Check the two distinct closures.
def guards (prior : Data) (b : Bool) (s : Single) (own : Bool) (out : Data) : Resume.Next :=
  let body := erase b
  if own then
    Resume.borrow body
      (Resume.untilCall body [.call 166 [allocator s.c, num s.p, tracking] unit]
        (Resume.skip body 119 [.page s.page, s.keySpan]
          (Resume.returned body [.call 22 [.page s.page, s.valueSpan] prior]
            out)))
  else
    Resume.skip body 120 [s.a.old, s.keySpan]
      (Resume.untilCall body [number b s]
        (Resume.queue body s.p
          (Resume.returned body [.call 24 [s.a.old, s.valueSpan] prior]
            out)))

def decision (prior : Data) (b : Bool) (s : Single) (allow own : Bool) (d : Disposition) :=
  (if allow && own then
     [Event.call (eq b) [.tagged (tag d) [], .word 2] (.test (tag d = 2))]
   else []) ++
    if Cut.fast allow own d then pending prior b s else transfer b s own d

-- Only remove_on_drop can return before the release or queue step.
-- Both exits must produce the very same tuple used at the call site
-- in delete_leaf_helper, including the empty key guard.
def Route (prior : Data) (b : Bool) (s : Single) (allow own : Bool) (d : Disposition) :=
  let out := success (.fields [s.a.completed (one s.i) allow own d,
    Single.wanted false, prior])
  Dispatch.Path (erase b)
    (if Cut.fast allow own d then fun x => x = out else fun _ => False)
    (if Cut.fast allow own d then fun _ _ => False else guards prior b s own out)

def HitWith (prior : Data) (b : Bool) (s : Single) (allow own : Bool) :=
  let d := s.a.choice
  Planned b s.a ∧
  (d = .rebuild → Cut.fast allow own d = false → Built b s.a) ∧
  Route prior b s allow own d 0 (init (s.input allow false))
    ([.call (Path.memory b) [s.a.old] (.page s.page),
      .call (Path.fixed b) [] (width s.c.keyWidth),
      .call (Path.fixed b) [] (width s.c.valueWidth),
      .call 49 [.page s.page, width s.c.keyWidth, width s.c.valueWidth] s.a.rd,
      .call 50 [s.a.rd] (.word s.a.n),
      .call 177 [helper s.c, s.a.rd, s.a.ix] (s.a.result d),
      number b s,
      .call 179 [allocator s.c, num s.p] (boolean own)] ++
      decision prior b s allow own d)

-- The physical plan uses a fixed representative of the returned
-- guard. The public wrapper supplies its concrete payload to HitWith.
def Hit := HitWith (guard 11)

-- Follow the same search structure as Path.Walk. Its leaf frame
-- fixes both the selected position and the ownership answer.
def FoundFor (byte : Bool) (c : Config) (allow : Bool) : Driver.Search → Prop
  | .stop p page _ i q own =>
    Hit byte ⟨c, p, page, i, q⟩ allow own
  | .frame _ _ _ _ _ t _ => FoundFor byte c allow t

def FoundOn (c : Config) := FoundFor c.keyWidth.isNone c

end Direct.CutPath
