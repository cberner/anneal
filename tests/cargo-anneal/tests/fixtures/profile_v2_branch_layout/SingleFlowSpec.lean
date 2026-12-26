-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutFlowSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def portion (page : Bytes) (l r : Nat) := (page.drop l).take (r - l)

def entryAt (c : Config) (page : Bytes) (i : Nat) : Entry :=
  let k := LeafEdit.keyAt c page
  let v := LeafEdit.valueAt c page
  (portion page (k i) (k (i + 1)), portion page (v i) (v (i + 1)))

def entryPair (kv : Entry) := Data.fields [.bytes kv.1, .bytes kv.2]

structure Single where
  c : Config
  p : Page
  page : Bytes
  i : Nat
  q : Page

namespace Single

def a (s : Single) : Cut := ⟨s.c, s.p, s.page, [s.i], s.q⟩
def k (s : Single) := LeafEdit.keyAt s.c s.page
def v (s : Single) := LeafEdit.valueAt s.c s.page
def start (s : Single) := s.v s.i
def stop (s : Single) := s.v (s.i + 1)
def keySpan (s : Single) := Data.range (s.k s.i) (s.k (s.i + 1))
def valueSpan (s : Single) := Data.range s.start s.stop
def kv (s : Single) := entryAt s.c s.page s.i

def wanted (want : Bool) := if want then present (guard 10) else absent

def output (s : Single) (allow own want : Bool) (d : Disposition) :=
  success (.fields [s.a.completed (one s.i) allow own d, wanted want, guard 11])

def input (s : Single) (allow want : Bool) :=
  [helper s.c, s.a.old, .word s.i, boolean want, boolean allow]

def change (s : Single) (want : Bool) : List Event :=
  let v := Data.fields [.word s.start, .word s.stop]
  let arg := [s.a.rd, Data.word s.i]
  let key := Data.bytes s.kv.1
  [.call Site.valueRange arg (present v)] ++
  (if want then
    [.call Site.entry arg (present (entryPair s.kv)), .call Site.entryKey [entryPair s.kv] key,
     .call Site.ownBytes [key] key, .call Site.savedKey [key] (guard 10)]
   else []) ++
  [s.a.readNumber, s.a.prepare, .call Site.keyWidth [] (width s.c.keyWidth),
   .call Site.removeLater [writable s.p, .word s.start, .word (s.stop - s.start), .word s.i,
     width s.c.keyWidth] (guard 11)]

def giveBack (s : Single) (own want : Bool) : List Event :=
  let page := Data.bytes s.page
  if own then
    [s.a.readNumber, s.a.shared,
     .call Site.free [allocator s.c, num s.p, tracking] unit] ++
    (if want then [.call Site.ownBytes [page] page, .call Site.sharedKey [page, s.keySpan] (guard 10)]
     else []) ++ [.call Site.sharedValue [page, s.valueSpan] (guard 11)]
  else
    (if want then [.call Site.clonePage [s.a.old] s.a.old,
      .call Site.keyGuard [s.a.old, s.keySpan] (guard 10)] else []) ++
    [s.a.readNumber, .call Site.defer [.token 5, num s.p] unit,
     .call Site.valueGuard [s.a.old, s.valueSpan] (guard 11)]

def move (s : Single) (own want : Bool) (d : Disposition) : List Event :=
  let ranges := Data.fields [s.keySpan, s.valueSpan]
  (match d with
    | .delete => []
    | .merge => [s.a.shared]
    | .rebuild => [s.a.rebuild]) ++
  .call Site.entryRanges [s.a.rd, .word s.i] (present ranges) :: s.giveBack own want

def rest (s : Single) (allow own want : Bool) (d : Disposition) :=
  (if allow && own then [Cut.compare d] else []) ++
  if Cut.fast allow own d then s.change want else s.move own want d

def Deletion (s : Single) (allow own want : Bool) (d : Disposition) :=
  Trace body_91 (s.input allow want)
    (opened s.c s.p s.page ++ [.call Site.pairCount [s.a.rd] (.word s.a.n),
      s.a.decideCall d, s.a.readNumber, s.a.permission own] ++
      s.rest allow own want d) (s.output allow own want d)

def Lookup (s : Single) (key : Bytes) (allow own found : Bool) :=
  let result := s.a.completed (one s.i) allow own s.a.choice
  let answer := success (.fields [result, present (guard 11)])
  let miss := success (.fields [subtree s.p, absent])
  Trace body_4 [helper s.c, s.a.old, .bytes key, boolean allow]
    (opened s.c s.p s.page ++
      [.call Site.position [s.a.rd, .bytes key] (.fields [.word s.i, boolean found])] ++
      if found then [.call Site.removeAt (s.input allow false)
        (s.output allow own false s.a.choice)] else [s.a.readNumber])
    (if found then answer else miss)

-- Success of remove_on_drop gives a pending write, which must be
-- applied exactly once before any subsequent use of this leaf.
def Deferred (s : Single) :=
  let args := [writable s.p, .word s.start, .word (s.stop - s.start),
    .word s.i, width s.c.keyWidth]
  Trace body_130 args [.call Site.deferredRemove args (.token 11)] (guard 11)

def Execution (s : Single) :=
  s.a.Execution ∧ s.Deferred ∧
  (∀ allow own want, s.Deletion allow own want s.a.choice) ∧
  (∀ key allow own, s.Lookup key allow own true)

end Single

end TreeFlow
