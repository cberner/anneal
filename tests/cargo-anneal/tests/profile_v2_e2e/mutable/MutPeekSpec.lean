-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutInsertSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit)

variable {a : Profile}

def copiedPair (e : Entry) := Data.fields [owned e.1, owned e.2]

def OwnedRead (fixed : Bool) (bs : Bytes) :=
  Update.oldRead fixed (.tagged 2 [.page bs]) [] bs 0 bs.length Point.absent bs ∧
  Dispatch.Trace (if fixed then GetMir.body_21 else GetMir.body_20)
    [.bytes bs] [] (Point.asValue fixed bs)

-- Decode both guards, including a copy that outlives the buffer.
-- None is possible only when there is no row on the requested side.
inductive Gives (a : Profile) (i : Image) : Option Entry → Data → Prop where
  | empty : Gives a i none absent
  | page {e g} (back : Scan.Backed (a.world i.db reliable) g e)
      (read : Delivers a i g e) : Gives a i (some e) (present (guards g))
  | copy {e : Entry} (key : OwnedRead a.fixed e.1) (value : OwnedRead a.fixed e.2) :
    Gives a i (some e) (present (copiedPair e))

def newReader (p : Page) : Event :=
  ⟨.reader, [.number p, .resolver, .tag 0 []], Scan.fresh p, []⟩

def readSeek (p : Page) (k : Bytes) (reply state : Data) : Event :=
  ⟨.readSeek, [.mutable (Scan.fresh p), Scan.gap (.before k)], reply, [state]⟩

def readNext (p : Page) (x : Scan.Focus) (reply state : Data) : Event :=
  ⟨.readNext, [.mutable (Scan.cursor p x)], reply, [state]⟩

def readPair (g : Scan.Guard) : Event := ⟨.entryGuards, [g.data], guards g, []⟩

-- The scan projection uses .hint for the caller's hint, here None.
-- The detached cursor uses the same fetch history for seek and next.
def NewReader (w : Scan.World) (p : Page) :=
  Scan.Trace w .newCursor [.number p, .resolver, .hint] (.live []) (.live [])
    (Scan.fresh p) []

def ReadSeek (w : Scan.World) (p : Page) (k : Bytes) (after : Scan.History)
    (reply state : Data) :=
  Scan.Trace w .seek [.mutable (Scan.fresh p), Scan.gap (.before k)]
    (.live []) after reply [state]

def ReadNext (w : Scan.World) (p : Page) (x : Scan.Focus) (past : List Page)
    (after : Scan.History) (reply state : Data) :=
  Scan.Trace w .forward [.mutable (Scan.cursor p x)] (.live past) after reply [state]

def seekLog (p : Page) (k : Bytes) (x : Scan.Focus) :=
  [newReader p, readSeek p k accepted (Scan.cursor p x)]

inductive Detached (w : Scan.World) (p : Page) (e : Entry) :
    Scan.Guard → List Event → Prop where
  | found {x y past done} {g : Scan.Guard} (new : NewReader w p)
      (seek : ReadSeek w p e.1 (.live past) accepted (Scan.cursor p x))
      (next : ReadNext w p x past (.live done) (ok (present g.data)) (Scan.cursor p y))
      (row : Scan.Backed w g e) :
    Detached w p e g (seekLog p e.1 x ++
      [readNext p x (ok (present g.data)) (Scan.cursor p y), readPair g])

inductive DetachedFault (w : Scan.World) (p : Page) (k : Bytes) (why : Error) :
    List Event → Prop where
  | seek {past q t} (new : NewReader w p) (fail : w.allow past q = false)
      (trace : ReadSeek w p k (.failed past q) (Scan.err (.failure q)) t) :
    DetachedFault w p k why [newReader p, readSeek p k why.result t]
  | next {past x done q t} (new : NewReader w p)
      (seek : ReadSeek w p k (.live past) accepted (Scan.cursor p x))
      (fail : w.allow done q = false)
      (trace : ReadNext w p x past (.failed done q) (Scan.err (.failure q)) t) :
    DetachedFault w p k why (seekLog p k x ++ [readNext p x why.result t])

def loanResult : Option Entry → Data
  | none => absent
  | some e => present (copiedPair e)

-- No open run may be applied by a peek. Only the saved successor of
-- an ascending run needs a read from outside the current leaf.
inductive RunPeek (z : Storage a) (i : Image) (h : Home) (xs : List Entry) :
    Bool → Side → Data → List Event → Prop where
  | endPair (desc d) :
    RunPeek z i h xs desc d (loanResult (buffered (h.live desc xs) d)) []
  | localRow {x g e} (focus : h.focus = some x) (has : 0 < x.tip.pos)
      (last : h.front.getLast? = some e) (read : Reads a i x (x.tip.pos - 1) g e) :
    RunPeek z i h xs true .left (present (guards g))
      [entryRef x (x.tip.pos - 1) g, toGuards g]
  | detached {t e g log} (view : i.view = some t) (head : h.back.head? = some e)
      (read : Detached (a.world i.db z.access.allow) t.root e g log) :
    RunPeek z i h xs false .right (present (guards g)) log

inductive Peeked (z : Storage a) (i : Image) :
    State → List Entry → List Entry → Side → Data → State → List Event → Prop where
  | idle {l r s pos first d out next log}
      (ready : Settled z i l r s (clean i.root pos) first)
      (seen : Seen a i z.access.allow false d pos l r out next l r log) :
    Peeked z i s l r d out (clean i.root next) (first ++ log)
  | buffered {h : Home} {desc xs d out tail}
      (ends : Ends (h.live desc xs))
      (read : RunPeek z i h xs desc d out tail) :
    Peeked z i (h.cursor i desc xs) (h.live desc xs).before (h.live desc xs).after
      d out (h.cursor i desc xs) (readEnd (h.live desc xs) d :: tail)

inductive PeekFault (z : Storage a) (i : Image) :
    List Entry → List Entry → State → Side → Error → State → List Event → Recovery → Prop where
  | settle {l r s d log} (fail : Unsettled z i s log) :
    PeekFault z i l r s d z.settle.error (clean i.root absent) log (.stored i none)
  | visit {l r s d pos first next log}
      (ready : Settled z i l r s (clean i.root pos) first)
      (fail : Visit a i z.access.allow d pos next z.access.error.result log) :
    PeekFault z i l r s d z.access.error (clean i.root next) (first ++ log) (.stored i none)
  | detached {h : Home} {xs t e log}
      (ends : Ends (h.live false xs)) (view : i.view = some t)
      (head : h.back.head? = some e)
      (fail : DetachedFault (a.world i.db z.access.allow) t.root e.1 z.access.error log) :
    PeekFault z i (h.live false xs).before (h.live false xs).after
      (h.cursor i false xs) .right z.access.error
      (h.cursor i false xs) (readEnd (h.live false xs) .right :: log) .buffered

def Peeking : Prop :=
  ∀ a i s l r, Ready a i s l r → ∀ d (z : Storage a),
    (∃ out t log, Peeked z i s l r d out t log ∧ Gives a i (neighbor d l r) out ∧
      Ready a i t l r ∧ Public (peek d) s [] (ok out) t false log) ∨
    ∃ why t log recovery, PeekFault z i l r s d why t log recovery ∧
      Public (peek d) s [] why.result t true log

end MutCursor
