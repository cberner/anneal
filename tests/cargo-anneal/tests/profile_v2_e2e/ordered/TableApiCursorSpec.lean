-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiBoundSpec

namespace TableApi
open Spec Dispatch Point

-- A peek may settle on the neighboring leaf at the same gap. It does not
-- consume a row. A reversal after reaching the end can still return one.
structure Action where
  side : Scan.Side
  peek : Bool

def Action.outer : Action → Method
  | ⟨.front, false⟩ => .cursorNext
  | ⟨.front, true⟩ => .cursorPeekNext
  | ⟨.back, false⟩ => .cursorPrev
  | ⟨.back, true⟩ => .cursorPeekPrev

def Action.service : Action → Service
  | ⟨.front, false⟩ => .stepNext
  | ⟨.front, true⟩ => .peekNext
  | ⟨.back, false⟩ => .stepPrev
  | ⟨.back, true⟩ => .peekPrev

def Action.method : Action → Scan.Method
  | ⟨.front, false⟩ => .forward
  | ⟨.front, true⟩ => .peekNext
  | ⟨.back, false⟩ => .backward
  | ⟨.back, true⟩ => .peekPrev

def cursorCall (a : Action) (v : Data) (es : List Event) (out : Data) :=
  Run a.outer [publicCursor (present inner)] (⟨a.service, [inner], v⟩ :: es) out

def cursorItem (a : Action) (g : Scan.Guard) (page : Bytes) :=
  let r : Snapshot := ⟨g.page, page⟩
  let k := guardAt r g.keyLo g.keyHi
  let v := guardAt r g.valueLo g.valueHi
  cursorCall a (ok (present (Scan.Read.receiver g page)))
    [⟨.clonePage, [r.handle], r.handle⟩,
     ⟨.guard, [r.handle, .range g.keyLo g.keyHi], k.repr⟩,
     ⟨.guard, [r.handle, .range g.valueLo g.valueHi], v.repr⟩]
    (ok (present (.fields [k.repr, v.repr])))

-- Every next configuration below carries its own gap or latched error.
-- The stored focus, not merely its rank, is used in the following call.
inductive Position where
  | ready (x : Scan.Focus) (l r : List Entry) (past : List Page)
  | failed (path : List Scan.Frame) (leaf : Scan.Data) (past : List Page) (q : Page)

def Position.valid (w : Scan.World) (h : Nat) (t : View) : Position → Prop
  | .ready x l r _ => Scan.AtGap w.cfg w.store h t x l r
  | .failed _ _ past q => w.allow past q = false

def Position.cursor (p : Page) : Position → Scan.Data
  | .ready x _ _ _ => Scan.cursor p x
  | .failed path leaf _ _ => Scan.cursorValue p path leaf true

def Position.log : Position → Scan.History
  | .ready _ _ _ past => .live past
  | .failed _ _ past q => .failed past q

inductive Across (a : Action) : List Entry → List Entry → Entry →
    List Entry → List Entry → Prop where
  | next {l e r} (dir : a.side = .front) :
      Across a l (e :: r) e (if a.peek then l else l ++ [e])
        (if a.peek then e :: r else r)
  | prev {l e r} (dir : a.side = .back) :
      Across a (l ++ [e]) r e (if a.peek then l ++ [e] else l)
        (if a.peek then r else e :: r)

inductive PublicReply (fixed : Bool) (w : Scan.World) (a : Action) :
    Position → Position → Scan.Data → Scan.Reply → Prop where
  | done {x past l r now}
      (empty : (match a.side with | .front => r | .back => l) = [])
      (run : cursorCall a (ok absent) [] (ok absent)) :
      PublicReply fixed w a (.ready x l r past) (.ready x l r now)
        (Scan.ok Scan.absent) .done
  | row {x y past l r u v now e g page} (move : Across a l r e u v)
      (stored : w.store (g : Scan.Guard).page = some page)
      (run : cursorItem a g page)
      (key : Loan fixed ⟨g.page, page⟩ g.keyLo g.keyHi e.1)
      (value : Loan fixed ⟨g.page, page⟩ g.valueLo g.valueHi e.2) :
      PublicReply fixed w a (.ready x l r past) (.ready y u v now)
        (Scan.ok (Scan.present g.data)) (.item e)
  | error {x l r past path leaf now q}
      (run : ∀ e, cursorCall a (err e) [] (err e)) :
      PublicReply fixed w a (.ready x l r past) (.failed path leaf now q)
        (Scan.err (.failure q)) (.error q)
  | previous {path leaf past q}
      (run : cursorCall a (err (.tagged 4 [])) [] (err (.tagged 4 []))) :
      PublicReply fixed w a (.failed path leaf past q) (.failed path leaf past q)
        (Scan.err Scan.previous) .previousIo

def CursorStep (f : Bool) (w : Scan.World) (t : View) (a : Action)
    (start finish : Position) (r : Scan.Reply) :=
  ∃ v, Scan.Trace w a.method [.mutable (start.cursor t.root)] start.log finish.log
     v [finish.cursor t.root] ∧ PublicReply f w a start finish v r

def CursorLaw := ∀ f c cmp, Types f c → KeyOrder c cmp → ∀ a : Action,
  Run a.outer [publicCursor absent] [] (ok absent) ∧
  ∀ s allow d t, d ≤ 128 → ∀ start : Position,
    let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
    start.valid w d t → ∃ finish r, Position.valid w d t finish ∧
      CursorStep f w t a start finish r

end TableApi
