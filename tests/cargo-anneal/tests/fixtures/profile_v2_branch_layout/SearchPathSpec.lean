-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NearLawSpec
import InPlaceSpec

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

-- User encoders supply the two byte slices. A successful insert
-- forwards both guards. Deletion by key enables in-place updates.
def Insert (c : Config) (key value : Bytes) (old placed : Data) :=
  let args := [helper c, Data.bytes key, .bytes value]
  let out := success (.fields [old, placed])
  Trace body_7 args [.call Site.insertBytes args out] out

def Delete (c : Config) (key : Bytes) (out : Data) :=
  let args := [helper c, Data.bytes key]
  Trace body_1 args [.call Site.deleteKey (args ++ [boolean true])
    (success out)] (success out)

def loaded (c : Config) (p : Page) (page : Bytes) :=
  Event.call Site.getPage [allocator c, num p, absent] (success (immutable p page))

def Args (c : Config) (p : Page) (page key : Bytes) (allow : Bool) :=
  [helper c, immutable p page, .bytes key, boolean allow]

def found (hit : Bool) := if hit then present (guard 11) else absent

def answer (res : Data) (hit : Bool) :=
  success (.fields [res, found hit])

def descend (c : Config) (p : Page) (page key : Bytes) (allow hit : Bool)
    (res : Data) :=
  Event.call Site.descendDelete (Args c p page key allow) (answer res hit)

def finish (c : Config) (res : Data) (n : Nat) :=
  Event.call Site.finish [helper c, res, .word n] (success unit)

def initial (c : Config) (key : Bytes) (allow : Bool) (root : Data) :=
  Dispatch.pack [(1, helper c), (2, .bytes key), (3, boolean allow), (1000, root)]

-- Miss paths leave both the original checksum and the length in
-- the root cell. Inspect that cell at return as well as the result.
def untouched (root : Data) (pc : Nat) (s : Regs) :=
  pc = 27 ∧ ∃ t, Dispatch.step body_2 pc s = some (t, .done (success absent)) ∧
    t 1000 = some root

def Empty (c : Config) (key : Bytes) (allow : Bool) :=
  Path body_2 (fun _ => False) (untouched absent) 0 (initial c key allow absent) []

def Root (c : Config) (p : Page) (page key : Bytes) (sum n : Nat)
    (allow hit : Bool) (res : Data) :=
  let old := present (header p sum n)
  Path body_2 (fun v => hit = true ∧ v = success (found hit))
    (fun pc regs => hit = false ∧ untouched old pc regs) 0
    (initial c key allow old)
    ([loaded c p page, descend c p page key allow hit res] ++
      if hit then [finish c res (n - 1)] else [])

def Change (c : Config) (p : Page) (key v : Bytes) (sum n : Nat) :=
  let root := present (header p 999 n)
  Path body_9 (fun _ => False) (stores body_9 13 15 (success unit) root) 0
    (Grow.initial c (.bytes key) (.bytes v) (present (header p sum n)))
    [.call Site.getMutable [allocator c, num p] (success (writable p)),
      .call Site.inPlaceHelper (InPlace.args c p key v) (success unit),
      setRoot p 999 n]

end TreeFlow.Driver

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

-- The caller only forwards a deletion result as an enum value.
-- This excludes a reference to a local in the caller.
def Returned (v : Data) := ∃ tag args, v = .tagged tag args

def choose (a : Branch) (key : Bytes) (i : Nat) (p : Page) :=
  Event.call Site.childForKey [a.rd, .bytes key] (.fields [.word i, num p])

def applyResult (c : Config) (p : Page) (page : Bytes) (i : Nat)
    (before after : Data) :=
  Event.call Site.applyDeletion [helper c, immutable p page, .word i, before]
    (success after)

def Forward (c : Config) (p : Page) (page key : Bytes) (allow hit : Bool)
    (v : Data) (leaf : Bool) :=
  let args := Args c p page key allow
  let out := answer v hit
  let id := if leaf then Site.deleteLeaf else Site.deleteBranch
  Trace body_88 args
    [.call Site.memory [immutable p page] (.page page), .call id args out] out

def Handle (a : Branch) (i : Nat) (p : Page) (page key : Bytes)
    (allow hit : Bool) (before after : Data) :=
  let args := Args a.c a.p a.page key allow
  Trace body_127 args
    ([a.readNumber, .call Site.keyWidth [] (width a.c.keyWidth), a.openPage,
      choose a key i p, loaded a.c p page, descend a.c p page key allow hit before]
      ++ if hit then [applyResult a.c a.p a.page i before after] else [])
    (answer (if hit then after else subtree a.p) hit)

-- The search interface supplies positions and child slots. A frame
-- records the return from the parent repair, if the search succeeded.
inductive Search where
  | stop (p : Page) (page : Bytes) (xs : List Entry) (i : Nat) (q : Page)
      (own : Bool)
  | frame (p : Page) (page : Bytes) (ps : List Page) (ks : List Bytes)
      (i : Nat) (child : Search) (after : Data)

namespace Search

def p : Search → Page
  | .stop x .. | .frame x .. => x

def image : Search → Bytes
  | .stop _ bs .. | .frame _ bs .. => bs

def report (c : Config) (allow hit : Bool) : Search → Data
  | .stop x page _ i q own =>
    let a : Cut := ⟨c, x, page, [i], q⟩
    if hit then a.completed (one i) allow own a.choice else subtree x
  | .frame x _ _ _ _ _ after => if hit then after else subtree x

def Open (d : Directory) (s : Store) (hit : Bool) : Search → Prop
  | .stop p page xs i _ _ =>
    d p = some (.leaf xs) ∧ s p = some page ∧
    i ≤ xs.length ∧ (hit = true → i < xs.length)
  | .frame p page ps ks i t after =>
    d p = some (.branch ps ks) ∧ s p = some page ∧
    ps[i]? = some t.p ∧ Open d s hit t ∧ (hit = true → Returned after)

def Calls (c : Config) (key : Bytes) (allow hit : Bool) : Search → Prop
  | t@(.stop p page xs i q own) =>
    let a : Single := ⟨c, p, page, i, q⟩
    Forward c p page key allow hit (t.report c allow hit) true ∧
      Fields.LeafFields c page xs ∧ a.Lookup key allow own hit ∧
      (hit = true → a.Execution)
  | z@(.frame p page ps ks i t after) =>
    let a : Branch := ⟨c, p, page, ps, ks⟩
    Forward c p page key allow hit (z.report c allow hit) false ∧
      a.Access ∧ i < ps.length ∧
      Handle a i t.p t.image key allow hit (t.report c allow hit) after ∧
      Calls c key allow hit t

end Search

def SearchLaw : Prop :=
  ∀ c d s key allow hit (t : Search) sum n, Supported c → Disjoint d →
    Present c s d → t.Open d s hit → (hit = true → 0 < n) →
    t.Calls c key allow hit ∧ Root c t.p t.image key sum n allow hit
      (t.report c allow hit) ∧ (hit = false → t.report c allow hit = subtree t.p)

def Law : Prop :=
  (∀ c key old, Delete c key old) ∧ (∀ c key allow, Empty c key allow) ∧
  (∀ c key value old placed, Insert c key value old placed) ∧
  (∀ c p key v sum n, Change c p key v sum n) ∧ SearchLaw

end TreeFlow.Driver
