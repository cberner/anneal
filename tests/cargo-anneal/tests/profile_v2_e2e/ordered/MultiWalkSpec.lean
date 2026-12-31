-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiInlineSpec
import WalkProgressSpec

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- A group page has dynamic values, a value subtree has zero-width
-- values. The bound scan routes on K in both cases. Keep its result
-- against the same store that supplies the page and key ranges.
structure Image (fixed : Bool) (width : Option Nat) where
  cfg : Config
  store : Store
  cmp : Compare
  allow : List Page → Page → Bool
  height : Nat
  source : Option View
  keys : cfg.keyWidth = if fixed then some 8 else none
  vals : cfg.valueWidth = width
  order : KeyOrder cfg cmp
  valid : Scan.Snapshot ⟨cfg, store, cmp, Scan.probes fixed cfg cmp, allow⟩ height source

variable {f : Bool} {size : Option Nat}

def Image.world (i : Image f size) : Scan.World :=
  ⟨i.cfg, i.store, i.cmp, Scan.probes f i.cfg i.cmp, i.allow⟩

def Image.rows (i : Image f size) (lo hi) := Scan.selectedRows i.cmp lo hi i.source

-- The item action receives the number of rows *after* the step. Only
-- successful steps can change it. The complete scan and the wrappers
-- must use the same side, page, spans and history. The last action can
-- finalize immediately, without a call past the end or a clean run.
structure Actions where
  stop : Nat → Prop
  done : Scan.Side → Prop
  item : Nat → Scan.Side → Entry → Scan.Guard → Bytes → Prop
  fail : Nat → Scan.Side → Data → Prop

inductive Steps (w : Scan.World) (a : Actions) :
    Nat → Scan.Data → Scan.History → List Scan.Side → List Scan.Reply → Prop where
  | stop {n v log} (finish : a.stop n) : Steps w a n v log [] []
  | done {v d past last u ds rs}
      (inner : Scan.Driver w d v (.live past) (.live last) Scan.absent u)
      (call : a.done d) (rest : Steps w a 0 u (.live last) ds rs) :
      Steps w a 0 v (.live past) (d :: ds) (.done :: rs)
  | item {n v d past last u ds rs e g page}
      (inner : Scan.Driver w d v (.live past) (.live last) (Scan.returnedItem g) u)
      (backed : Scan.Backed w g e) (stored : w.store g.page = some page)
      (call : a.item n d e g page) (rest : Steps w a n u (.live last) ds rs) :
      Steps w a (n + 1) v (.live past) (d :: ds) (.item e :: rs)
  | fail {n v d past last u ds rs p}
      (refused : w.allow last p = false)
      (inner : Scan.Driver w d v (.live past) (.failed last p) (Scan.returnedError p) u)
      (call : ∀ e, a.fail n d e) (rest : Steps w a n u (.failed last p) ds rs) :
      Steps w a n v (.live past) (d :: ds) (.error p :: rs)
  | latched {n v d past u ds rs p}
      (inner : Scan.Driver w d v (.failed past p) (.failed past p) Scan.latched u)
      (call : a.fail n d (.tagged 4 [])) (rest : Steps w a n u (.failed past p) ds rs) :
      Steps w a n v (.failed past p) (d :: ds) (.previousIo :: rs)

def Walk (i : Image f size) (a b) (acts : Actions) (ds : List Scan.Side) :=
  let xs := i.rows a b
  ∃ v rs, Scan.Starts i.world i.source a b v ∧ Steps i.world acts xs.length v (.live []) ds rs ∧
    Scan.Answers xs ds rs ∧ WalkProgress.Budget i.world xs.length ds.length rs ∧
    (Scan.Reliable i.world → rs = Scan.normal xs ds)

def boxed := Data.token 3
def subtree := Data.tagged 0 [boxed]

def boxCall : Scan.Side → Service
  | .front => .boxNext
  | .back => .boxBack

def copied (k : Bytes) := Update.oldGuard (.tagged 2 [.page k]) 0 k.length absent

def subRow (p : Pool) (n : Nat) (d : Scan.Side) (e : Entry) (g : Scan.Guard) (bs : Bytes) :=
  let r : Snapshot := ⟨g.page, bs⟩
  let raw := Scan.Read.receiver g bs
  let read := get (boxCall d) boxed (present (Point.ok raw))
  if p.retired.isEmpty then
    let key := (guardAt r g.keyLo g.keyHi).repr
    yields p subtree subtree d n [read, ⟨.guard, [r.handle, .range g.keyLo g.keyHi], key⟩] key
  else
    let key := copied e.1
    yields p subtree subtree d n [read, ⟨.inlineKey, [raw], .bytes e.1⟩,
      ⟨.guardOwned, [.bytes e.1], key⟩] key

def members (p : Pool) : Actions where
  stop := Finished p subtree
  done d := unchanged p subtree d 0 (boxCall d) boxed absent
  item := subRow p
  fail n d e := unchanged p subtree d n (boxCall d) boxed (present (Point.err e))

def Values := ∀ f (i : Image f (some 0)) p ds,
  (i.rows .unbounded .unbounded).length < 2 ^ 64 →
    Walk i .unbounded .unbounded (members p) ds

end TableProgress.Multi
