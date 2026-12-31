-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPopSpec
import TreeCheckSpec
import OldGuardSpec

namespace MutCursor
open Spec TreeFlow TreeFlow.RemovePath
open Scan (Data ok absent present unit flag)

-- These are inputs to the existing deletion controller. The caller
-- supplies the allocation plan and ownership answers, never the new
-- tree bytes, the surviving entries or the post-removal gap.
structure Plan where
  job : Job
  dir : PageLog.Directory
  sep : Spec.Separator
  search : Driver.Search
  hops : List Driver.Hop
  reply : Reply
  edits : List PageLog.Request
  ids : List Page
  sum : Nat
  root : Option Child
  finish : List PageLog.Request

def Plan.before (p : Plan) := p.edits ++ p.finish
def Plan.writes (p : Plan) := p.before ++ p.job.pending

structure Granted (a : Profile) (i : Image) (t : View) (x : Scan.Focus)
    (n : Nat) (p : Plan) : Prop where
  sep : Separates a.cfg p.sep
  base : TreeEdit.Starts a.cfg p.dir i.db i.height t
  cfg : p.job.a.c = a.cfg
  root : p.search.p = t.root
  single : p.job.single = true
  inPlace : p.job.allow = true
  leaf : p.job.a.p = x.tip.page
  slot : p.job.a.ids = [n]
  path : x.path = (p.hops.map fun h =>
    Scan.Frame.mk h.parent.parent h.parent.i).reverse
  edit : TreeEdit.Erase p.sep p.job p.dir i.db p.search p.hops p.reply p.edits p.ids
  install : Install a.cfg (PageLog.final p.dir p.edits) p.reply p.root p.finish

def Plan.guard (p : Plan) (n : Nat) :=
  Scan.locate p.job.a.c p.job.a.p p.job.a.page p.job.xs.length n

def arc (p : Page) (lo hi : Nat) :=
  Data.fields [.tag 3 [.page p], .bits lo, .bits (hi - lo), absent, unit]

def owned (bytes : Bytes) :=
  Data.fields [.tag 2 [.vector bytes], .bits 0, .bits bytes.length, absent, unit]

-- A delayed deletion hands the value guard exclusive access to the
-- leaf. Its key must be copied. A retired dirty page instead keeps
-- both fields alive through shared ownership of its old image.
def Plan.key (p : Plan) (n : Nat) (e : Entry) :=
  let g := p.guard n
  if p.job.delayed then owned e.1
  else if p.job.own then arc g.page g.keyLo g.keyHi
  else access g.page g.keyLo g.keyHi

def Plan.value (p : Plan) (n : Nat) :=
  let g := p.guard n
  if p.job.delayed then
    .fields [.tag 1 [.page g.page], .bits g.valueLo, .bits (g.valueHi - g.valueLo),
      .tag 1 [.bits n, .width p.job.a.c.keyWidth], unit]
  else if p.job.own then arc g.page g.valueLo g.valueHi
  else access g.page g.valueLo g.valueHi

def Plan.guards (p : Plan) (n : Nat) (e : Entry) :=
  Data.fields [p.key n e, p.value n]

def KeyReads (fixed : Bool) (g : Scan.Guard) (page key : Bytes) :=
  let image := Dispatch.Data.page page
  let handle := Point.immutable g.page page
  let length := g.keyHi - g.keyLo
  Update.oldRead fixed (.tagged 2 [.page key]) [] key 0 key.length Point.absent key ∧
  Update.oldRead fixed (.tagged 3 [image]) [.call 52 [image] image]
    page g.keyLo length Point.absent key ∧
  Update.oldRead fixed (.tagged 0 [handle]) [.call 12 [handle] image]
    page g.keyLo length Point.absent key ∧
  Dispatch.Trace (if fixed then GetMir.body_21 else GetMir.body_20)
    [.bytes key] [] (Point.asValue fixed key)

def OldPair (a : Profile) (i : Image) (p : Plan) (n : Nat) (e : Entry) :=
  let g := p.guard n
  let page := p.job.a.page
  i.db g.page = some page ∧ p.job.xs[n]? = some e ∧
    Scan.Slices g page e ∧ KeyReads a.fixed g page e.1 ∧
    g.valueLo = LeafEdit.valueAt a.cfg page n ∧
    g.valueHi = LeafEdit.valueAt a.cfg page (n + 1) ∧
    Update.Returned a.fixed a.cfg g.page page n e.2

def Installed (a : Profile) (j : Image) (d : PageLog.Directory) :=
  match j.view with
  | none => j.height = 0
  | some t => TreeEdit.Tracked d t ∧
    readTree a.cfg j.db (j.height + 1) t.root = some t

-- The output includes the captured pop and finish calls. The state
-- for the next operation includes the pending guard drop exactly once.
def Applied (a : Profile) (i : Image) (p : Plan) (n : Nat) (j : Image) :=
  Driver.Pop ⟨a.cfg, p.job.a.p, p.job.a.page, n, p.job.a.q⟩
    p.hops p.search.p p.sum i.rows.length p.job.own ∧
  (∃ es, Finish.Write a.cfg p.reply.arg (i.rows.length - 1) es
    (endRoot (i.rows.length - 1) p.root)) ∧
  Verified a.cfg p.dir i.db p.before ∧
  (p.job.delayed = true → PageLog.Untouched p.before p.job.a.p) ∧
  TreeEdit.Commit a.cfg p.dir i.db p.writes p.ids (fun db => db = j.db) ∧
  j.view.map View.root = p.root.map Prod.fst ∧
  (j.height = i.height ∨ j.height + 1 = i.height) ∧ Valid a j ∧
  Installed a j (PageLog.final p.dir p.writes)

def Deleted (a : Profile) (i j : Image) (e : Entry) (u v : List Entry) :=
  i.rows = u ++ e :: v ∧ j.rows = u ++ v ∧ j.rows.length + 1 = i.rows.length ∧
  lookup e.1 i.rows = some e.2 ∧
  (∀ key, lookup key j.rows = if key = e.1 then none else lookup key i.rows) ∧
  Scan.Cut a.cmp (.before e.1) u v ∧
  ∃ pos log, Arrived a reliable (.before e.1) j pos log ∧ At a j pos u v ∧
    Inner .settle (reseeking j.root e.1) [] accepted (clean j.root pos) log

def Follows (a : Profile) (i : Image) (d : Side) (pos : Data)
    (t : View) (x : Scan.Focus) (e : Entry) (u v : List Entry) (log : List Event) :=
  let n := d.slot x
  (∀ p, Granted a i t x n p → ∃ j,
    Applied a i p n j ∧ OldPair a i p n e ∧ Deleted a i j e u v ∧
    Public (change true d) (clean i.root pos) [] (ok (present (p.guards n e)))
      (reseeking j.root e.1) false (log ++ popLog i x n e (ok (p.guards n e)) j.root)) ∧
  ∀ (why : Error) root, Public (change true d) (clean i.root pos) []
    why.result (clean root absent) true (log ++ popLog i x n e why.result root)

-- Before demanding any allocation plan, identify exactly which row
-- needs a pop. Empty and exhausted sides return without a mutator.
def Removing : Prop :=
  ∀ a i, Valid a i → ∀ pos l r, At a i pos l r → ∀ d allow (why : Error),
    (d.spent l r ∧ ∃ log, Visit a i allow d pos pos (ok (flag false)) log ∧
      Public (change true d) (clean i.root pos) [] (ok absent)
        (clean i.root pos) false log) ∨
    (∃ t x e u v log, Selected a i allow d pos l r t x e u v log ∧
      Follows a i d pos t x e u v log) ∨
    ∃ next log, Visit a i allow d pos next why.result log ∧
      Public (change true d) (clean i.root pos) [] why.result
        (clean i.root next) true log

end MutCursor
