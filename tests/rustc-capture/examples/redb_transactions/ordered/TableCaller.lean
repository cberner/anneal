-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageHistory

namespace MVCC.TableCaller
open Isolation PublicMap TableBytes
open Update.Machine
open PageEvents (backend Consistent)

abbrev Snapshot := Update.Table.Snapshot PageEvents.Version

def root (field : Option Memory.Root) : Root :=
  field.map fun b => header b.page b.checksum.toNat b.count

noncomputable def initial (s : Snapshot) :=
  root (Update.Plan.Trial.headerAt s.root (Update.rows s.tree).length)

structure Edit where
  base : Spec.Store
  before : Snapshot
  supply : Update.Feed.Supply
  key : Blob
  value : Option Blob
  state : Type
  call : Update.Table.Invocation state PageEvents.Version
  visible : state → Nat
  fuel : Nat
  out : Trusted.MirSemantics.Out

def Edit.held (e : Edit) := e.call.adapter.held e.out.callerMem

def Edit.log (e : Edit) := PageHistory.record e.before.version e.held

abbrev Reader (e : Edit) := e.state → Option Trusted.MirSemantics.Out

-- On a successful removal use the primitive job and its reserved
-- builder, including the finisher's block observations. On other
-- paths there is no deletion to finish.
def Feed (f : File) (e : Edit) (q : Schedule)
    (src : Option Update.Descent.Finisher.Supply) :=
  let k := encode e.key
  let v := e.value.map encode
  (src = none ∧ (v ≠ none ∨ Spec.lookup k (Update.rows e.before.tree) = none)) ∨
    ∃ t j w g, e.before.tree = some t ∧ v = none ∧ Spec.lookup k t.rows ≠ none ∧
      Direct.Primitive.Returns (Direct.Primitive.delete
        (e.supply.input f.format Spec.compareBytes) (Spec.byteSeparator none)
        e.before.directory ((backend e.base).read e.before.version)
        f.format e.before.height t.root k true) (j, w, g) ∧
      let r : Update.Descent.Finisher.Supply := ⟨j, g, e.before.header⟩
      r.Ready false f.format q ∧ src = some r

-- The local frame checks take their version history from the public
-- call's own page log. No subtree reply, batch or terminal return
-- is supplied. M3 derives the applicable task and finisher.
def Frames (f : File) (e : Edit) (q : Schedule) (read : Reader e) :=
  let db := backend e.base
  let k := encode e.key
  let v := e.value.map encode
  ∀ task, Update.Descent.BoundTo false f.format Spec.compareBytes (Spec.byteSeparator none)
    db e.before e.supply k v task → ∀ src, Feed f e q src →
      Update.Table.FromVersions task false f.format Direct.Calls.insertBytes
        Direct.Calls.deleteBytes db e.before k v q e.call e.log e.visible (some read) src

def Entry (e : Edit) (read : Reader e) :=
  Caller.ReturnSlot.Installed (Update.Table.entry false (e.value.map encode)) e.call.e read

def Legal (f : File) (s : Store) (r : Root) (e : Edit) :=
  let db := backend e.base
  let k := encode e.key
  let v := e.value.map encode
  initial e.before = r ∧ Consistent s (db.read e.before.version) ∧
  Update.Table.Ready db f.format e.before ∧
  Update.Table.Space false f.format Spec.compareBytes (Spec.byteSeparator none)
    db e.before e.supply k v ∧
  (∃ read, Entry e read ∧
    Update.Table.respond false f.format Spec.compareBytes (Spec.byteSeparator none)
      db e.before e.supply k v (fun q => Frames f e q read)) ∧
  Caller.invoke e.call.e e.call.handler e.call.input e.fuel = some e.out

-- Releasing a pending deletion performs one more byte edit, in the
-- same cache version that the public invocation left behind.
noncomputable def release (f : File) (base : Spec.Store) (held : PageEvents.Version) :
    Option Memory.Removal → Option PageEvents.Version
  | none => some held
  | some due => ((backend base).read held due.page).map fun page =>
    held ++ [⟨due.page, some (Update.Guard.erased f.format page due.slot)⟩]

structure Completion where
  old : Option Blob
  table : Root
  after : PageEvents.Version

noncomputable def finish (f : File) (e : Edit) : Option Completion := do
  let old ← Memory.value e.call.pages ((backend e.base).read e.held) e.out
  let entry := Update.Table.entry false (e.value.map encode)
  let field ← Memory.root e.call.e.program entry e.call.input e.out.callerMem
  let due ← Memory.owed e.call.pages e.out
  let after ← release f e.base e.held due
  return ⟨old.map decode, root field, after⟩

noncomputable def entries (e : Edit) :=
  Spec.edit Spec.compareBytes (encode e.key) (e.value.map encode) (Update.rows e.before.tree)

def Terminal (f : File) (e : Edit) (q : Schedule) :=
  let db := backend e.base
  let id := Update.Table.entry false (e.value.map encode)
  let c := e.call
  let n := q.requests.length
  (∃ read, Entry e read ∧
    Caller.ReturnSlot.AtReturn id c.e read c.handler c.input e.out) ∧
  Update.Descent.Versioned.Counted c.e c.handler c.input e.out e.visible n ∧
  e.held = e.before.version ++ PageHistory.suffix e.before.version e.held ∧
  (PageHistory.suffix e.before.version e.held).length = n ∧
  e.log.accepts db f.format q = true

-- Preserve the old slot and matched request list as well as the new
-- precondition for another invocation. The ordered reader checks
-- the new cache, including any deferred edit.
def Observed (f : File) (e : Edit) (result : Completion) :=
  let db := backend e.base
  let k := encode e.key
  let v := e.value.map encode
  let old := result.old.map encode
  ∃ q due pending, ∃ next : Snapshot,
    Direct.Primitive.Returns (Update.Table.respond false f.format Spec.compareBytes
      (Spec.byteSeparator none) db e.before e.supply k v) q ∧
    Publications.Complete q ∧ Terminal f e q ∧
    Direct.Run db f.format e.before.version q.requests e.held ∧
    Memory.value e.call.pages (db.read e.held) e.out = some old ∧
    Memory.owed e.call.pages e.out = some due ∧
    Update.Table.GuardDrop false f.format db e.held k old e.call.pages e.out due ∧
    Update.Table.Deferred k old due pending ∧
    Direct.Run db f.format e.held pending result.after ∧
    next.directory = PageLog.final e.before.directory (q.requests ++ pending) ∧
    next.version = result.after ∧ Update.Table.Ready db f.format next ∧
    initial next = result.table ∧ Update.rows next.tree = entries e ∧
    ∃ tree, tree.map Spec.View.root = next.root.map Prod.fst ∧
      Ordered.Reads false f.format Spec.compareBytes (db.read result.after) tree (entries e)

def Rebuilt (f : File) (e : Edit) (result : Completion) :=
  ∃ level tree,
    Update.Change f.format Spec.compareBytes ((backend e.base).read e.before.version)
      e.before.height e.before.tree (encode e.key) (e.value.map encode)
      (result.old.map encode) ((backend e.base).read result.after) level tree ∧
    TreeStorage.binding result.table tree ∧ (Update.rows tree).length < 2 ^ 64

def Law :=
  ∀ f s r e, Legal f s r e →
    Image f s r ((backend e.base).read e.before.version) e.before.height e.before.tree ∧
    ∃ result, finish f e = some result ∧ Observed f e result ∧ Rebuilt f e result

end MVCC.TableCaller
