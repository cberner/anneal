-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableMiss

namespace TableExample
open Trusted.MirSemantics Trusted.Framework Spec Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c held resolve resume tree dir supply)

open Hit (key row)

def due : Option Memory.Removal := some ⟨page, 1, some 8⟩

-- Form the second query from both outputs of the first. Read the
-- header at the caller's table address and fetch the corresponding
-- page from the returned transaction. The two calls get fresh stacks.
noncomputable def request (header : Option (Option Memory.Root))
    (db : Store) : Option Query := do
  let some h ← header | none
  let bs ← db h.page
  let p := Val.tuple [WriterPage.raw .i32 h.page.region,
    WriterPage.raw .i32 h.page.index, WriterPage.raw .i8 h.page.order]
  let v := Val.adtVal 1 (.tuple [.tuple [p, .scalar ⟨.i128, false, h.checksum⟩,
    WriterPage.raw .i64 h.count]])
  let t := EmptyEdit.call WriteSeq.body_11 true v 1
  let buf := bs.map fun x => AllocByte.init (UInt8.ofNat x.toNat) none
  some { t with callerMem := ⟨t.callerMem.allocations ++ [⟨14, 3, .mut, buf, true⟩]⟩ }

noncomputable def reopen (previous : Out) :=
  request (Memory.root engine.program 11 Miss.input previous.callerMem)
    (backend.read (first.adapter.held previous.callerMem))

theorem useTable {previous : Out}
    (header : Memory.root engine.program 11 Miss.input previous.callerMem =
      some (Plan.Trial.headerAt start.root (Update.rows start.tree).length))
    (version : first.adapter.held previous.callerMem = start.version) :
    reopen previous = some Hit.input := by
  unfold reopen
  rw [header, version]
  redb_kernel_refl

-- The miss leaves the same page in the same transaction. The
-- subsequent hit lets us distinguish two versions of that page.
-- Read the exact post-drop version from the public table result.
-- Keep the new header unchanged while varying the page source.
noncomputable def inspect (q : Option Query) :=
  q.bind fun t => Memory.buffer t.callerMem (EmptyEdit.ptr 14) 64

noncomputable def atTable (q : Option Query) :=
  q.bind fun t => Memory.root engine.program 11 t t.callerMem

def Reloaded (out : Out) (y : Cache) :=
  let header := Memory.root engine.program 11 Hit.input out.callerMem
  let fresh := request header (backend.read y)
  let stale := request header (backend.read held)
  atTable fresh = header ∧ atTable stale = header ∧
    inspect fresh = some (Guard.erased c Hit.image 1) ∧
    inspect stale = some Hit.image ∧ fresh ≠ stale

theorem reloaded {out : Out} {y : Cache}
    (header : Memory.root engine.program 11 Hit.input out.callerMem =
      some (some ⟨page, 999, 2⟩))
    (release : Table.Release backend c held due y)
    (drop : Table.GuardDrop true c backend held Hit.key (some (little 8 9))
      Hit.resolve out due) : Reloaded out y := by
  obtain ⟨_, image, _, _, _, _, stored, _, _, _, _, _, _, _, _, _, publish⟩ := drop
  cases (show Hit.image = image from Option.some.inj stored)
  have changed : backend.read y =
      PageLog.put Hit.db page (some (Guard.erased c Hit.image 1)) := (publish _ release).2
  unfold Reloaded
  rw [header, changed]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · redb_kernel_refl
  · redb_kernel_refl
  · redb_kernel_refl
  · redb_kernel_refl
  · intro same
    have counts := congrArg
      (fun q => (inspect q).bind fun xs => xs[2]?) same
    have bad : some (2 : BitVec 8) = some (3 : BitVec 8) := counts
    cases bad

end TableExample
