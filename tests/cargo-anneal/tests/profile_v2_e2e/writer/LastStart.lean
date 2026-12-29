-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastTree
import HitStart
import HitTree

namespace Last
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open WriterPage (page)
open FirstInsert (key value image)
open Hit (c engine)
open Direct.Example (Cache backend)

def before := present (header page 999 1)
noncomputable def method := Call.cut true c before (key true)
noncomputable def init := Driver.initial c (key true) true before
noncomputable def saved :=
  Guard.payload c page (image true) 0 (value true) .shared

-- There is one retirement during descent. With no surviving child
-- the finisher clears the root cell without building a new header.
noncomputable def schedule : Schedule :=
  ⟨[Driver.loaded c page (image true),
    .call Site.descendDelete (Driver.Args c page (image true) (key true) true)
      (Guard.reply gone saved),
    Driver.finish c gone 0], [], [], some absent, [⟨page, .retire⟩], []⟩

noncomputable def test :=
  Hit.readingWith input resume resolve (some (position, version))

noncomputable def task : EditCheck.Worker State :=
  ⟨test, 86, Hit.body, schedule, 3600, some .empty⟩

noncomputable def check := task.check method init

noncomputable def prior := FirstInsert.store true true
noncomputable def retired : Cache :=
  ⟨put prior.read page none, put prior.live page none, true⟩

noncomputable def history : Payment.History Cache :=
  ⟨fun i => if Nat.beq i 0 then prior else retired, [(page, none)]⟩

noncomputable def adapter := task.adapter history

theorem prepared : task.Prepared method backend history := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro i p out seen
  cases i with
  | zero =>
    cases seen
    exact ⟨rfl, rfl⟩
  | succ => cases seen

example : version input.callerMem = 0 := by rfl
example : version published.callerMem = 1 := by rfl
example : version ⟨[]⟩ = 2 := by rfl

def rows := [(key true, value true)]
def tree : View := ⟨page, [], rows⟩
def dir := Hit.directory rows

theorem tracked : backend.Tracks prior dir := by
  intro p
  change put (fun _ => none) page (some ()) p = Direct.mark (dir p)
  unfold dir Hit.directory PageLog.put
  split <;> rfl

-- Start with the actual page and directory of the first insertion.
theorem starts : Starts c dir prior.read 0 tree := by
  apply Hit.onLeaf
  refine ⟨(fun h => by cases h), (by change 1 < 65536; decide),
    .cons (fun _ h => by cases h) .nil, ?_, ?_, 0,
    Tree.Sample.valid _ (by decide), (by change 0 < 64; decide),
    List.replicate 44 0, ?_, ?_, ?_⟩
  · intro x mem
    cases List.eq_of_mem_singleton mem
    rfl
  · intro x mem
    cases List.eq_of_mem_singleton mem
    rfl
  · rfl
  · rfl
  · exact (show 64 < 18446744073709551616 by decide)

noncomputable def job : RemovePath.Job :=
  ⟨⟨c, page, image true, [0], page⟩, rows, true, true, true, []⟩

noncomputable def action :=
  Direct.Primitive.delete (Hit.supply.input c compareWords) Hit.pick dir prior.read
    c 0 page (key true) true

theorem submit (post : RemovePath.Job × Direct.Cuts.Path × Rebuild.Grant → Prop)
    (ok : post (job, .leaf, Hit.root)) : action post := by
  refine ⟨⟨rfl, rfl⟩, ?_, ok⟩
  intro h
  change Disposition.delete = .rebuild at h
  cases h

end Last
