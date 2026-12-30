-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitStorage
import ForwardMapSpec
import EntryRootSpec
import RootWrites

namespace Hit
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine

def base : Config := ⟨64, none, none, fun _ _ => False⟩
noncomputable def c := Direct.words base
def before := present (header page 5 3)
def installed := present (header page 999 2)
def key := EmptyEdit.bytes
noncomputable def method := Call.cut true c before key
noncomputable def init := Driver.initial c key true before
noncomputable def saved := Guard.payload c page image 1 (little 8 9) .pending
noncomputable def schedule : Schedule :=
  ⟨[Driver.loaded c page image,
    .call Site.descendDelete (Driver.Args c page image key true)
      (Guard.reply (subtree page) saved),
    Driver.finish c (subtree page) 2], [], [Direct.Publish.set page 999 2],
    some installed, [], []⟩

noncomputable def readingWith (q : Query) (service : Caller.Handler State)
    (pages : Memory.Pages) (versions : Option ((State → Nat) × (CallerMemory → Nat))) :
    EditCheck.Case State :=
  ⟨engine, 11, true, c, q, service, pages, versions, [], .installed⟩

noncomputable def reading (q : Query) := readingWith q resume resolve none

noncomputable def test := reading input

end Hit
