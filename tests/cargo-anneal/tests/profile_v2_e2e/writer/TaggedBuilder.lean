-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedSteps
import CutPath

namespace FirstInsert.Tagged
open Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete EditCheck CallPause

variable (fixed : Bool)

-- Observe the publication exactly as on the sequential machine,
-- at the moment all bytes of the new page are present.
noncomputable def test : EditCheck.Case StateTb :=
  ⟨machine fixed, insertId fixed, fixed, c fixed, input fixed,
    resume fixed, FirstInsert.grantPages,
    some (fun x => FirstInsert.positionIn fixed ⟨x.mem.allocations⟩,
      fun m => (saved fixed m).toNat), [], .installed⟩

noncomputable def task : Worker StateTb :=
  ⟨test fixed, workerId fixed, body fixed, schedule fixed, 3600, none⟩

def atSite (site : Nat) : Direct.Transfer → Bool
  | .call code .. => Nat.beq code site
  | _ => false

abbrev builder := atSite Site.buildLeaf

noncomputable def enterLeaf := CallPause.origin (task fixed) (method fixed) (init fixed) builder

-- With no target, stop after the builder. Otherwise stop just before
-- the requested call. Recorded replies suggest the registers at each
-- cut. The checker must reproduce the full block and its remaining
-- fuel. A zero budget cannot reach the worker return.
private noncomputable def project (before : Option Nat) (w : Worker StateTb) (s : StateTb) :
    Nat → Nat → Regs → List Event → Nat × AtBlock StateTb
  | 0, pc, r, es => (0, ⟨pc, r, es, [], s⟩)
  | n+1, pc, r, es =>
    match Direct.step w.b.code pc r, es with
    | some (t, .jump j), _ | some (t, .check _ j), _ =>
      project before w s n j t es
    | some (t, .call id _ dst j), .call _ _ v :: rest =>
      let u := Direct.set t dst (some v)
      if before == some id then (n+1, ⟨pc, r, es, [], s⟩)
      else if before.isNone && Nat.beq id Site.buildLeaf then (n, ⟨j, u, rest, [], s⟩)
      else project before w s n j u rest
    | _, _ => (0, ⟨pc, r, es, [], s⟩)

noncomputable def proposed (s : StateTb) (before : Option Nat := none) :=
  let w := task fixed
  project before w s w.fuel 0 (init fixed) w.q.events

noncomputable def resumed (s : StateTb) :=
  (CallPause.initial (task fixed) (method fixed) (init fixed)).bind
    (CallPause.next (task fixed) builder (fun _ => some s))

abbrev viewSite := Site.newLeafView
abbrev readSite := Site.firstValue
abbrev pageSite := Site.builtNumber

noncomputable def untilCall (site : Nat) (p : Nat × AtBlock StateTb) :=
  seek (task fixed) (atSite site) save p.1 p.2

noncomputable def afterBuild (s : StateTb) :=
  untilCall fixed viewSite (proposed fixed s)

noncomputable def beforeView (s : StateTb) := proposed fixed s (some viewSite)
noncomputable def viewing (s : StateTb) := untilCall fixed readSite (beforeView fixed s)

noncomputable def beforeRead (s : StateTb) := proposed fixed s (some readSite)
noncomputable def reading (s : StateTb) := untilCall fixed pageSite (beforeRead fixed s)
noncomputable def beforePage (s : StateTb) := proposed fixed s (some pageSite)

noncomputable def workerExit (s : StateTb) :=
  let b := beforePage fixed s
  (task fixed).walk b.1 b.2

noncomputable def answer (s : StateTb) : Reply StateTb :=
  ⟨s, success (.fields [absent, guard 0]), present (header WriterPage.page 999 1)⟩

noncomputable def wrappers (s : StateTb) :=
  checkVia (task fixed) (method fixed) (init fixed) (fun _ => some (answer s))

end FirstInsert.Tagged
