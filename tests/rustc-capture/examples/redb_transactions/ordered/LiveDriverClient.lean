-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveDriver

namespace MVCC.LiveDriver.Client
open Isolation PublicMap
open GuardOps (State)

-- A public administrative call cannot bypass the recorded failure,
-- destructor, or publication path.
theorem noShortcut (f : File) (x y : State) (s t : ServiceOps.State)
    (i : Nat) (h : Handle) (w : Draft Rows) (e : Writers.End) :
    (¬Invoke f x s y t (.service (.read (.failed .beforePin)))) ∧
    (¬Invoke f x s y t (.service (.read (.drop i h)))) ∧
    ¬Invoke f x s y t (.service (.finish w e)) :=
  ⟨fun bad => bad.1, fun bad => bad.1, fun bad => bad.1⟩

theorem lastOwner (f : File) (x y : State) (s t : ServiceOps.State)
    (i : Nat) (g : Registration Rows) (h : Handle)
    (last : (Readers.rest g h).isEmpty = true) :
    ¬Invoke f x s y t (.release i g h none) := by
  intro release
  have skipped : (Readers.rest g h).isEmpty = false := release.2.2.2.2
  rw [last] at skipped
  cases skipped

theorem callbacks (law : Law) {f x s y t a ps p} (ready : Ready f x s)
    (done : Invoke f x s y t (.durable a ps p)) :
    ReleaseScan.releases a.stack.post = ps :=
  ((law f).2 _ _ ready |>.1 _ _ _ done).observed.released

theorem reach (law : Law) {f pool bits xs y t d} (init : Start f pool bits)
    (run : Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs y t RangeLog.blank d) :
    History (api f) (World.empty [] pool)
      ((xs.map Item.op).map Driver.Input.event) y ∧ DraftPages.Tracked f y := by
  have checked := ((law f).2 _ _ ((law f).1 _ _ init)).2 _ _ _ _ _ run
  exact ⟨checked.history.history, checked.ready.pages⟩

end MVCC.LiveDriver.Client
