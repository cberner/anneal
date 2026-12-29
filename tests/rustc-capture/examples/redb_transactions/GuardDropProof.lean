-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardDropClient
import MemoryOpsProof

namespace MVCC.GuardDrop
open Isolation Reclaim

theorem law : Law := by
  intro M a x es y w p first last laws valid active start finish allowed path
  have eq := ((start.decisions valid.sound).2.2 p).2.2 _
    valid.current.backed.image .remove true
  have gate := eq.1.symm.trans allowed
  let ⟨run, ok, untouched, v, live, id, data⟩ := path.kept laws valid active
  have own := (Gates.decisions (valid.sound.cow valid.current.backed.image)
    p .remove true).1.mp gate
  have member := untouched.2 own.1
  have test : y.work.ledger.uncommitted a.config.hash p = some true :=
    ((ok.sound.cow ok.current.backed.image).owns p).mpr member
  have hit := Option.some.inj (((finish.decisions ok.sound).2.2 p).1.symm.trans test)
  have now : MemoryOps.allowed last p .remove true = some .edit :=
    (Gates.allowed _ _ _).mpr ⟨hit, rfl⟩
  exact ⟨run, untouched.1.symm, now, fun raw len => .write p raw .remove true now len,
    v, live, id, data, Delayed.release run laws ok live test⟩

end MVCC.GuardDrop
