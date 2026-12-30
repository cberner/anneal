-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFrames

namespace MVCC.HeaderFrames.Client
open MirEvidencePublishMir TypedCalls WriterMemory

variable {M : Type} {h : Header M} {v : Version M} {t : Call}

theorem mismatch (law : Law) (fault : Uses body_barrier [1] t) :
    ¬ResultOf h v t (deferred h v false) := by
  intro success
  have failed := ((law _ h v).1 true).2 t fault
  have eq : true = false := Option.some.inj (failed.1.symm.trans success.1)
  cases eq

theorem staged (law : Law) (success : Uses body_barrier [0] t)
    {Mem} {op : MirView.Primitive Mem} {read : Mem → State M}
    (frame : MirView.Frame op read (listen relevant (step v))) {a z}
    (before : read a = initialState h) (ran : MirView.Applies op a t.log z) :
    (read z).exposed = publish h v .deferred ∧ (read z).releases = [.deferred] :=
  ((((law _ h v).1 false).2 t success).2 _ _ _ frame _ _ before ran).2

end MVCC.HeaderFrames.Client
