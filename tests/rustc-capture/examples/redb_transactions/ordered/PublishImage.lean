-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BarrierImage
import TagImage
import DurableCalls

namespace MVCC.PublishImage
open TypedCalls MirEvidencePublishMir DurableCalls

-- The primary commit can release the new header even though a
-- subsequent post-commit worker returns an error. Keep that worker
-- out of the result of the memory call.
def installed {V : Type} (h : Header V) (v : Version V) (io : Bool) :
    WriterMemory.Result V :=
  if io then ⟨h, [], true⟩ else ⟨publish h v .immediate, [.immediate], false⟩

variable {M : Type}

def Started (i : TagImage.Invocation M) (quick : Bool) (p : Path) :=
  TagImage.Accepts i (p.atMemory quick)

structure Applied (i : TagImage.Invocation M) (quick : Bool) (p : Path) (t : Call) : Prop where
  used : Uses body_publish (p.memory quick) t
  link : TagImage.Bound i (p.atMemory quick) t
  result : i.output.result = .result p.io
  reason : errorAt t = p.error
  visible : ∀ (V : Type) (h : Header V) (v : Version V),
    HeaderFrames.ResultOf h v t (installed h v p.io) ∧
    BarrierImage.Released i.input h v (installed h v p.io)

-- The tag alone cannot distinguish a first-write failure from a
-- second-write failure. Read the particular FromResidual origin on
-- the path of this invocation, including quick repair.
def Law :=
  (∀ quick p, ∃ i : TagImage.Invocation TagImage.Memory, Started i quick p) ∧
  ∀ M (i : TagImage.Invocation M) quick p, Started i quick p →
    (∃ t, Applied i quick p t) ∧
    (∀ t, Uses body_publish (p.memory quick) t → Applied i quick p t) ∧
    ∀ q a, Started i q a → a.io = p.io ∧ a.error = p.error

end MVCC.PublishImage
