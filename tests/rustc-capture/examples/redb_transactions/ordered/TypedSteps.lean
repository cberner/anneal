-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls

namespace MVCC.TypedSteps
open MirView TypedCalls

-- A proof about a loop can follow complete iterations, independent
-- of where a 512-step replay chunk stops. Each successor is the very
-- next MIR block with all locals and the same growing native log.
inductive Steps (b : Body) : State → State → Prop where
  | nil {s} : Steps b s s
  | more {s t} (rest : Steps b (advance b none s) t) : Steps b s t

def blocks (b : Body) : Nat → State → State
  | 0, s => s
  | n + 1, s => blocks b n (advance b none s)

def Law :=
  ∀ b, (∀ s n, Steps b s (blocks b n s)) ∧
    ∀ ds, (∀ t : Call, Steps b (entry 0 ds) t.exit ↔ Uses b ds t) ∧
      ∀ t u : Call, Uses b ds t → Uses b ds u → t = u

end MVCC.TypedSteps
