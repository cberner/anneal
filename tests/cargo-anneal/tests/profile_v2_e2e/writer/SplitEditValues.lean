-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditHistory
import FirstInsertLayout

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open WriterPage (token)

def pageId : Val → Option Nat
  | .tuple [.scalar ⟨.i32, false, 0⟩, .scalar ⟨.i32, false, i⟩,
      .scalar ⟨.i8, false, 0⟩] => some i.toNat
  | _ => none

def lent (i : UInt8) : Val → Bool
  | .bytes h => token 48 i h
  | _ => false

end SplitEdit
