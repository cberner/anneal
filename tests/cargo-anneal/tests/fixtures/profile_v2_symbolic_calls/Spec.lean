-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def isNone (q : Query) : Option TerminalOut :=
  match q.args with
  | [.optionVal o] => some (.returned ⟨.bool (!o.isSome), q.callerMem⟩)
  | _ => none

def twice (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar a] =>
    let b := BitVec.ofNat 128 ((a.bits.toNat * 2) % 256)
    some (.returned ⟨.scalar ⟨.i8, false, b⟩, q.callerMem⟩)
  | _ => none

def add (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar a, .scalar b] =>
    let z := a.bits.toNat + b.bits.toNat
    some (if z < 18446744073709551616 then
      .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 z⟩, q.callerMem⟩
      else .aborted q.callerMem)
  | _ => none

-- Check the identities as well as the body indices. Every valid input
-- must match the model and have exactly its specified terminal behavior.
def exactResult (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies id = some body ∧
    body.identity = name ∧
    ∀ q, ValidEntryArgsV2 body q →
      ∃ out, model q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def specs : SpecsV2 :=
  { property := fun p =>
    p.pointerWidthBits = 64 ∧
    exactResult p 0 "rust-path-v1::none" isNone ∧
    exactResult p 1 "rust-path-v1::twice" twice ∧
    exactResult p 2 "rust-path-v1::call" twice ∧
    exactResult p 3 "rust-path-v1::add" add }

end Spec
