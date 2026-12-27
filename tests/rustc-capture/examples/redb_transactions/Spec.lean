-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics
import Readers

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def val (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

def succ (q : Query) : Option TerminalOut :=
  match q.args with
  | [.tuple [.scalar n]] =>
    if n.bits.toNat + 1 < 18446744073709551616 then
      some (.returned ⟨.tuple [val (n.bits.toNat + 1)], q.callerMem⟩)
    else some (.aborted q.callerMem)
  | _ => none

def exactResult (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ b, Trusted.MirSemantics.getElem? p.bodies id = some b ∧ b.identity = name ∧
  ∀ q, ValidEntryArgsV2 b q →
    ∃ out, model q = some out ∧ BehaviorV2 (entryProgForBody p id) q out ∧
      ¬ DivergesV2 (entryProgForBody p id) q ∧
      SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def make (q : Query) : Option TerminalOut :=
  match q.args with
  | [x] => some (.returned ⟨.tuple [x], q.callerMem⟩)
  | _ => none

def raw (q : Query) : Option TerminalOut :=
  match q.args with
  | [.tuple [x]] => some (.returned ⟨x, q.callerMem⟩)
  | _ => none

def Ids (p : Program) : Prop :=
  p.pointerWidthBits = 64 ∧
    exactResult p 0 "rust-path-v1::transaction_tracker::TransactionId::new" make ∧
    exactResult p 1 "rust-path-v1::transaction_tracker::TransactionId::raw_id" raw ∧
    exactResult p 2 "rust-path-v1::transaction_tracker::TransactionId::next" succ

def Reading :=
  MVCC.Slots.Law SlotMir.program ∧ MVCC.ReadCode.Law ∧
    MVCC.Handles.Law ∧ MVCC.Readers.Law ∧ MVCC.Readers.Untyped.Law ∧
    MVCC.Readers.Output.Atomic

def specs : SpecsV2 := {
  property := fun p => Ids p ∧ Reading
}

end Spec
