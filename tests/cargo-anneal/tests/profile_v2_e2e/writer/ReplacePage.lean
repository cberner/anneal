-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitTree
import FirstInsertStorage
import SlotStep

namespace Replace
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open Spec
open EmptyEdit (ptr)

noncomputable def query (root : Val) : Query :=
  let q := EmptyEdit.call WriteSeq.body_7 true root
  let v := EmptyEdit.encode (.int .i64 false)
    (.scalar ⟨.i64, false, BitVec.ofNat 128 FirstInsert.valueWord⟩)
  ⟨q.args ++ [.ptr (ptr 12)],
    ⟨q.callerMem.allocations ++ [⟨12, 3, .shared, v, true⟩]⟩⟩

noncomputable def input : Query :=
  let q := query Hit.original
  ⟨q.args, ⟨q.callerMem.allocations ++ [⟨14, 3, .mut, Hit.inputBytes, true⟩]⟩⟩

def value := FirstInsert.value true
def result := Hit.image.take 36 ++ value ++ Hit.image.drop 44

noncomputable def saved (m : CallerMemory) : Bool :=
  decide (Memory.buffer m (ptr 14) 64 = some result)

noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val :=
  match id with
  | 57 | 64 => FirstInsert.answer true m id xs
  | 17 =>
    match argValues xs with
    | [.bytes h] =>
      if WriterPage.token 48 2 h && saved ⟨m.allocations⟩ then some .unit else none
    | _ => none
  | _ => Hit.supplyPage m id xs

noncomputable def engine := sequential 7
noncomputable def resume := WriterPage.resume engine answer

end Replace
