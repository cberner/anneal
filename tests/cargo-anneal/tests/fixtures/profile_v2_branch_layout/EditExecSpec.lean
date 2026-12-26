-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditInputSpec
import LeafEditSpec

namespace EditExec
open Trusted.MirAst Trusted.MirSemantics Spec EditInput

-- Entry checks and the initial Tree Borrows retagging include the
-- incoming key and value slices. This says nothing about later steps.
structure Started (fn : Nat) (name : String) (q : Query) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? EditMir.program.bodies fn =
    some b ∧ b.identity = name ∧ BodyStaticAdmittedTb EditMir.program b = true ∧
      ValidEntryArgsTb b q
  initial : ∃ s, initStateTbWith (entryProgForBody EditMir.program fn)
    EditMir.tbProgramMeta q = .ok s

-- The receiver and page are caller allocations. The result includes all
-- original caller allocations in their original order.
structure Returns (fn : Nat) (name : String) (q : Query)
    (after : CallerMemory) : Prop extends Started fn name q where
  exactResult :
    let p := entryProgForBody EditMir.program fn
    let mi := EditMir.tbProgramMeta
    let result := TerminalOut.returned ⟨.unit, after⟩
    WellFormedTbWith p mi q ∧ ¬ DivergesTbWith p mi q ∧
      BehaviorTbWith p mi q result ∧
      ∀ o, BehaviorTbWith p mi q o → o = result

def Encoded (kw vw : Option Nat) (page : Bytes) (bs : List AllocByte) :=
  encodeValV2 profileV2TargetEndian EditMir.ty_3 (record kw vw page) = .ok bs

def keyName :=
  "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::update_key_end"

def valueName :=
  "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::update_value_end"

def insertName :=
  "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::insert"

def replaceName :=
  "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::replace"

-- The value table begins after the whole key table. A fixed column
-- suppresses the corresponding update entirely.
def pos (key : Bool) (kw : Option Nat) (page : Bytes) (i : Nat) :=
  (if key then 4 else 4 + offsetBytes (LeafEdit.count page) kw.isSome) + 4 * i

def Signed (d : Int) := -(2 ^ 63) ≤ d ∧ d < 2 ^ 63

def Update (key : Bool) (kw vw : Option Nat) (i : Nat) (d : Int)
    (page out : Bytes) : Prop :=
  ∃ bs, Encoded kw vw page bs ∧
    Returns (if key then 12 else 9) (if key then keyName else valueName)
      (EditInput.shift page bs i d) (caller out bs .none)

-- A checked model step supplies a four-byte bound and a representable
-- sum only when there is a table. The edit laws below discharge the
-- model checks starting from a valid leaf.
def UpdateLaw (key : Bool) : Prop :=
  ∀ kw vw page i d out,
    PageInput.fits kw → PageInput.fits vw → page.length < 2 ^ 63 →
    i < 2 ^ 64 → Signed d →
    LeafEdit.updateEnd (if key then kw else vw) (pos key kw page i) d page =
      some out →
    out.length = page.length ∧ LeafEdit.count out = LeafEdit.count page ∧
      Update key kw vw i d page out

end EditExec
