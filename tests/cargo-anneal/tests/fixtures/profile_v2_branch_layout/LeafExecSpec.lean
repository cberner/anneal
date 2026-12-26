-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafInputSpec
import LeafMir

namespace LeafExec
open Trusted.MirAst Trusted.MirSemantics Spec LeafBuild LeafInput

-- The calls take a mutable receiver. Compare the entire returned caller
-- memory, including the counter, padding, untouched page bytes and both
-- shared inputs. Stack slots are private to the call.
structure Returns (fn : Nat) (name : String) (q : Query)
    (after : CallerMemory) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? LeafMir.program.bodies fn =
    some b ∧ b.identity = name ∧ BodyStaticAdmittedTb LeafMir.program b = true ∧
      ValidEntryArgsTb b q
  exactResult :
    let p := entryProgForBody LeafMir.program fn
    let mi := LeafMir.tbProgramMeta
    let result := TerminalOut.returned ⟨.unit, after⟩
    WellFormedTbWith p mi q ∧ ¬ DivergesTbWith p mi q ∧
      BehaviorTbWith p mi q result ∧
      ∀ o, BehaviorTbWith p mi q o → o = result

def Encoded (l : Layout) (s : LeafBuild.State) (bs : List AllocByte) :=
  encodeValV2 profileV2TargetEndian LeafMir.ty_2 (record l s) = .ok bs

def Step (l : Layout) (s : LeafBuild.State) (e : Entry) :=
  let next := l.append s e
  ∃ bs out, Encoded l s bs ∧ Encoded l next out ∧
    Returns 1 "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::append"
      (LeafInput.append s.page bs e) (memory next.page out (inputs e))

def dropName :=
  stringAppend "rust-path-v1::<tree_store::btree_base::RawLeafBuilder<'_>"
    " as core::ops::drop::Drop>::drop"

def Finalized (l : Layout) (s : LeafBuild.State) :=
  ∃ bs, Encoded l s bs ∧
    Returns 2 dropName (finish s.page bs) (memory s.page bs [])

-- Start a call at any legal prefix. At the final prefix the two Drop
-- assertions must both succeed, and the completed page is unchanged.
def Law : Prop :=
  ∀ l old xs, Sized l old xs → l.debug = false →
    old.length < 9223372036854775808 →
    (∀ done e rest s, xs = done ++ e :: rest → Prefix l old done s →
      Step l s e ∧ Prefix l old (done ++ [e]) (l.append s e)) ∧
    (Finalized l (l.build old xs) ∧ Finished l old xs (l.build old xs))

end LeafExec
