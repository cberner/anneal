-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FieldsSpec
import CountSpec
import ReaderSpec
import BranchReaderSpec

namespace Header
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

def opened (cm : CallerMemory) (v kw vw : Val) (count : Nat) : TerminalOut :=
  .returned ⟨.tuple [v, kw, vw, word count], cm⟩

-- With debug assertions off, the constructor accepts even a page whose
-- tag is wrong. A short buffer must abort before it can expose a count.
noncomputable def openLeaf (q : Query) : Option TerminalOut :=
  match q.args with
  | [.slicePtr p n, kw, vw] =>
    if 4 ≤ n.toNat then
      (buffer q.callerMem p n).map fun bytes =>
        opened q.callerMem (.slicePtr p n) kw vw (readNat 2 (bytes.drop 2))
    else some (.aborted q.callerMem)
  | _ => none

-- For a stored leaf the caller gets the actual number of entries,
-- the same slice and the same widths, with no change to caller memory.
def CountLaw (p : Program) : Prop :=
  ∀ c s id rows bytes, leaf c s id rows → s id = some bytes →
    ∀ b q v kw vw, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
      ValidEntryArgsV2 b q → q.args = [v, kw, vw] →
      Reads q.callerMem v bytes →
      Exact p 0 q (opened q.callerMem v kw vw rows.length) ∧
        Fields.LeafFields c bytes rows

-- Construct a valid call for every buffer a slice can hold. This also
-- exercises the abort contract on inputs shorter than the header.
def InputLaw (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ (xs : Bytes) kw vw, xs.length < 9223372036854775808 →
      fits kw → fits vw →
      let cm := supplied .shared xs
      let v := view xs
      Reads cm v xs ∧
        let q : Query := ⟨[v, width kw, width vw], cm⟩
        ValidEntryArgsV2 b q ∧
        Exact p 0 q (if 4 ≤ xs.length then
          opened cm v (width kw) (width vw) (readNat 2 (xs.drop 2))
        else .aborted cm)

-- The Rust accessor allocated at the call site is the encoded result
-- of new. On this domain the caller supplies only the layout, slice
-- size and representable widths. Clean follows from the encoding.
def CachedLaw (prog : Program) : Prop :=
  ∀ c s id rows xs, leaf c s id rows → s id = some xs →
    xs.length < 9223372036854775808 → fits c.keyWidth → fits c.valueWidth →
    let v := view xs
    let k := width c.keyWidth
    let w := width c.valueWidth
    let cm := supplied .shared xs
    let q : Query := ⟨[v, k, w], cm⟩
    let result := Val.tuple [v, k, w, word rows.length]
    Exact prog 0 q (.returned ⟨result, cm⟩) ∧
      ∃ bs, encodeValV2 profileV2TargetEndian ReadMir.ty_2 result = .ok bs ∧
        let call := Count.receiver xs bs
        ValidEntryArgsTb ReadMir.body_3 call ∧
          Count.ReadCount ReadMir.program ReadMir.tbProgramMeta call rows.length ∧
          Reader.Leaf c xs rows bs

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        openLeaf ∧ CountLaw p ∧ InputLaw p ∧
      Fields.LeafFieldLaw ∧ Fields.BranchFieldLaw ∧
      Count.Accessor ∧ CachedLaw p ∧ BranchReader.Law }

end Header
