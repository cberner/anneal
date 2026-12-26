-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteSpec
import LeafBuildSpec
import FieldsSpec
import LeafExecSpec

namespace LeafNew
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Write

def initial (v kw vw count budget : Val) :=
  Val.tuple [v, kw, vw, count, budget, word 0]

noncomputable def model (q : Query) : Option TerminalOut :=
  match q.args with
  | [.slicePtr p n, .scalar count, kw, vw, budget] =>
    start q.callerMem p n 1 count.bits.toNat
      (initial (.slicePtr p n) kw vw (.scalar count) budget)
  | _ => none

-- Any buffer big enough to hold the header, even when it is too small
-- for a subsequent append. The count and padding fix the initial prefix.
def HeaderLaw (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ (a pad x y : BitVec 8) (tail : Bytes) count kw vw budget,
      4 + tail.length < 9223372036854775808 → count < 65536 →
      fits kw → fits vw → budget < 18446744073709551616 →
      let src := [a, pad, x, y] ++ tail
      let dst := [1, pad] ++ little 2 count ++ tail
      let cm := supplied .mut src
      let cm' := supplied .mut dst
      let v := view src
      Reads cm v src ∧
        let k := width kw
        let w := width vw
        let q : Query := ⟨[v, word count, k, w, word budget], cm⟩
        ValidEntryArgsV2 b q ∧
        Exact p 0 q (.returned
          ⟨initial v k w (word count) (word budget), cm'⟩) ∧
        Reads cm' v dst

-- The release constructor establishes the prefix invariant for every
-- sized request. The caller supplies the allocation, item lengths and
-- widths. The first four bytes and the unwritten suffix are outputs.
def Begins (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ l old xs, LeafBuild.Sized l old xs → l.debug = false →
      old.length < 9223372036854775808 →
      let v := view old
      let k := width l.config.keyWidth
      let w := width l.config.valueWidth
      let n := word l.count
      let budget := word l.keyBytes
      let q : Query := ⟨[v, n, k, w, budget], supplied .mut old⟩
      let s := l.new old
      let after := supplied .mut s.page
      ValidEntryArgsV2 b q ∧
        Exact p 0 q (.returned ⟨initial v k w n budget, after⟩) ∧
        Reads after v s.page ∧ LeafBuild.Prefix l old [] s

-- The final page supports field reads even without a key order.
def ReadableBuild : Prop :=
  ∀ l old xs, LeafBuild.Sized l old xs →
    let page := (l.build old xs).page
    ∀ (db : Store) (p : Page), p.valid → 0 < l.config.pageSize →
      old.length = l.config.pageSize * 2 ^ p.order →
      old.length < 18446744073709551616 → db p = some page →
      Fields.LeafFields l.config page xs

-- A large count must abort on the actual constructor, including its
-- initial tag write. No table offsets or writer result are assumed.
def CountAbort (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ (old : Bytes) count kw vw budget,
      4 ≤ old.length → old.length < 2^63 → 65536 ≤ count → count < 2^64 →
      fits kw → fits vw → budget < 2^64 →
      let q : Query := ⟨[view old, word count, width kw, width vw, word budget],
        PageInput.supplied .mut old⟩
      ValidEntryArgsV2 b q ∧
        Exact p 0 q (.aborted (PageInput.supplied .mut (1 :: old.drop 1)))

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::new"
        model ∧ HeaderLaw p ∧ Begins p ∧ LeafBuild.BuildLaw ∧ ReadableBuild ∧
        LeafExec.Law ∧ CountAbort p }

end LeafNew
