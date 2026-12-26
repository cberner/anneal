-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteSpec
import FieldsSpec
import RawExecSpec

namespace BranchNew
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Write

def initial (v kw count : Val) := Val.tuple [v, kw, count, word 0]

-- An empty branch fails its assertion before either store.
noncomputable def model (q : Query) : Option TerminalOut :=
  match q.args with
  | [.slicePtr p n, .scalar count, kw] =>
    if count.bits.toNat = 0 then some (.aborted q.callerMem)
    else start q.callerMem p n 2 count.bits.toNat
      (initial (.slicePtr p n) kw (.scalar count))
  | _ => none

def HeaderLaw (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ (a pad x y : BitVec 8) (tail : Bytes) count kw,
      4 + tail.length < 9223372036854775808 → 0 < count → count < 65536 →
      fits kw →
      let src := [a, pad, x, y] ++ tail
      let dst := [2, pad] ++ little 2 count ++ tail
      let cm := supplied .mut src
      let cm' := supplied .mut dst
      let v := view src
      Reads cm v src ∧
        let k := width kw
        let q : Query := ⟨[v, word count, k], cm⟩
        ValidEntryArgsV2 b q ∧
        Exact p 0 q (.returned ⟨initial v k (word count), cm'⟩) ∧
        Reads cm' v dst

-- A sized request gives the caller both the initialized in-memory
-- builder and the header expected by the first child write.
def Begins (prog : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b →
    ∀ c p old ps ks, BranchBuild.Ready c p old ps ks →
      old.length < 9223372036854775808 →
      let v := view old
      let k := width c.keyWidth
      let n := word ks.length
      let q : Query := ⟨[v, n, k], supplied .mut old⟩
      let out := BranchBuild.newPage false c.keyWidth ks.length old
      let after := supplied .mut out
      ValidEntryArgsV2 b q ∧
        Exact prog 0 q (.returned ⟨initial v k n, after⟩) ∧
        Reads after v out ∧
        BranchBuild.holds out 0 (BranchBuild.header old ks.length)

def ReadableBuild : Prop :=
  ∀ c p old ps ks, BranchBuild.Ready c p old ps ks →
    (∀ q, q ∈ ps → q.valid) →
    ∀ debug sums, ∃ page,
      BranchBuild.build debug c.keyWidth ps ks sums old = some page ∧
        Fields.BranchFields c page
          (page.take (BranchBuild.size c.keyWidth ks)) ps ks

def ReadableUpdate : Prop :=
  ∀ c s p ps ks used, branch c s p ps ks used → (∀ q, q ∈ ps → q.valid) →
    ∀ page, s p = some page →
    ∀ i, i ≤ ks.length → ∀ child : Page, child.valid → ∀ sum,
      let out := BranchBuild.writeChildPage page i child sum
      let installed := BranchBuild.install s p out
      readPage c installed p = some (.branch (ps.set i child) ks) ∧
        Fields.BranchFields c out
          (out.take (BranchBuild.size c.keyWidth ks)) (ps.set i child) ks

-- A large count must abort on the actual constructor, including its
-- initial tag write. No table offsets or writer result are assumed.
def CountAbort (p : Program) : Prop :=
  ∀ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
    ∀ (old : Bytes) count kw,
      4 ≤ old.length → old.length < 2^63 → 65536 ≤ count → count < 2^64 →
      fits kw →
      let q : Query := ⟨[view old, word count, width kw],
        PageInput.supplied .mut old⟩
      ValidEntryArgsV2 b q ∧
        Exact p 0 q (.aborted (PageInput.supplied .mut (2 :: old.drop 1)))

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0
        "rust-path-v1::tree_store::btree_base::RawBranchBuilder::<'b>::new"
        model ∧ HeaderLaw p ∧ Begins p ∧
      BranchBuild.BuildLaw ∧ ReadableBuild ∧
      BranchBuild.ReplaceLaw ∧ ReadableUpdate ∧
      RawExec.BuildCalls ∧ RawExec.ReplaceCall ∧ CountAbort p }

end BranchNew
