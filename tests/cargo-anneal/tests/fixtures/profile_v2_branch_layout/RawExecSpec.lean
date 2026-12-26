-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawInputSpec
import BranchBuildSpec

namespace RawExec
open Trusted.MirAst Trusted.MirSemantics Spec BranchBuild RawInput

-- The calls take a mutable receiver. Compare the entire returned caller
-- memory, including the counter, padding, untouched page bytes and the
-- optional shared key. Stack slots are private to the call.
structure Returns (fn : Nat) (name : String) (q : Query)
    (after : CallerMemory) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? RawMir.program.bodies fn =
    some b ∧ b.identity = name ∧ BodyStaticAdmittedTb RawMir.program b = true ∧
      ValidEntryArgsTb b q
  exactResult :
    let p := entryProgForBody RawMir.program fn
    let mi := RawMir.tbProgramMeta
    let result := TerminalOut.returned ⟨.unit, after⟩
    WellFormedTbWith p mi q ∧ ¬ DivergesTbWith p mi q ∧
      BehaviorTbWith p mi q result ∧
      ∀ o, BehaviorTbWith p mi q o → o = result

def Encoded (kind : Kind) (page : Bytes) (bs : List AllocByte) :=
  encodeValV2 profileV2TargetEndian kind.ty (kind.record page) = .ok bs

def firstName :=
  "rust-path-v1::tree_store::btree_base::RawBranchBuilder::<'b>::write_first_page"

def nthName :=
  "rust-path-v1::tree_store::btree_base::RawBranchBuilder::<'b>::write_nth_key"

def dropName :=
  stringAppend "rust-path-v1::<tree_store::btree_base::RawBranchBuilder<'_>"
    " as core::ops::drop::Drop>::drop"

def replaceName :=
  "rust-path-v1::tree_store::btree_base::BranchMutator::<'b>::write_child_page"

def First (w : Option Nat) (n : Nat) (page : Bytes) (p : Page)
    (sum : BitVec 128) :=
  let out := writeChild page n 0 p sum
  ∃ bs, Encoded (.branch w n 0) page bs ∧ Encoded (.branch w n 0) out bs ∧
    Returns 1 firstName (first page bs p sum) (caller out bs none)

def Step (w : Option Nat) (n i : Nat) (page key : Bytes) (p : Page)
    (sum : BitVec 128) :=
  let out := writeNthKey w n i page key p sum
  ∃ bs next, Encoded (.branch w n i) page bs ∧
    Encoded (.branch w n (i + 1)) out next ∧
    Returns 2 nthName (nth page bs key p sum i) (caller out next (some key))

def Finalized (w : Option Nat) (n : Nat) (page : Bytes) :=
  ∃ bs, Encoded (.branch w n n) page bs ∧
    Returns 3 dropName (finish page bs) (caller page bs none)

def Child (page : Bytes) (i : Nat) (p : Page) (sum : BitVec 128) :=
  let out := writeChildPage page i p sum
  ∃ bs, Encoded .mutator page bs ∧ Encoded .mutator out bs ∧
    Returns 4 replaceName (replace page bs i p sum) (caller out bs none)

-- A prefix identifies the initialized table slots. Only the child
-- numbers being encoded need to satisfy the PageNumber constraints.
def BuildCalls : Prop :=
  ∀ c p old ps ks, Ready c p old ps ks → old.length < 2 ^ 63 →
    ∀ sums : Checksums,
      let w := c.keyWidth
      let n := ks.length
      let initial := newPage false w n old
      (∀ child : Page, ps[0]? = some child → child.valid →
        First w n initial child (sums 0) ∧
        Prefix w ps ks sums old 0 (writeChild initial n 0 child (sums 0))) ∧
      (∀ i page key child, Prefix w ps ks sums old i page →
        ks[i]? = some key → ps[i + 1]? = some child → child.valid →
        Step w n i page key child (sums (i + 1)) ∧
        Prefix w ps ks sums old (i + 1)
          (writeNthKey w n i page key child (sums (i + 1)))) ∧
      ∃ out, build false w ps ks sums old = some out ∧ Finalized w n out

def ReplaceCall : Prop :=
  ∀ c s p ps ks used, branch c s p ps ks used →
    ∀ page, s p = some page → page.length < 2 ^ 63 →
      ∀ i, i ≤ ks.length → ∀ child : Page, child.valid → ∀ sum,
        Child page i child sum ∧
        Replaced c s p ps ks i child sum page (writeChildPage page i child sum)

end RawExec
