-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import JournalSpec

namespace PageLog
open Spec BuilderBudget LeafErase
open BranchBuild (Checksums)
open LeafEdit (accepts)

-- For every prefix, take the next argument from the caller's list
-- and run the actual writer with the buffer at that prefix. The same
-- allocation contents flow into the finalization check.
def LeafCalls (c : Config) (old : Bytes) (xs : List Entry) :=
  let l := layout c xs
  (∀ done e rest, xs = done ++ e :: rest →
    LeafExec.Step l (l.build old done) e) ∧
  LeafExec.Finalized l (l.build old xs)

def BranchCalls (c : Config) (old : Bytes) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) :=
  let w := c.keyWidth
  let n := ks.length
  let initial := BranchBuild.newPage false w n old
  (∃ first, ps[0]? = some first ∧ RawExec.First w n initial first (sums 0)) ∧
  (∀ i, i < n → ∃ page key child,
    BranchBuild.buildThrough false w ps ks sums old i = some (i, page) ∧
    ks[i]? = some key ∧ ps[i + 1]? = some child ∧
    RawExec.Step w n i page key child (sums (i + 1))) ∧
  ∃ out, BranchBuild.build false w ps ks sums old = some out ∧
    RawExec.Finalized w n out

-- Call evidence for a successful effect. The byte model schedules calls
-- and re-enters with fresh borrows. The full outer MIR is separate.
def Calls (c : Config) (s : Store) (p : Page) : Op → Prop
  | .buildLeaf old xs => LeafCalls c old xs
  | .buildBranch old ps ks sums => BranchCalls c old ps ks sums
  | .insert l _ k v =>
    ∃ page out, s p = some page ∧
      LeafEdit.sufficientInsert c p l.length k v page ∧
      LeafEdit.insert c l.length k v page = some out ∧
      EditExec.Insertion c l.length k v page out
  | .replace l _ _ _ v =>
    ∃ page out, s p = some page ∧
      LeafEdit.sufficientReplace c l.length v page ∧
      LeafEdit.replace c l.length v page = some out ∧
      EditExec.Replacement c l.length v page out
  | .patch src l _ _ _ v =>
    ∃ page, s src = some page ∧ LeafEdit.replace c l.length v page =
      some (LeafEdit.write page (LeafEdit.valueAt c page l.length) v)
  | .erase xs ids one =>
    ∃ page, s p = some page ∧ collect c page ids = plan c xs ids ∧
      EraseTrace.Result one c p xs ids page ∧
      (one = true → ∃ i, ids = [i] ∧ EraseTrace.SinglePlan c xs i page)
  | .redirect _ _ i child sum =>
    ∃ page, s p = some page ∧ RawExec.Child page i child sum
  | .copyBranch src _ _ =>
    ∃ page, s src = some page ∧ page.length = extent c p ∧ page.length < 2 ^ 63
  | .retire => True

-- Supply the inputs for the raw leaf, edit and removal receipts. This
-- includes every builder prefix and the page read by each mutator. The
-- byte and reader laws require no execution premise. Linked adds the
-- corresponding call evidence.
def Enables (c : Config) (s : Store) (p : Page) : Op → Prop
  | .buildLeaf old xs =>
    let l := layout c xs
    LeafBuild.Sized l old xs ∧ old.length < 2 ^ 63 ∧
      (∀ done rest, xs = done ++ rest →
        LeafBuild.Prefix l old done (l.build old done)) ∧
      LeafBuild.Finished l old xs (l.build old xs)
  | .insert l r k v =>
    ∃ page, LeafEdit.CanInsert c s p page l r k v ∧
      LeafEdit.sufficientInsert c p l.length k v page ∧
      page.length < 2 ^ 63 ∧ PageInput.fits c.keyWidth ∧ PageInput.fits c.valueWidth
  | .replace l r k old v =>
    ∃ page, LeafEdit.CanReplace c s p page l r k old v ∧
      LeafEdit.sufficientReplace c l.length v page ∧
      page.length < 2 ^ 63 ∧ PageInput.fits c.keyWidth ∧ PageInput.fits c.valueWidth
  | .erase xs ids one =>
    ∃ page, s p = some page ∧ collect c page ids = plan c xs ids ∧
      leaf c s p xs ∧ Legal xs.length ids ∧
      (one = true → ∃ i, ids = [i]) ∧
      page.length < 2 ^ 63 ∧ PageInput.fits c.keyWidth ∧ PageInput.fits c.valueWidth
  | op => Calls c s p op

abbrev Evidence := Config → Store → Page → Op → Prop

-- Require the intermediate pages to agree with the directory after
-- every step. A later overwrite cannot conceal a broken earlier write.
def Checked (calls : Evidence) (c : Config) (d : Directory) (s : Store) :
    List Request → Prop
  | [] => True
  | r :: rs =>
    let next := advance d r
    calls c s r.target r.op ∧
      ∃ out, effect c s r.target r.op = some out ∧
        let db := put s r.target out
        Present c db next ∧ Disjoint next ∧ Checked calls c next db rs

def Untouched (rs : List Request) (p : Page) :=
  ∀ r, r ∈ rs → p ≠ r.target

def Supported (c : Config) :=
  c.pageSize < 4294967296 ∧ PageInput.fits c.keyWidth ∧
    PageInput.fits c.valueWidth

-- Only initial pages and granted input buffers occur in the premises.
-- New and retained live pages have the same read guarantee.
def Law : Prop :=
  ∀ c d s rs, Supported c → Disjoint d → Present c s d → Prepared c d rs →
    Checked Enables c d s rs ∧
    ∃ db, execute c s rs = some db ∧
      Present c db (final d rs) ∧ Disjoint (final d rs) ∧
      (∀ p node, final d rs p = some node → Reads c db p node) ∧
      ∀ p, Untouched rs p → db p = s p ∧ final d rs p = d p

def Linked : Prop :=
  LeafExec.Law → EditExec.InsertLaw → EditExec.ReplaceLaw →
  EraseTrace.SingleLaw → EraseTrace.BulkLaw → ∀ c d s rs,
    Checked Enables c d s rs → Checked Calls c d s rs

end PageLog
