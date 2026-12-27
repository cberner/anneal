-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryTraceSpec
import EntryRootSpec
import EntryHitSpec
import EntryAscendSpec
import EntryWrittenSpec

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

-- read x p is the transaction's private image, including writes to a
-- page still held under an exclusive lease. publish updates that
-- image or records logical retirement. EntryVisibilitySpec relates
-- these updates to cache observations after release.
structure Backend (σ : Type) where
  read : σ → Store
  live : σ → Page → Option Unit
  publish : σ → Page → Option Bytes → σ → Prop

def mark {α : Type} (out : Option α) := out.map (fun _ => ())

def Backend.Tracks {σ : Type} (a : Backend σ) (x : σ) (d : Directory) :=
  ∀ p, a.live x p = mark (d p)

def Live (d : Directory) (p : Page) := ∃ node, d p = some node

-- Directory entries include live pages outside the edited tree.
-- A new allocation must avoid their full extents, not just their ids.
-- The grant and the exclusive-access decision come from the caller.
def Permitted (c : Config) (d : Directory) (p : Page) : Option Bytes → Prop
  | none => Live d p
  | some bs => (Live d p ∨ Fresh d p) ∧ p.valid ∧ bs.length = extent c p

-- The service operates after reservation in a successful transaction.
-- It accepts a permitted publication. Every outcome changes exactly the
-- target, including its unused bytes. This is the only law on private
-- state. Neither the law nor the service knows the expected tree.
def Backend.Contract {σ : Type} (a : Backend σ) (c : Config) :=
  ∀ x d p out, a.Tracks x d → Permitted c d p out →
    (∃ y, a.publish x p out y) ∧
    ∀ y, a.publish x p out y →
      a.read y = put (a.read x) p out ∧
      a.live y = put (a.live x) p (mark out)

-- A later request can use earlier writes under the same lease.
-- No extra get_page call is made while a writer holds the page.
inductive Run {σ : Type} (a : Backend σ) (c : Config) :
    σ → List Request → σ → Prop where
  | nil (x) : Run a c x [] x
  | step {x y z : σ} {r : Request} {rs out} :
      effect c (a.read x) r.target r.op = some out →
      a.publish x r.target out y → Run a c y rs z → Run a c x (r :: rs) z

-- Require progress as well as agreement for every service outcome.
def Settles (c : Config) (d : Directory) (s : Store) (rs : List Request)
    (db : Store) :=
  ∀ (σ : Type) (a : Backend σ), a.Contract c →
    ∀ x, a.read x = s → a.Tracks x d →
      (∃ y, Run a c x rs y) ∧
      ∀ y, Run a c x rs y → a.read y = db ∧ a.Tracks y (final d rs)

def Backed (c : Config) (d : Directory) (s : Store) (rs : List Request)
    (ids : List Page) (post : Store → Prop) :=
  Commit c d s rs ids fun db => Settles c d s rs db ∧ post db

-- Run verifies_pinned_redb_mutator using the pins and test binary in
-- SeparatorSpec.lean. Run captures_pinned_redb_mutator for the original
-- and contracted scans, admission and the check against the generated
-- programs. In the verification receipt, LeafAccessor::new is the
-- primary Profile v2 selection. WordProgram and ByteProgram contain
-- the complete 67-root capture at the same revision. EntryMir projects
-- each entry body in Lean. Check both specializations independently,
-- including the direct callee identities and all external services.
-- EntryNamesSpec lists the 19 service operations and the assumptions
-- relating page leases and snapshots to the logical store. These are
-- inputs to the supplementary programs, outside the primary selection.
-- The claim concerns this value projection on successful paths.
--
-- Assume the projection preserves values. In particular, copies,
-- reborrows and moves preserve the value read. The root cell is the
-- only mutable alias visible across calls. A drop runs on the logged
-- value without changing that cell or any pending page write. The
-- allocator, page tracker, option tests, result dispatch and access
-- guards satisfy EntryStepSpec and EntryTraceSpec. The two width calls
-- use the same type. The fixed-width specialization uses eight-byte
-- keys and values. The byte specialization uses variable widths.
--
-- EntryPathSpec and EntryGateSpec use Dispatch directly on the same
-- captures for recursive descent. They follow delete_helper through
-- leaf lookup or branch repair and back, including the miss case.
-- EntryHitSpec follows delete_leaf_at_position through the planner
-- and, if applicable, the builder, the page release and construction
-- of the value guard. A successful push appends the indicated page to
-- the transaction's private list of deferred frees. A value held for
-- in-place removal stays available until its guard drops.
-- For insert_helper, EntryWrittenSpec follows each successful leaf
-- action and parent continuation through its return. Dispatch tracks
-- values and call events, with explicit resumption for the tracker,
-- queue, owned byte copies and projected sibling drop. Assume that
-- slice.to_vec copies the bytes, Cow lends those same bytes and the
-- drop consumes only the named field. The returned guard retains
-- the selected page until it is dropped. Every continuation receives
-- the recorded live inputs. EntryRepairSpec and EntryAscendSpec
-- check the corresponding parent continuations for deletion, through
-- apply_child_deletion_result, sibling selection, branch promotion,
-- merge, re-split and retirement.
-- EntryRootSpec follows finish_deletion through all five return
-- variants to the root cell, including the child and key loops of
-- the branch builder. Arc::deref lends the same page tracker.
--
-- Assume the page, search, separator and allocation contracts listed
-- in TreeCheckSpec. A successful search supplies the deleted key's
-- slot. For the leaf edit, rebuild and repair, use the adapter
-- contracts of RouteSpec. EntrySuccessSpec derives plans from local
-- replies. It checks captured continuations for these model results
-- and separates guard return from the erase due on release. Assume
-- the full recursive MIR runs refine these results. The converse
-- from arbitrary MIR runs is outside the claim, as are the cache,
-- errors, reference validity, drop glue and guard lifetimes.
--
-- The call reads the old header and the real root page. A successful
-- recursive search supplies a slot in each open branch. A grant covers
-- each allocation along the return path. The split decision, contents
-- of the two child pages and output root are checked against the plan.
def InsertBytes (b : Instance) (c : Config) (pick : Separator) : Prop :=
  (∀ d s q buf k v, Inputs c d s → Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    let rs := [singleton q buf k v]
    create b c q k v (written c buf k v) ∧
    Backed c d s rs [] fun db =>
      Stored c (final d rs) db 0 q [(k, v)]) ∧
  ∀ d s h t (a : Source) (r : Result) rs ids x ts,
    Starts c d s h t → a.c = c → a.p = t.root →
    Put pick d s a true r rs ids → Cascade.Root c r (final d rs) x ts →
    let writes := rs ++ ts
    let height := if r.sibling.isSome then h + 1 else h
    s a.p = some a.page ∧ Cascade.Traversed d s a true r rs ids ∧
    Path.Routed c.keyWidth.isNone d s a true r rs ids ∧
    Rise.Written c.keyWidth.isNone d s a true r rs ids ∧
    promote b { a with n := t.rows.length } r x ∧
    Backed c d s writes ids fun db =>
      ∃ ys, Edited a.k a.v r t.rows ys ∧ ys.length = r.length t.rows.length ∧
        Stored c (final d writes) db height x.1 ys

def Dropped (key : Bytes) (xs ys : List Entry) :=
  ∃ l v r, xs = l ++ (key, v) :: r ∧ ys = l ++ r

-- A deletion miss must leave the root, including its checksum, alone.
-- On a hit, restrict the bulk proof to the search callback's single
-- index. The removed row has the requested key.
def DeleteKey (b : Instance) (c : Config) (pick : Separator) : Prop :=
  (∀ key allow, empty b c key allow) ∧
  (∀ d s h v (t : Driver.Search) key allow sum,
    Starts c d s h v → t.p = v.root → t.Open d s false →
    s t.p = some t.image ∧ Path.Searched c key allow false t (subtree t.p) ∧
    miss b c t.p t.image key sum v.rows.length allow ∧
    Stored c d s h t.p v.rows) ∧
  ∀ (j : Job) d s h v (t : Driver.Search) hs r rs ids sum root ts key,
    Starts c d s h v → j.a.c = c → t.p = v.root →
    h < 2 ^ 64 → j.single = true →
    (∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (key, value)) →
    Erase pick j d s t hs r rs ids → Install c (final d rs) r root ts →
    let before := rs ++ ts
    let writes := before ++ j.pending
    s t.p = some t.image ∧ Checked j d s t hs r rs ids ∧
    Path.Searched c key j.allow true t r.arg ∧
    CutPath.FoundOn c j.allow t ∧
    Repair.Ascend c.keyWidth.isNone j d s t hs r rs ids ∧
    remove b c t.p t.image key sum v.rows.length j.allow r.arg
      (endRoot (v.rows.length - 1) root) ∧
    Publish.Writes c.keyWidth.isNone c (v.rows.length - 1) r root ∧
    Verified c d s before ∧ (j.delayed = true → Untouched before j.a.p) ∧
    Backed c d s writes ids fun db =>
      ∃ ys, Removed j v.rows ys ∧ Dropped key v.rows ys ∧
        ys.length + 1 = v.rows.length ∧
        After c (final d writes) db h ys root

def Named (b : Instance) (path : String) :=
  b.identity = Trusted.MirAst.stringAppend "rust-path-v1::" path ∧
  b.count = 3 ∧ b.locals < 1000 ∧ b.code ≠ []

def Mutator (insert delete : Instance) (path : String)
    (c : Config) (pick : Separator) :=
  Named insert (Trusted.MirAst.stringAppend path "insert_bytes") ∧
  Named delete (Trusted.MirAst.stringAppend path "delete_key") ∧
  InsertBytes insert c pick ∧ DeleteKey delete c pick

def words (c : Config) := wordKeys { c with valueWidth := some 8 }
noncomputable def slices (c : Config) :=
  byteKeys { c with keyWidth := none, valueWidth := none }

def Linked : Prop :=
  AtLeaf.Linked false WordProgram.program ∧ AtLeaf.Linked true ByteProgram.program ∧
  Repair.Linked false WordProgram.program ∧ Repair.Linked true ByteProgram.program ∧
  Repair.Builders false WordProgram.program ∧ Repair.Builders true ByteProgram.program ∧
  Repair.Readers WordProgram.program ∧ Repair.Readers ByteProgram.program ∧
  CutPath.Linked false WordProgram.program ∧
  CutPath.Linked true ByteProgram.program ∧
  Publish.Linked false WordProgram.program ∧
  Publish.Linked true ByteProgram.program ∧
  Path.Bound false WordProgram.program ∧
  Path.Bound true ByteProgram.program ∧
  Calls.ProgramLink false WordProgram.program
    WordProgram.body_184 WordProgram.body_192 ∧
  Calls.ProgramLink true ByteProgram.program
    ByteProgram.body_184 ByteProgram.body_192

def Production : Prop :=
  (TreeCheck.Production ∧ Linked) ∧
  (∀ c, Mutator Calls.insertWord Calls.deleteWord
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::"
    (words c) (fun a _ => a)) ∧
  ∀ c, Mutator Calls.insertBytes Calls.deleteBytes
    "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::"
    (slices c) (byteSeparator none)

end Direct
