-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes an isolated successful 64-bit relocation value projection.
-- anneal-assumes auxiliary inputs, field order and calls match pinned redb.
-- anneal-assumes a well-formed input tree with its row count fitting u64.
-- anneal-assumes canonical page numbers and representable offsets and extents.
-- anneal-assumes page size at most 2^32 and fixed widths below 2^64.
-- anneal-assumes a stable move map and a separate uncommitted-page set.
-- anneal-assumes all keys in each collection are valid, including unused keys.
-- anneal-assumes distinct keys within each collection are physically disjoint.
-- anneal-assumes each key equals or is disjoint from every live page.
-- anneal-assumes each requested live source has an uncommitted destination.
-- anneal-assumes this includes pages skipped under an unmapped ancestor.
-- anneal-assumes targets match source order and size and are pairwise disjoint.
-- anneal-assumes target extents are disjoint from all live source extents.
-- anneal-assumes new blocks are fresh, exclusively writable and uncached.
-- anneal-assumes valid, nonaliasing loans and stable images throughout reads.
-- anneal-assumes uncommitted pages can retire after their last buffer use.
-- anneal-assumes immutable handles can outlive retirement until dropped.
-- anneal-assumes the allocator, tracker and queue are live throughout the call.
-- anneal-assumes available unpoisoned locks and RelocCalls service contracts.
-- anneal-assumes no savepoint, pending removal or concurrent modification.
-- anneal-assumes sufficient stack and heap and no failed I/O or panic.
-- anneal-assumes debug assertions are disabled for the captured programs.

prelude
import RelocDecodeSpec

namespace Reloc
open Spec Trusted.MirSemantics

-- Field order follows the pinned no_std structs. The unobserved guard,
-- scratch vector, tracker and phantom types are distinct tokens.
def typed (root : Data) :=
  Data.fields [.allocator, .guard, root, .queue, .scratch, .tracker,
    .phantom, .phantom]

def tree (c : Config) (root : Data) :=
  Data.fields [.allocator, root, .queue, width c.keyWidth, width c.valueWidth]

def header (p : Page) (sum n : Nat) :=
  present (.fields [.page p, .num sum, .num n])

def answer : Option Page → Data
  | none => ok absent
  | some q => ok (present (.fields [.page q, .num 999]))

def changed (dest : Option Page) := ok (flag dest.isSome)

def headerAfter (p : Page) (sum n : Nat) : Option Page → Data
  | none => header p sum n
  | some q => header q 999 n

def Supported (c : Config) : Prop :=
  c.pageSize ≤ 2^32 ∧
  (∀ w, c.keyWidth = some w → w < 2^64) ∧
  (∀ w, c.valueWidth = some w → w < 2^64)

def Matches (k : Kind) (c : Config) : Prop :=
  c.keyWidth = k.width ∧ c.valueWidth = k.width

def EntryPoints : Prop :=
  Kind.word.typed.identity = "tree_store::btree::BtreeMut::<u64, u64>::relocate" ∧
  Kind.bytes.typed.identity =
    "tree_store::btree::BtreeMut::<&[u8], &[u8]>::relocate" ∧
  Input.untyped.identity = "tree_store::btree::UntypedBtreeMut::relocate" ∧
  Input.helper.identity = "tree_store::btree::UntypedBtreeMut::relocate_helper"

-- Relate the three PageNumber operations in the value projection to
-- the captured serialized_size, to_le_bytes and from_le_bytes bodies.
-- Branch numbers in a well-formed tree are canonical. For each read or
-- write, use that exact array and preserve the caller memory.
def PagePrograms (p : Trusted.MirAst.Program) :=
  p.bodies[3]? = some MoveSeq.body_34 ∧
  p.bodies[4]? = some MoveSeq.body_35 ∧
  p.bodies[5]? = some MoveSeq.body_40

def PageCalls (program : Trusted.MirAst.Program) : Prop :=
  ∀ k r f,
    (∀ n, Primitive k r .pageSize [] f (.num n) f →
      Specifies program 3
        "rust-path-v1::tree_store::page_store::base::PageNumber::serialized_size"
        (fun q => some (.returned ⟨word n, q.callerMem⟩))) ∧
    ∀ p : Page, p.valid → ∀ cm, validCallerMemory cm = true →
      (∀ bs, Primitive k r .encode [.page p] f (.bytes bs) f →
        Exact program 4 ⟨[pageVal p], cm⟩ (.returned ⟨arrayVal bs, cm⟩)) ∧
      ∀ q, Primitive k r .decode [.bytes p.encode] f (.page q) f →
        Exact program 5 ⟨[arrayVal p.encode], cm⟩ (.returned ⟨pageVal q, cm⟩)

-- Supply a finite execution and rule out any alternative successful
-- return, receiver or store in the same projection.
def ExactRun (k : Kind) (r : Plan) (b : Instance) (xs : List Data)
    (before : Memory) (ret recv : Data) (after : Memory) : Prop :=
  Executes k r b xs before ret recv after ∧
  ∀ v a m, Executes k r b xs before v a m → ret = v ∧ recv = a ∧ after = m

def Empty : Prop :=
  ∀ k r c s, Supported c →
    ExactRun k r Input.untyped [tree c absent, .map] (initial s)
      (ok (flag false)) (tree c absent) (initial s) ∧
    (Matches k c →
      ExactRun k r k.typed [typed absent, .map] (initial s)
        (ok (flag false)) (typed absent) (initial s))

-- All three executions start with the same grants and produce the same
-- store, visit counts and retirement effects. The input count must fit
-- the u64 header. The old checksum is arbitrary.
def Law : Prop :=
  ∀ k c s r h t, Supported c → WellFormedTree c s h t → Grants c s r t.pages →
    t.rows.length < 2^64 → ∀ sum : BitVec 128,
    let before := header t.root sum.toNat t.rows.length
    let dest := r.request t.root
    let after := headerAfter t.root sum.toNat t.rows.length dest
    ∃ m, Result c s r h t m ∧
      ExactRun k r Input.helper [tree c before, .page t.root, .map] (initial s)
        (answer dest) (tree c before) m ∧
      ExactRun k r Input.untyped [tree c before, .map] (initial s)
        (changed dest) (tree c after) m ∧
      (Matches k c →
        ExactRun k r k.typed [typed before, .map] (initial s)
          (changed dest) (typed after) m)

namespace Decode
open Trusted.MirAst

-- Existence rules out an empty relation. Quantify the postcondition
-- over every successful return, with no prescribed output store.
def Ensures (p : Program) (k : Kind) (r : Plan) (e : Entry)
    (xs : List Data) (before : Memory) (ret recv : Data) (post : Memory → Prop) :=
  (∃ m, Runs p k r e xs before ret recv m) ∧
  ∀ v a m, Runs p k r e xs before v a m → v = ret ∧ a = recv ∧ post m

def Vacant (p : Program) : Prop :=
  ∀ k r c s, Supported c →
    Ensures p k r .untyped [tree c absent, .map] (initial s)
      (ok (flag false)) (tree c absent) (fun m => m = initial s) ∧
    (Matches k c →
      Ensures p k r .typed [typed absent, .map] (initial s)
        (ok (flag false)) (typed absent) (fun m => m = initial s))

def Trees (p : Program) : Prop :=
  ∀ k c s r h t, Supported c → WellFormedTree c s h t → Grants c s r t.pages →
    t.rows.length < 2^64 → ∀ sum : BitVec 128,
    let before := header t.root sum.toNat t.rows.length
    let dest := r.request t.root
    let after := headerAfter t.root sum.toNat t.rows.length dest
    Ensures p k r .helper [tree c before, .page t.root, .map] (initial s)
      (answer dest) (tree c before) (Result c s r h t) ∧
    Ensures p k r .untyped [tree c before, .map] (initial s)
      (changed dest) (tree c after) (Result c s r h t) ∧
    (Matches k c →
      Ensures p k r .typed [typed before, .map] (initial s)
        (changed dest) (typed after) (Result c s r h t))

def Correct (p : Program) := Faithful p ∧ Vacant p ∧ Trees p

def Captured := Correct MoveSeq.program ∧ Correct MoveMir.program

end Decode

end Reloc

namespace RelocSpec
open Reloc Trusted.MirSemantics

-- The eleven bodies and their safety obligations are the layout unit.
-- RelocInput adds a reviewed MIR projection to its property. The claim
-- for those extra bodies is about values under the primitive contracts
-- in RelocCalls, without an Anneal memory-safety judgment for them.
def specs : SpecsV2 :=
  { safety := Spec.specs.safety
    property := fun p =>
      Spec.specs.property p ∧ EntryPoints ∧ NativeView.Both ∧ PagePrograms p ∧
      PageCalls p ∧ Empty ∧ Law ∧ Decode.Captured }

end RelocSpec
