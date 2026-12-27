-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PackSites
import Path

namespace MVCC.Packing
open Pages Cow

inductive Site where
  | promote
  | leaf
  | branch

-- Resolve the actual mutable operand via Try::branch and, for the
-- prefix copy, IndexMut. A grant is the page number supplied by the
-- allocator service for this invocation. The checked loop invariants
-- retain that same page or its mutator until the result is extracted.
open Flow PackMir in
def target (s : Site) (grant : Nat) : Option Nat :=
  match s with
  | .promote =>
    match sectionEvents insertValue 102 114 [0] [104, 105, 272, 111, 112, 113] with
    | some [.call 104 _ [.field (.input 1) 6, .result 102, .result 103],
        .call 105 _ [.result 104], .call 272 _ [.field (.result 105) 0],
        .call 111 _ [.result 272, _], .call 112 _ [.result 111, .input 51],
        .call 113 _ [.field (.result 105) 0], .stopped 114] => some grant
    | _ => none
  | .leaf =>
    match sectionEvents packChildren 52 69 [0, 0] [57, 58, 148, 64, 65, 66] with
    | some [.call 57 _ [.input 5, .result 56, .input 27],
        .call 58 _ [.result 57], .call 148 _ [.field (.result 58) 0],
        .call 64 _ [.result 148, .result 63], .call 65 _ [.field (.result 58) 0],
        .call 66 _ [.field (.result 58) 0, _, _], .stopped 69] => some grant
    | _ => none
  | .branch =>
    match sectionEvents packChildren 99 116 [0, 0] [104, 105, 154, 111, 112, 113] with
    | some [.call 104 _ [.input 5, .result 103, .input 27],
        .call 105 _ [.result 104], .call 154 _ [.field (.result 105) 0],
        .call 111 _ [.result 154, .result 110], .call 112 _ [.field (.result 105) 0],
        .call 113 _ [.result 112], .stopped 116] => some grant
    | _ => none

-- A pack_subtrees call frees or queues the source. A promotion leaves
-- retirement to the ordinary tree update, which can still use the
-- original leaf. Interpret free_if_uncommitted by the exact shard hit.
open Flow PackMir in
def disposition (l : Ledger) (p : Nat) : Option Ledger.Fate :=
  let bit := Slots.bit (l.members.contains p)
  match exitEvents packChildren 124 [bit] [125, 131] with
  | some [.call 125 _ [.input 5, .input 1, .input 27],
      .store (.input 7) (.result 134), .returned _] => some .freed
  | some [.call 125 _ [.input 5, .input 1, .input 27],
      .call 131 _ [.result 130, .input 1], .store (.input 7) (.result 134),
      .returned _] => some .deferred
  | _ => none

-- Include the initial copy and arbitrary prefixes of the loop.
-- The bytes and the number of changes are M3 inputs. For permission,
-- every well-sized replacement is allowed, including a partial copy
-- with an unspecified suffix. No ownership test is a premise.
inductive Writes (c : Scope) (s : Site) (grant : Nat) (h : Heap) : Heap → Prop where
  | nil : Writes c s grant h h
  | next {i p} (earlier : Writes c s grant h i)
      (operand : target s grant = some p)
      (raw : Blob) (size : capacity c.size p = raw.length) :
      Writes c s grant h (overwrite i p raw)

def Copy (c : Scope) (h : Heap) :=
  ∀ s grant buf j, Fresh h.store grant → Shape c.size grant buf →
    Writes c s grant (reserve c h grant buf) j →
    Run c h j ∧ Safe c j ∧ Writable c j grant ∧
    (∀ d, Backed h.store d → M1.Fresh d (page grant)) ∧
    Preserves c.links c.roots h.store j.store ∧
    ∀ p, Live h.store p → Separate grant p ∧ j.store p = h.store p ∧
      disposition j.ledger p = h.ledger.retire p ∧
      (Reach c.links h.store c.roots p → disposition j.ledger p = some .deferred)

def Retire (c : Scope) (h : Heap) :=
  ∀ p, disposition h.ledger p = h.ledger.retire p ∧
    (disposition h.ledger p = some .freed →
      Exclusive c h p ∧ Step c h (release h p) ∧ Safe c (release h p) ∧
        Preserves c.links c.roots h.store (release h p).store) ∧
    (disposition h.ledger p = some .deferred → Step c h h)

def Law :=
  PackCode.Law ∧ PackSites.Law ∧ (∀ s grant, target s grant = some grant) ∧
    ∀ c h, Safe c h → Copy c h ∧ Retire c h

end MVCC.Packing
