-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocStep

namespace Reloc
open Spec

inductive Kind where
  | word
  | bytes

def Kind.width : Kind → Option Nat
  | .word => some 8
  | .bytes => none

def Kind.typed : Kind → Instance
  | .word => Input.typedWord
  | .bytes => Input.typedBytes

def Kind.get : Kind → Instance
  | .word => Input.typedRootWord
  | .bytes => Input.typedRootBytes

def Kind.fixed : Kind → Instance
  | .word => Input.widthWord
  | .bytes => Input.widthBytes

def width : Option Nat → Data
  | none => absent
  | some n => present (.num n)

-- A frame can hold one exclusive PageMut grant. Recursive descent saves
-- the parent's buffer, starts with no grant and must return with none.
-- The store observes a buffer when its owner is dropped.
structure Frame where
  mem : Memory
  grant : Option Page
  buf : Bytes
  -- A successful removal from UncommittedPages has to be consumed by
  -- TransactionalMemory::free before returning the writable grant.
  pending : Option Page

def closed (m : Memory) : Frame := ⟨m, none, [], none⟩
def opened (m : Memory) (q : Page) (bs : Bytes) : Frame := ⟨m, some q, bs, none⟩

def removed (m : Memory) (q : Page) (bs : Bytes) (p : Page) : Frame :=
  ⟨m, some q, bs, some p⟩

def member (r : Plan) (m : Memory) (p : Page) :=
  r.uncommitted p && decide ((m p).freed = 0)

def Slice (bs : Bytes) (lo hi : Nat) (part : Bytes) : Prop :=
  ∃ pre post, bs = pre ++ part ++ post ∧ pre.length = lo ∧ lo + part.length = hi

def Overwrite (bs : Bytes) (lo hi : Nat) (src out : Bytes) : Prop :=
  ∃ pre old post, bs = pre ++ old ++ post ∧ pre.length = lo ∧
    lo + old.length = hi ∧ src.length = old.length ∧ out = pre ++ src ++ post

def found : Option Page → Data
  | some p => present (.page p)
  | none => absent

-- Primitive effects assumed on successful calls. The caller supplies
-- exclusive access to the granted allocations and stable reads of the
-- others, a live allocator, no savepoints, successful I/O, enough stack
-- and heap, and an unpoisoned lock. Clones share the allocator and queue.
-- No other actor changes the tree, map or allocations during the call.
-- The source contains the exact live bytes. Every reserved destination
-- is a fresh, exclusively writable block with no stale cache entry.
-- The allocation geometry admits these regions and orders, and address
-- calculations fit the backing store's offsets. Disjoint blocks do not
-- alias. Assume retirement of an uncommitted page can follow the last
-- use of its immutable buffer, before the page handle drops. This is
-- specific to debug assertions off. free_helper's debug check requires
-- an empty read reference count.
-- The projection counts this invocation's pushes on the shared queue.
-- Plan.request describes redb's no_std BTreeMap. Plan.uncommitted
-- describes the union of the allocator's BTreeSet shards at entry. There are no
-- pending removals, and all shard locks are available.
-- PageNumber encoding and decoding use the same operations as Spec.specs.
inductive Primitive (k : Kind) (r : Plan) :
    Site → List Data → Frame → Data → Frame → Prop where
  | wordSize {f} : Primitive k r .wordSize [] f (.num 8) f
  | derefMemory {f} : Primitive k r .derefMemory [.memoryArc] f .transaction f
  | derefSet {f} : Primitive k r .derefSet [.setArc] f .allocated f
  | cloneAllocator {f} :
      Primitive k r .cloneAllocator [.allocator] f .allocator f
  | cloneQueue {f} : Primitive k r .cloneQueue [.queue] f .queue f
  | getPage {m p bs} : store m p = some bs → bs.length < 2^63 →
      Primitive k r .txPage [.transaction, .page p, absent] (closed m)
        (ok (.input p bs)) (closed (fetch m p))
  | lookup {f p dest} : CanLookup r p → r.request p = dest →
      Primitive k r .lookup [.map, .page p] f (found dest) f
  | getMut {m q bs} : r.uncommitted q = true → store m q = some bs →
      bs.length < 2^63 →
      Primitive k r .txMut [.transaction, .page q] (closed m)
        (ok .owner) (opened m q bs)
  | memory {f p bs} : Primitive k r .memory [.input p bs] f (.bytes bs) f
  | memoryMut {m q bs i} : Primitive k r .memoryMut [.alias i .owner]
      (opened m q bs) .output (opened m q bs)
  | number {m q bs} :
      Primitive k r .number [.owner] (opened m q bs) (.page q) (opened m q bs)
  | copy {m q before src} : List.length before = List.length src →
      Primitive k r .copySlice [.output, .bytes src] (opened m q before)
        unitVal (opened m q src)
  | lockRef {f} : Primitive k r .lockRef [.queue] f .mutex f
  | lock {f} : Primitive k r .lock [.mutex] f (ok .lockGuard) f
  | unlockResult {f} :
      Primitive k r .unlockResult [ok .lockGuard] f .lockGuard f
  | ignoreTracker {f} : Primitive k r .ignoreTracker [] f .ignoreTracker f
  | remove {m p q bs b} : CanRemove r p → member r m p = b →
      Primitive k r .remove [.allocated, .page p] (opened m q bs) (flag b)
        (if b then removed m q bs p else opened m q bs)
  | txFree {m p q bs} :
      Primitive k r .txFree [.transaction, .page p, .ignoreTracker]
        (removed m q bs p) unitVal (opened (release m p) q bs)
  | listRef {i f} : Primitive k r .listRef [.alias i .lockGuard] f .vector f
  | push {p f} : Primitive k r .push [.vector, .page p] f unitVal
      { f with mem := enqueue f.mem p }
  | branch {f x} : Primitive k r .branch [ok x] f (.tagged 0 [x]) f
  | unwrapPage {f p} :
      Primitive k r .unwrapPage [present (.page p)] f (.page p) f
  | iter {f i n} : Primitive k r .iter [range i n] f (range i n) f
  | index {f bs i j part} : Slice bs i j part →
      Primitive k r .index [.bytes bs, range i j] f (.bytes part) f
  | readBack {m p bs i j part} : Slice bs i j part →
      Primitive k r .index [.output, range i j] (opened m p bs)
        (.bytes part) (opened m p bs)
  | indexMut {m p bs i j} : i ≤ j → j ≤ List.length bs →
      Primitive k r .indexMut [.output, range i j] (opened m p bs)
        (.span i j) (opened m p bs)
  | write {m p bs i j src out} : Overwrite bs i j src out →
      Primitive k r .copySlice [.span i j, .bytes src] (opened m p bs)
        unitVal (opened m p out)
  | array2 {f bs} : List.length bs = 2 →
      Primitive k r .array2 [.bytes bs] f (ok (.bytes bs)) f
  | array8 {f bs} : List.length bs = 8 →
      Primitive k r .array8 [.bytes bs] f (ok (.bytes bs)) f
  | unwrap2 {f bs} :
      Primitive k r .unwrap2 [ok (.bytes bs)] f (.bytes bs) f
  | unwrap8 {f bs} :
      Primitive k r .unwrap8 [ok (.bytes bs)] f (.bytes bs) f
  | read16 {f bs n} : bs.length = 2 → readNat 2 bs = n →
      Primitive k r .read16 [.bytes bs] f (.num n) f
  | write128 {f n} : n < 2^128 →
      Primitive k r .write128 [.num n] f (.bytes (little 16 n)) f
  | sumSize {f} : Primitive k r .sumSize [] f (.num 16) f
  | pageSize {f} : Primitive k r .pageSize [] f (.num 8) f
  | encode {f p} : p.valid → Primitive k r .encode [.page p] f (.bytes p.encode) f
  | decode {f bs p} : bs.length = 8 → readNumber bs = p →
      Primitive k r .decode [.bytes bs] f (.page p) f

-- A consumed tracker or guard has no additional effect on page bytes.
-- An owner is the only drop that publishes a buffer.
inductive Drop : Data → Frame → Frame → Prop where
  | owner {m q bs} : Drop .owner (opened m q bs) (closed (install m q bs))
  | page {p bs f} : Drop (.input p bs) f f
  | tracker {f} : Drop .ignoreTracker f f
  | guard {f} : Drop .lockGuard f f
  | tree {root kw vw f} : Drop (.fields [.allocator, root, .queue, kw, vw]) f f

end Reloc
