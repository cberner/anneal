-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Slots
import Protocol
import PublishMir

namespace MVCC

inductive Durability where
  | immediate
  | deferred

-- In both modes the complete new version replaces the secondary.
-- Only a durable commit advances the local durable fallback. Model
-- the local header, with no inference about torn disk writes on error.
def publish {Map} (h : Header Map) (v : Version Map) (mode : Durability) :
    Header Map :=
  let slots := fun i => if i = h.primary then h.slots i else v
  match mode with
  | .immediate => ⟨slots, !h.primary, false⟩
  | .deferred => ⟨slots, h.primary, true⟩

namespace Publication
open Flow

def other : Value := .op "BitXor" [member 1 0, .lit 1]
def dest : Value := .index (member 1 9) other

def SlotWrites :=
  trace PublishMir.stage [] = some
    [.check (.op "Lt" [other, .name "2_usize"]) true,
     .store (.field dest 3) (.input 2), .store (.field dest 1) (.input 3),
     .store (.field dest 2) (.input 4), .store (.field dest 4) nothing,
     .returned unit] ∧
  trace PublishMir.swap [] = some [.store (member 1 0) other, .returned unit]

def beforeIO : List Event :=
  [.call 0 "tree_store::page_store::page_manager::TransactionalMemory::debug_assert_no_dirty_pages"
     [.input 1],
   deref 1 (member 1 1),
   .call 2 "tree_store::page_store::cached_file::PagedCachedFile::check_io_errors"
     [.result 1], tried 3 2]

def stage (i : Nat) (receiver : Value) : Event :=
  .call i "tree_store::page_store::header::DatabaseHeader::write_secondary_slot"
    [receiver, .input 4, .input 2, .input 3]

def pending : List Event :=
  beforeIO ++ [arm 3 0, locked 23 (member 1 0), unwrap 9 23,
    derefMut 10 (.result 9),
    .call 11 "tree_store::page_store::page_manager::UnpersistedState::extend"
      [.result 10, .input 5], .drop (.result 9), deref 13 (member 1 1),
    .call 14 "tree_store::page_store::cached_file::PagedCachedFile::write_barrier"
      [.result 13],
    locked 15 (member 1 2), unwrap 16 15, derefMut 17 (.result 16),
    stage 18 (field 17 0), derefMut 19 (.result 16),
    .store (field 19 2) (.lit 1), .drop (.result 16), returnedUnit]

def Pending :=
  trace PublishMir.barrier [0] = some pending ∧
  trace PublishMir.barrier [1] = some (beforeIO ++
    [arm 3 1, errorExit 7 3, .drop (.input 5), .returned (.result 7)])

def hold (i : Nat) : Event :=
  .call i "tree_store::page_store::page_manager::TransactionalMemory::header_hold"
    [.input 1, .input 7]

def disk (i k : Nat) : Event :=
  .call i "tree_store::page_store::page_manager::TransactionalMemory::write_header"
    [.input 1, .result 26, .result k]

def flush (i k : Nat) : Event :=
  .call i "tree_store::page_store::cached_file::PagedCachedFile::flush" [.result k]

def secondary (i : Nat) (receiver : Value) : Event :=
  .call i "tree_store::page_store::header::DatabaseHeader::secondary_slot"
    [receiver]

def start :=
  beforeIO ++ [arm 3 0, locked 132 (member 1 2), unwrap 9 132]

def prepare : List Event :=
  [deref 25 (.result 9), cloned 26 (field 25 0), drop 27 (.result 9),
   .call 28 "tree_store::page_store::header::DatabaseHeader::primary_slot"
     [.result 26],
   .call 29 "core::cmp::PartialOrd::gt" [.input 4, field 28 3],
   .branch (.result 29) 1, secondary 31 (.result 26), stage 34 (.result 26),
   hold 35, tried 36 35, arm 36 0, deref 134 (payload 36),
   disk 41 134, tried 42 41, arm 42 0, .drop (payload 36)]

def phase (two : Bool) : List Event :=
  if two then [.branch (.input 5) 1, deref 48 (member 1 1), flush 49 48,
                tried 50 49, arm 50 0]
  else [.branch (.input 5) 0]

def swap : List Event :=
  [.call 56 "tree_store::page_store::header::DatabaseHeader::swap_primary_slot"
     [.result 26],
   .store (field 26 2) (.input 5),
   .call 57 "db::ConcurrencyMode::is_multi_process_writable" [member 1 4],
   .store (field 26 3) (.result 57),
   hold 58, tried 59 58, arm 59 0, deref 137 (payload 59),
   disk 64 137, tried 65 64, arm 65 0, .drop (payload 59),
   deref 70 (member 1 1), flush 71 70, tried 72 71]

-- The disk writes used a clone. These are the first stores to the
-- *shared* header and flag. They occur together under the memory lock.
def activate : List Event :=
  let check := pair (field 116 3) (field 31 3)
  [locked 108 (member 1 0), unwrap 109 108, derefMut 110 (.result 109),
   .call 111 "tree_store::page_store::page_manager::UnpersistedState::clear"
     [.result 110],
   .drop (.result 109), locked 113 (member 1 2), unwrap 114 113,
   deref 115 (.result 114), secondary 116 (field 115 0),
   .call 117 "core::cmp::PartialEq::eq" [.field check 0, .field check 1],
   .branch (.result 117) 1, derefMut 119 (.result 114),
   .store (field 119 0) (.result 26), derefMut 121 (.result 114),
   .store (field 121 2) (.lit 0), drop 122 (.result 114), returnedUnit]

def policy (shrink : Option Bool) : List Event :=
  match shrink with
  | none => [.branch (.tag (.input 6)) 2, .branch (.lit 1) 1]
  | some force =>
    let n := Slots.bit force
    [.branch (.tag (.input 6)) n, .branch (.lit 0) 0, derefMut 14 (.result 9),
     .branch (.tag (.input 6)) n,
     .call 18 "tree_store::page_store::page_manager::TransactionalMemory::try_shrink"
       [.result 14, .lit n], tried 19 18, arm 19 0]

def resize : List Event :=
  [deref 98 (member 1 1),
   .call 99 "tree_store::page_store::header::DatabaseHeader::layout" [.result 26],
   .call 100 "tree_store::page_store::layout::DatabaseLayout::len" [.result 99],
   .call 101 "tree_store::page_store::cached_file::PagedCachedFile::resize"
     [.result 98, .result 100], tried 102 101]

def choices (shrink : Option Bool) (two shrunk : Bool) : List Nat :=
  let head := match shrink with
    | none => [0, 2, 1]
    | some force => [0, Slots.bit force, 0, Slots.bit force, 0]
  head ++ [1, 0, 0] ++ (if two then [1, 0] else [0]) ++
    [0, 0, 0, 0] ++ (if shrunk then [1, 0] else [0])

def ready (shrink : Option Bool) (two shrunk : Bool) : List Event :=
  let test := if shrink.isSome then payload 19 else .lit 0
  start ++ policy shrink ++ prepare ++ phase two ++ swap ++
    [arm 72 0, .branch (.result 57) 0, .branch test (Slots.bit shrunk)] ++
    (if shrunk then resize ++ [arm 102 0] else [])

-- Check the entire prefix through the last fallible operation for
-- every policy, the common tail with the unchanged lock and clone
-- origins, and the combined update for every path.
def watch := [34, 56, 71]

def staged := [stage 34 (.result 26)]

def rotated := staged ++
  [.call 56 "tree_store::page_store::header::DatabaseHeader::swap_primary_slot"
     [.result 26], .store (field 26 2) (.input 5),
   .store (field 26 3) (.result 57)]

def installed := rotated ++
  [flush 71 70, .store (field 119 0) (.result 26),
   .store (field 121 2) (.lit 0), returnedUnit]

def durableEvents (shrink : Option Bool) (two shrunk : Bool) :=
  events PublishMir.publish (choices shrink two shrunk ++ [1]) watch

def Immediate :=
  trace PublishMir.publish (choices none false false ++ [1]) =
    some (ready none false false ++ activate) ∧
  ∀ shrink two shrunk, (shrunk = true → Option.isSome shrink = true) →
    slice PublishMir.publish 0 108 (choices shrink two shrunk) =
      some (ready shrink two shrunk ++ [.stopped 108]) ∧
    durableEvents shrink two shrunk = some installed

def Footprint :=
  stores PublishMir.barrier = [20] ∧ stores PublishMir.publish =
    [57, 58, 77, 121, 122] ∧
  sites PublishMir.barrier PublishMir.stage.path = [18] ∧
  sites PublishMir.publish PublishMir.stage.path = [34] ∧
  sites PublishMir.publish PublishMir.swap.path = [56]

-- A representative full path to each error exit. Failing the first
-- flush itself requires a two-phase request. For all later failures,
-- follow the effective policy, including quick repair's forced flush.
-- The final flush and even resize can fail after a disk header write.
-- None of these paths installs the copy in this process.
inductive Error where
  | check | shrink | hold1 | disk1 | flush1 | hold2 | disk2 | flush2 | resize

def phasePath (two : Bool) := if two then [1, 0] else [0]

def failurePath (two : Bool) : Error → List Nat
  | .check => [1]
  | .shrink => [0, 0, 0, 0, 1, 1]
  | .hold1 => [0, 2, 1, 1, 1, 0]
  | .disk1 => [0, 2, 1, 1, 0, 1, 0]
  | .flush1 => [0, 2, 1, 1, 0, 0, 1, 1, 0]
  | .hold2 => [0, 2, 1, 1, 0, 0] ++ phasePath two ++ [1, 0]
  | .disk2 => [0, 2, 1, 1, 0, 0] ++ phasePath two ++ [0, 1, 0]
  | .flush2 => [0, 2, 1, 1, 0, 0] ++ phasePath two ++ [0, 0, 1, 0]
  | .resize => [0, 0, 0, 0, 0, 1, 0, 0] ++ phasePath two ++ [0, 0, 0, 0, 1, 1, 0]

def rejects (branch call ret : Nat) (flags : List Event) :=
  [tried branch call, arm branch 1, errorExit ret branch] ++
    flags ++ [.returned (.result ret)]

def permits (branch call : Nat) := [tried branch call, arm branch 0]

def toHold (policy : List Event) :=
  permits 3 2 ++ policy ++ [.branch (.result 29) 1] ++ staged

def noShrink := [Event.branch (.tag (.input 6)) 2, .branch (.lit 1) 1]
def tryShrink := [Event.branch (.tag (.input 6)) 0, .branch (.lit 0) 0,
  .branch (.tag (.input 6)) 0]
def onDisk := permits 36 35 ++ permits 42 41
def switchCopy (two : Bool) := phase two ++ rotated.drop 1
def toSwap (two : Bool) := toHold noShrink ++ onDisk ++ switchCopy two
def toFlush := permits 59 58 ++ permits 65 64 ++ [flush 71 70]
def cleanup := [Event.branch (.lit 0) 0]

def rejected (two : Bool) : Error → List Event
  | .check => rejects 3 2 7 []
  | .shrink => permits 3 2 ++ tryShrink ++ rejects 19 18 22 [.branch (.lit 1) 1]
  | .hold1 => toHold noShrink ++ rejects 36 35 39 cleanup
  | .disk1 => toHold noShrink ++ permits 36 35 ++ rejects 42 41 45 cleanup
  | .flush1 => toHold noShrink ++ onDisk ++
      [.branch (.input 5) 1, deref 48 (member 1 1), flush 49 48] ++
      rejects 50 49 53 cleanup
  | .hold2 => toSwap two ++ rejects 59 58 62 cleanup
  | .disk2 => toSwap two ++ permits 59 58 ++ rejects 65 64 68 cleanup
  | .flush2 => toSwap two ++ toFlush ++ rejects 72 71 75 cleanup
  | .resize =>
    toHold (tryShrink ++ permits 19 18) ++ onDisk ++ switchCopy two ++ toFlush ++
    permits 72 71 ++ [.branch (.result 57) 0, .branch (payload 19) 1] ++
      rejects 102 101 105 cleanup

def failedEvents (e : Error) (two : Bool) :=
  (trace PublishMir.publish (failurePath two e)).map (List.filter (control (48 :: 49 :: watch)))

def Errors := ∀ e two, failedEvents e two = some (rejected two e) ∧
  (failedEvents e two).bind reply = some true

variable {Map : Type}

-- Interpret the stores of write_secondary_slot. The map is ghost
-- state carried by its root. SlotWrites checks the xor index, bound
-- and every destination, including the reset of corrupt_bytes.
def writePart (v old : Version Map) : Event → Version Map
  | .store (.field _ 3) (.input 2) =>
    { old with user := { old.user with id := v.user.id } }
  | .store (.field _ 1) (.input 3) =>
    { old with user := { v.user with id := old.user.id } }
  | .store (.field _ 2) (.input 4) => { old with system := v.system }
  | _ => old

def overwrite (v : Version Map) (h : Header Map) :=
  { h with slots := fun i => if i = h.primary then h.slots i else v }

-- Model the two aliases separately. The checked call arguments below
-- name (transaction_id, data_root, system_root) in their MIR order.
-- A swap rotates only the copy. Installing the copy and clearing the
-- pending flag are distinct stores in the same critical section.
structure Buffers (Map : Type) where
  localState : Header Map
  copy : Header Map

def applyEvent (v : Version Map) (s : Buffers Map) : Event → Buffers Map
  | .call 18 _ [.field (.result 17) 0, .input 4, .input 2, .input 3] =>
    { s with localState := overwrite v s.localState }
  | .call 34 _ [.result 26, .input 4, .input 2, .input 3] =>
    { s with copy := overwrite v s.copy }
  | .call 56 _ [.result 26] =>
    { s with copy := { s.copy with primary := !s.copy.primary } }
  | .store (.field (.result 119) 0) (.result 26) =>
    { s with localState := { s.copy with pending := s.localState.pending } }
  | .store (.field (.result 121) 2) (.lit 0) =>
    { s with localState := { s.localState with pending := false } }
  | .store (.field (.result 19) 2) (.lit 1) =>
    { s with localState := { s.localState with pending := true } }
  | _ => s

def execute (h : Header Map) (v : Version Map)
    (path : Option (List Event)) : Option (Header Map) :=
  (trace PublishMir.stage []).bind fun writes =>
    let stored := writes.foldl (writePart v) (h.slots (!h.primary))
    path.map fun log => (log.foldl (applyEvent stored) ⟨h, h⟩).localState

def Effects :=
  ∀ (Map : Type) (h : Header Map) (v : Version Map),
    execute h v (trace PublishMir.barrier [0]) = some (publish h v .deferred) ∧
    execute h v (trace PublishMir.barrier [1]) = some h ∧
    (∀ e two, execute h v (failedEvents e two) = some h) ∧
    ∀ shrink two shrunk, (shrunk = true → Option.isSome shrink = true) →
      execute h v (durableEvents shrink two shrunk) =
        some (publish h v .immediate)

def Visibility :=
  ∀ (Map : Type) (h : Header Map) (v : Version Map) (m : Durability),
    let next := publish h v m
    latest next = v ∧ load next = some v ∧
    next.slots h.primary = durable h ∧ next.slots (!h.primary) = v ∧
    match m with
    | .immediate => next.primary = !h.primary ∧ next.pending = false ∧
        durable next = v
    | .deferred => next.primary = h.primary ∧ next.pending = true ∧
        durable next = durable h

def Law :=
  SlotWrites ∧ Footprint ∧ Pending ∧ Immediate ∧ Errors ∧ Effects ∧ Visibility

end Publication
end MVCC
