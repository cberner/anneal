-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotMir
import Init.Data.List.Basic
import Init.NotationExtra

namespace MVCC

-- A single open ExclusiveWriter database in one thread. No external
-- writers, multi-process reads, crash, restart or concurrent access.
-- The memory, tracker and allocator are stable handles on this database.
-- Mutex critical sections run as indivisible operations, with no re-entry.
-- Counters fit u64 and file offsets fit usize. The ID proof separately
-- checks the overflow behavior of TransactionId::next.
structure TreeRoot where
  page : Nat
  checksum : Nat
  count : Nat

abbrev Root := Option TreeRoot

-- Map is ghost state. It can describe the directory and all typed tables
-- or the projection to a fixed table. It must be supplied by the M3 model
-- of this id and user root, never by reopening the most recent version.
structure Snapshot (Map : Type) where
  id : Nat
  root : Root
  data : Map

structure Version (Map : Type) where
  user : Snapshot Map
  system : Root

structure Header (Map : Type) where
  slots : Bool → Version Map
  primary : Bool
  pending : Bool

variable {Map : Type}

def initial (empty : Map) : Header Map :=
  ⟨fun _ => ⟨⟨0, none, empty⟩, none⟩, false, false⟩

def durable (h : Header Map) := h.slots h.primary

def latest (h : Header Map) :=
  h.slots (if h.pending then !h.primary else h.primary)

namespace Slots
open Trusted.MirAst

-- Project the native MIR onto slot addresses. Interpret the local flag
-- in InMemoryState separately from primary_unflushed in DatabaseHeader.
-- Every selector starts with a valid shared receiver, a primary index
-- in {0,1} and two readable slots. The interpretation erases the Rust
-- layout and loan effects, retaining the field paths, index arithmetic,
-- bounds checks, direct calls and returned reference.
structure Flags where
  primary : Bool
  pending : Bool
  unflushed : Bool

inductive Item where
  | state
  | header
  | array
  | slot (index : Nat)
  | scalar (n : Nat)

abbrev Frame := Nat → Option Item

def set (f : Frame) (i : Nat) (x : Option Item) : Frame :=
  fun j => if j = i then x else f j

def start (x : Item) : Frame := set (fun _ => none) 1 (some x)

def bit (b : Bool) := if b then 1 else 0

def project (s : Flags) (f : Frame) : Item → List ProjectionElem → Option Item
  | v, [] => some v
  | v, .deref :: rest => project s f v rest
  | .state, .field 0 _ :: rest => project s f .header rest
  | .state, [.field 2 .bool] => some (.scalar (bit s.pending))
  | .header, [.field 3 .bool] => some (.scalar (bit s.unflushed))
  | .header, [.field 0 (.int .isize false)] =>
    some (.scalar (bit s.primary))
  | .header, .field 9 (.array _ 2) :: rest => project s f .array rest
  | .array, [.index i] =>
    match f i with
    | some (.scalar n) => if n < 2 then some (.slot n) else none
    | _ => none
  | _, _ => none

def read (s : Flags) (f : Frame) (p : Place) : Option Item :=
  (f p.localId).bind fun v => project s f v p.projection

def operand (s : Flags) (f : Frame) : Operand → Option Item
  | .copy p | .move p => read s f p
  | .constant ⟨.int .isize false, .scalar n⟩ => some (.scalar n.toNat)
  | _ => none

def rhs (s : Flags) (f : Frame) : Rvalue → Option Item
  | .use a => operand s f a
  | .ref .shared p => read s f p
  | .binaryOp op x y =>
    match operand s f x, operand s f y with
    | some (.scalar a), some (.scalar b) =>
      match op with
      | .bitXor => some (.scalar (Nat.xor a b))
      | .lt => some (.scalar (if a < b then 1 else 0))
      | _ => none
    | _, _ => none
  | _ => none

def steps (s : Flags) (f : Frame) : List StatementKind → Option Frame
  | [] => some f
  | .storageLive i :: rest | .storageDead i :: rest =>
    steps s (set f i none) rest
  | .assign ⟨i, []⟩ x :: rest =>
    (rhs s f x).bind fun v => steps s (set f i (some v)) rest
  | _ => none

def target (n fallback : Nat) : List (BitVec 128 × Nat) → Nat
  | [] => fallback
  | (arm, t) :: rest =>
    if arm.toNat = n then t else target n fallback rest

def run (p : Program) (s : Flags) : Nat → Nat → Nat → Frame → Option Item
  | 0, _, _, _ => none
  | fuel + 1, id, pc, f =>
    p.bodies[id]?.bind fun body =>
    body.basicBlocks[pc]?.bind fun block =>
    (steps s f block.statements).bind fun e =>
    match block.terminator with
    | .return_ => e 0
    | .goto t => run p s fuel id t e
    | .switchInt x arms =>
      match operand s e x with
      | some (.scalar n) =>
        run p s fuel id (target n arms.otherwise arms.branches) e
      | _ => none
    | .call callee [x] ⟨i, []⟩ (some t) .unreachable =>
      (operand s e x).bind fun v =>
      (run p s fuel callee 0 (start v)).bind fun out =>
      run p s fuel id t (set e i (some out))
    | .assert x true .boundsCheck t .unreachable =>
      match operand s e x with
      | some (.scalar 1) => run p s fuel id t e
      | _ => none
    | _ => none

def execute (p : Program) (s : Flags) (memory : Bool) : Option Bool :=
  let id := if memory then 1 else 0
  let arg := if memory then Item.state else Item.header
  match run p s 6 id 0 (start arg) with
  | some (.slot 0) => some false
  | some (.slot 1) => some true
  | _ => none

def named (p : Program) (i : Nat) (name : String) :=
  ∃ b, p.bodies[i]? = some b ∧ b.identity = name ∧
    b.argumentCount = 1 ∧ b.isExternal = false

def Law (p : Program) :=
  named p 0 "rust-path-v1::tree_store::page_store::header::DatabaseHeader::published_slot" ∧
  named p 1 "rust-path-v1::tree_store::page_store::page_manager::InMemoryState::latest_slot" ∧
  named p 2 "rust-path-v1::tree_store::page_store::header::DatabaseHeader::secondary_slot" ∧
  named p 3 "rust-path-v1::tree_store::page_store::header::DatabaseHeader::primary_slot" ∧
  ∀ s, execute p s true = some (if s.pending then !s.primary else s.primary) ∧
    execute p s false = some (if s.unflushed then !s.primary else s.primary)

end Slots

def load (h : Header Map) : Option (Version Map) :=
  (Slots.execute SlotMir.program ⟨h.primary, h.pending, false⟩ true).map h.slots

end MVCC
