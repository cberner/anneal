-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMemorySpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics
open Spec Dispatch

-- A deferred erase keeps the page number and the bytes obtained
-- through the writable handle until the caller drops the guard.
inductive Source where
  | pinned (p : Page) (image : Bytes)
  | pending (p : Page) (image : Bytes)
  | owned (image : Bytes)
  | shared (image : Bytes)

def Source.image (s : Store) : Source → Option Bytes
  | .pinned _ bs | .owned bs | .shared bs => some bs
  | .pending p _ => s p

def Source.live : Source → Bytes
  | .pinned _ bs | .owned bs | .shared bs | .pending _ bs => bs

-- Check the entire held page, including the bytes outside the value.
def Source.agrees (s : Store) : Source → Bool
  | .pending p bs => s p == some bs
  | _ => true

noncomputable def source (a : Pages) (cm : CallerMemory) : Val → Option Source
  | .adtVal 0 (.tuple [.bytes h]) =>
    if Nat.beq h.length 32 then
      (a.pinned cm h).map (fun v => .pinned v.1 v.2)
    else none
  | .adtVal 1 (.tuple [.bytes h]) =>
    if Nat.beq h.length 48 then
      (a.writable cm h).map (fun v => .pending v.1 v.2)
    else none
  | .adtVal 2 (.tuple [.vec p cap len]) =>
    match ownedValidInMem (entryMemoryWithCaller cm) true
        (.vec (.int .i8 false)) (.vec p cap len) with
    | .ok () => (buffer cm p len.toNat).map Source.owned
    | .error _ => none
  | .adtVal 3 (.tuple [.bytes h]) =>
    if Nat.beq h.length 16 then (a.shared cm h).map Source.shared else none
  | _ => none

-- Only a writable page can carry a deferred RemoveEntry.
def onDrop : Source → Val → Option Data
  | .pending _ _, .adtVal 1 (.tuple [.scalar ⟨.isize, false, i⟩,
      .optionVal none]) =>
    some (.tagged 1 [.word i.toNat, .column none])
  | .pending _ _, .adtVal 1 (.tuple [.scalar ⟨.isize, false, i⟩,
      .optionVal (some (.scalar ⟨.isize, false, w⟩))]) =>
    some (.tagged 1 [.word i.toNat, .column (some w.toNat)])
  | .pending _ _, _ => none
  | _, .adtVal 0 (.tuple []) => some (.tagged 0 [])
  | _, _ => none

structure Loan where
  backing : Source
  offset : Nat
  length : Nat
  release : Data

noncomputable def loan (a : Pages) (cm : CallerMemory) : Val → Option Loan
  | .tuple [page, .scalar ⟨.isize, false, lo⟩, .scalar ⟨.isize, false, n⟩,
      action, .unit] => do
    let src ← source a cm page
    let release ← onDrop src action
    some ⟨src, lo.toNat, n.toNat, release⟩
  | _ => none

def select (lo size : Nat) (bs : Bytes) :=
  if lo + size ≤ bs.length then some ((bs.drop lo).take size) else none

-- Reject an invalid span, unreadable memory or an error result.
noncomputable def readWith (image : Source → Option Bytes) (a : Pages)
    (out : Out) : Option (Option Bytes) :=
  match out.ret with
  | .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) => some none
  | .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) => do
    let g ← loan a out.callerMem raw
    let bs ← image g.backing
    let v ← select g.offset g.length bs
    some (some v)
  | _ => none

-- The ABI interprets pending guards in the private transaction.
noncomputable def value (a : Pages) (s : Store) := readWith (Source.image s) a

-- The caller can read the guard without access to that transaction.
noncomputable def live (a : Pages) := readWith (fun src => some src.live) a

noncomputable def agrees (a : Pages) (s : Store) (out : Out) :=
  match out.ret with
  | .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) =>
    match loan a out.callerMem raw with
    | some g => g.backing.agrees s
    | none => false
  | _ => true

end Update.Machine.Memory
