-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import JournalSpec

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

-- The narrowing sites on the five raw writer paths. The converted
-- Result is moved into unwrap in the next block, before serialization.
structure Site where
  body : Body
  pc : Nat
  slot : Nat
  width : IntWidth
  err : MirTy

def leafCount : Site := ⟨LeafMir.body_0, 2, 20, .i16, LeafMir.ty_1⟩
def keyEnd : Site := ⟨LeafMir.body_1, 35, 94, .i32, LeafMir.ty_1⟩
def valueEnd : Site := ⟨LeafMir.body_1, 68, 158, .i32, LeafMir.ty_1⟩
def branchCount : Site := ⟨RawMir.body_0, 4, 22, .i16, RawMir.ty_1⟩
def branchEnd : Site := ⟨RawMir.body_2, 49, 127, .i32, RawMir.ty_1⟩

namespace Site

def dst (a : Site) := MirTy.int a.width false
def result (a : Site) := a.body.locals[a.slot]?.getD .unit
def convert (a : Site) := CoreCallOp.intTryFrom .isize false a.width false
def extract (a : Site) := CoreCallOp.resultUnwrap a.dst a.err

def Calls (a : Site) :=
  a.body.locals[a.slot+1]? = some (.int .isize false) ∧
  a.body.locals[a.slot]? = some a.result ∧
  a.body.locals[a.slot-1]? = some a.dst ∧
  (a.body.basicBlocks[a.pc]?).map BasicBlock.terminator =
    some (.coreCall a.convert [.move ⟨a.slot+1, []⟩] ⟨a.slot, []⟩
      (some (a.pc+1)) .unreachable) ∧
  ∃ b, a.body.basicBlocks[a.pc+1]? = some b ∧
    b.statements = [.storageDead (a.slot+1)] ∧
    b.terminator = .coreCall a.extract [.move ⟨a.slot, []⟩] ⟨a.slot-1, []⟩
      (some (a.pc+2)) .unreachable

noncomputable def cast (a : Site) (m : MemoryState) (n : Nat) :=
  execCoreCallOpWithMemOutcome m a.convert [(.int .isize false, word n)] a.result

noncomputable def unwrap (a : Site) (m : MemoryState) (v : Val) :=
  execCoreCallOpWithMemOutcome m a.extract [(a.result, v)] a.dst

def Returns (a : Site) (n : Nat) :=
  ∃ m r v m' m'', a.cast m n = .ok r m' ∧ a.unwrap m' r = .ok v m''

def Panics (a : Site) (n : Nat) :=
  ∀ m, ∃ e, a.cast m n = .ok (.adtVal 1 (.tuple [e])) m ∧
    a.unwrap m (.adtVal 1 (.tuple [e])) = .panicked

def Exact (a : Site) (n : Nat) :=
  let v := Val.scalar ⟨a.width, false, BitVec.ofNat 128 n⟩
  ∀ m, a.cast m n = .ok (.adtVal 0 (.tuple [v])) m ∧
    a.unwrap m (.adtVal 0 (.tuple [v])) = .ok v m

def Checks (a : Site) (limit : Nat) :=
  a.Calls ∧ ∀ n, n < 2^64 →
    (a.Returns n ↔ n < limit) ∧
    (n < limit → a.Exact n) ∧
    (limit ≤ n → a.Panics n)

end Site

def Calls : Prop :=
  leafCount.Checks 65536 ∧ keyEnd.Checks 4294967296 ∧ valueEnd.Checks 4294967296 ∧
    branchCount.Checks 65536 ∧ branchEnd.Checks 4294967296

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

-- Visit both variable ends of each append in write order. Reserve
-- the entire key column before the first value, including on a split.
abbrev Check := Site × Nat

def field (width : Option Nat) (a : Site) (n : Nat) : List Check :=
  match width with
  | some _ => []
  | none => [(a, n)]

def entries (c : Config) : Nat → Nat → List Entry → List Check
  | _, _, [] => []
  | k, v, x :: xs =>
    let nextK := k + x.1.length
    let nextV := v + x.2.length
    field c.keyWidth keyEnd nextK ++ (field c.valueWidth valueEnd nextV ++
      entries c nextK nextV xs)

def keys (c : Config) : Nat → List Bytes → List Check
  | _, [] => []
  | k, x :: xs =>
    let next := k + x.length
    field c.keyWidth branchEnd next ++ keys c next xs

noncomputable def leafChecks (c : Config) (xs : List Entry) :=
  let k := keyStart c xs.length
  let v := k + (xs.map Prod.fst).flatten.length
  (leafCount, xs.length) :: entries c k v xs

def branchChecks (c : Config) (ks : List Bytes) :=
  (branchCount, ks.length) ::
    keys c (BranchBuild.dataStart c.keyWidth ks.length) ks

def Pass (ts : List Check) :=
  ∀ x, x ∈ ts → x.1.Returns x.2

def Clean (ts : List Check) :=
  ∀ x, x ∈ ts → x.1.Exact x.2

def Checked (ts : List Check) :=
  Clean ts ∨ ∃ before x after, ts = before ++ x :: after ∧
    Clean before ∧ x.1.Panics x.2

def Result (ts : List Check) (fit : Prop) :=
  (∀ x, x ∈ ts → x.2 < 2^64) ∧ Checked ts ∧
    (Pass ts ↔ fit) ∧ (fit → Clean ts)

def LeafLaw : Prop :=
  ∀ c xs, xs ≠ [] → xs.length < 2^64 → leafSize c xs < 2^64 →
    Result (leafChecks c xs) (xs.length ≤ 65535 ∧ LeafEnds c xs)

def BranchLaw : Prop :=
  ∀ c ks, ks ≠ [] → ks.length < 2^64 → BranchBuild.size c.keyWidth ks < 2^64 →
    Result (branchChecks c ks) (ks.length ≤ 65535 ∧ BranchEnds c ks)

def Law := Calls ∧ LeafLaw ∧ BranchLaw

-- Ordinary pages and singletons use the stored row or separator
-- bounds. The linked writer proofs check the conditional success
-- premise below for oversized batches against the actual calls.
def LeafSuccess (c : Config) (xs : List Entry) :=
  1 < xs.length → c.pageSize < leafSize c xs → Pass (leafChecks c xs)

def BranchSuccess (c : Config) (ks : List Bytes) :=
  1 < ks.length → c.pageSize < BranchBuild.size c.keyWidth ks →
    Pass (branchChecks c ks)

end Narrow
