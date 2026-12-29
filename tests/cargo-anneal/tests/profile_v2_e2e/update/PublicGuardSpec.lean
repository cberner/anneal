-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineResultSpec
import PublicLoanSpec

namespace Update.Machine

-- Check the precise backing, span and drop action on the value that
-- was actually returned. Two distinct rows can have equal bytes.
def Result.Delivers (r : Result) (g : Dispatch.Data) :=
  ∃ raw, r.out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
    r.decode raw = some g

namespace Memory
open Trusted.MirAst Trusted.MirSemantics
open Spec Dispatch TreeFlow

def encode : Option Root → Data
  | none => absent
  | some h => present (header h.page h.checksum.toNat h.count)

def Source.data : Source → Data
  | .pinned p image => .tagged 0 [Point.immutable p image]
  | .pending p _ => .tagged 1 [writable p]
  | .owned image => .tagged 2 [.page image]
  | .shared image => .tagged 3 [.page image]

def Loan.data (g : Loan) :=
  oldGuard g.backing.data g.offset g.length g.release

noncomputable def result (a : Pages) (p : Program) (id : Nat)
    (input : Query) (out : Out) : Result :=
  ⟨out, fun v => (loan a out.callerMem v).map Loan.data,
    (root p id input out.callerMem).map encode⟩

-- A client can inspect the pending work before releasing the loan.
-- The outer option rejects an invalid representation. A successful
-- read yields either no erase or one page, slot and fixed key width.
structure Removal where
  page : Page
  slot : Nat
  width : Option Nat

def Loan.owed (g : Loan) : Option (Option Removal) :=
  match g.backing, g.release with
  | .pending p _, .tagged 1 [.word i, .column w] => some (some ⟨p, i, w⟩)
  | .pending _ _, _ => none
  | _, .tagged 0 [] => some none
  | _, _ => none

noncomputable def owed (a : Pages) (out : Out) : Option (Option Removal) :=
  match out.ret with
  | .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) => some none
  | .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) =>
    (loan a out.callerMem raw).bind Loan.owed
  | _ => none

def due (c : Config) (p : Page) (i : Nat) : Guard.Kind → Option Removal
  | .pending => some ⟨p, i, c.keyWidth⟩
  | _ => none

def Releases (a : Pages) (r : Result) :=
  (r.out.ret = .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) →
    owed a r.out = some none) ∧
  ∀ c p image i v kind, r.Delivers (Guard.payload c p image i v kind) →
    owed a r.out = some (due c p i kind)

end Memory
end Update.Machine
