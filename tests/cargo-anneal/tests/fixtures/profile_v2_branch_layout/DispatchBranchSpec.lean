-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchLeafSpec
import BranchBuildSpec

namespace Dispatch
open Spec BuildMir BranchBuild

def number (p : Page) := Data.fields [.word p.region, .word p.index, .word p.order]

def child (p : Page) (s : BitVec 128) :=
  Data.fields [number p, .word s.toNat]

def children (sums : Checksums) (i : Nat) : List Page → List Data
  | [] => []
  | p :: ps => child p (sums i) :: children sums (i + 1) ps

structure BranchArgs where
  w : Option Nat
  ps : List Page
  ks : List Bytes
  sums : Checksums

namespace BranchArgs

def nodes (a : BranchArgs) := children a.sums 0 a.ps

def keys (a : BranchArgs) := a.ks.map Data.bytes

-- Out-of-range lookups cannot produce events. The proof must establish
-- an in-range vector index for every use of these two functions.
def pointer (a : BranchArgs) (i : Nat) : Data :=
  match a.ps[i]? with
  | none => unit
  | some p => number p

def key (a : BranchArgs) (i : Nat) : Data :=
  match a.ks[i]? with
  | none => unit
  | some k => .bytes k

noncomputable def input (a : BranchArgs) :=
  Data.fields [.vector a.nodes, .vector a.keys, .word a.ks.flatten.length,
    width a.w, allocator, tracker]

def first (a : BranchArgs) (ticket skip : Nat) :=
  Event.call 11 [writer ticket, a.pointer skip, .word (a.sums skip).toNat] unit

def nth (a : BranchArgs) (ticket i j : Nat) :=
  Event.call 13 [writer ticket, a.key i, a.pointer (i + 1),
    .word (a.sums (i + 1)).toNat, .word j] unit

-- i indexes the original keys, j indexes the output branch. The right
-- half restarts at j = 0 after skipping the separator.
def writes (a : BranchArgs) (ticket i j : Nat) : Nat → List Event
  | 0 => [.call 12 [writer ticket] unit]
  | n + 1 => a.nth ticket i j :: a.writes ticket (i + 1) (j + 1) n

def build (a : BranchArgs) (ticket skip n bytes : Nat) :=
  let size := branchSize n bytes a.w.isSome
  Event.call 9 [.word n, .word bytes, width a.w] (.word size) ::
    allocate ticket size :: borrow ticket ::
    .call 10 [window ticket, .word n, width a.w] (writer ticket) ::
    a.first ticket skip :: a.writes ticket skip 0 n

def Single (a : BranchArgs) :=
  Trace body_1 [a.input] (a.build 0 0 a.ks.length a.ks.flatten.length)
    (ok (grant 0))

def Split (a : BranchArgs) :=
  let i := Nat.div a.ks.length 2
  let left := a.ks.take i
  let right := a.ks.drop (i + 1)
  Trace body_2 [a.input]
    (.sum 14 (left.map Data.bytes) left.flatten.length ::
      (a.build 0 0 left.length left.flatten.length ++
        a.build 1 (i + 1) right.length right.flatten.length))
    (ok (.fields [grant 0, a.key i, grant 1])) ∧
  ∀ k, k ∈ left → Trace body_14 [.fields [], .bytes k] [] (.word k.length)

end BranchArgs
end Dispatch
