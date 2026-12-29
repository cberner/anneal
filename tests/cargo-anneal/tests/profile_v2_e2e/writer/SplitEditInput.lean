-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitTree
import SlotStep
import FirstInsertStorage

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec TreeFlow TreeEdit PageLog Update Update.Machine
open Hit (c row)
open WriterPage (page)
open EmptyEdit (ptr)

-- Three fixed-width pairs take 52 bytes. The new key sorts before
-- the last one, excluding the rightmost-append shortcut. Four pairs
-- require 68 bytes and cannot occupy the original 64-byte leaf.
def old := [row 0 8, row 1 9, row 3 11]
def key := little 8 2
def value := little 8 10
def pairs := [row 0 8, row 1 9, row 2 10, row 3 11]
def tree : View := ⟨page, [], old⟩
def dir := Hit.directory old
def original : List Nat :=
  [1, 0, 3, 0] ++ [0, 1, 3, 8, 9, 11].flatMap Hit.word ++ List.replicate 12 0
def image := original.map (BitVec.ofNat 8)
def store : Store := put (fun _ => none) page (some image)

def target (n : Nat) : Page := ⟨0, n, 0⟩
def grant (i : Nat) : Rebuild.Grant := ⟨target (2 + i), List.replicate 64 0⟩
def feed : Feed.Supply := ⟨fun _ => true, fun i _ => grant i⟩

noncomputable def engine := SlotScan.run 7

-- Reserve three disjoint 64-byte buffers for two leaves and the
-- new branch. They start out empty and differ from the live page.
noncomputable def input : Query :=
  let q := EmptyEdit.call WriteSeq.body_7 true Hit.original 2
  let v := EmptyEdit.encode (.int .i64 false) (WriterPage.raw .i64 10)
  let bytes := original.map (fun x => AllocByte.init (UInt8.ofNat x) none)
  let zero := List.replicate 64 (AllocByte.init 0 none)
  ⟨q.args ++ [.ptr (ptr 12)],
    ⟨q.callerMem.allocations ++ [⟨12, 3, .shared, v, true⟩, ⟨13, 0, .mut, [.init 0 none], true⟩,
      ⟨14, 3, .mut, bytes, true⟩,
      ⟨15, 3, .mut, zero, true⟩, ⟨16, 3, .mut, zero, true⟩, ⟨17, 3, .mut, zero, true⟩]⟩⟩

end SplitEdit
