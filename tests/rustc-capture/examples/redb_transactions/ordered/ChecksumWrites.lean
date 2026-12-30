-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMap
import MemoryOps

namespace MVCC.ChecksumWrites
open PublicMap Reclaim TableBytes TreeStorage
open Spec (Bytes readNat)

-- Dirty branches have a fixed eight-byte prefix. Finalization
-- replaces child checksums in the following 16-byte slots. Treat
-- their contents, including any skipped slots, as arbitrary bytes.
def Slots (old sums : Bytes) :=
  old.head? = some 2 ∧ sums.length = 16 * (readNat 2 (old.drop 2) + 1)

def patch (old sums : Bytes) :=
  old.take 8 ++ sums ++ (old.drop 8).drop sums.length

def Result (s : Store) (p : Nat) (old sums : Bytes) :=
  Pages.put s p (some (decode (patch old sums)))

-- Each replacement is a write to a private page. The ledger and
-- page tracker stay unchanged. No checksum value is assumed correct.
inductive Run (f : File) (h : Work) (x : MemoryOps.State) : Work → Prop where
  | nil : Run f h x h
  | step {i} (prior : Run f h x i) (p : Nat) (old sums : Bytes)
      (current : (i.disk.arena.store p).map encode = some old)
      (slots : Slots old sums)
      (edit : MemoryOps.allowed x p .replaceOnly true = some .edit)
      (size : Pages.capacity f.size p = (decode (patch old sums)).length) :
    Run f h x (i.write p (decode (patch old sums)))

def Law := ∀ f h x j, Run f h x j →
  MemoryOps.Run (api f).config h x j x ∧
  ∀ root n v, Holds f.format h.disk.arena.store root n v →
    Holds f.format j.disk.arena.store root n v

end MVCC.ChecksumWrites
