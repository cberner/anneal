-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChecksumWrites
import ReaderEvents
import Exit

namespace MVCC.FinalRoots
open PublicMap TreeStorage TableBytes

def finish (r : Root) (sum : BitVec 128) : Root :=
  r.map fun b => { b with checksum := sum.toNat }

-- Normal tables store the same row count in their definition and
-- their BtreeHeader. The no-root marker still takes a full slot.
def descriptor (r : Root) (sum : BitVec 128) : Blob :=
  decode (match r with
    | none => TableBytes.empty
    | some b => live b.count (atPage b.page) sum.toNat b.count)

def Law :=
  ∀ (f : File) s r n v, Holds f.format s r n v → ∀ sum,
    Isolation.stamp r = Isolation.stamp (finish r sum) ∧
    Holds f.format s (finish r sum) n v ∧
    read (encode (descriptor r sum)) = some (finish r sum) ∧
    (api f).resolve s (finish r sum) = (api f).resolve s r

end MVCC.FinalRoots
