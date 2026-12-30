-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinalRoots

namespace MVCC.FinalRoots.Client
open PublicMap TableBytes

-- A present but cleared table is still reopenable after close.
theorem cleared (law : Law) (f : File) (s : Store) (sum : BitVec 128) :
    read (encode (descriptor none sum)) = some none :=
  (law f s none 0 none ⟨trivial, rfl⟩ sum).2.2.1

end MVCC.FinalRoots.Client
