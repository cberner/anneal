-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostDevice

namespace MVCC.PostDevice
open MirEvidenceCommitMir

def check (b a) :=
  (TagRun.drive (device (answers a)) body_epilogue 104 (some 0) (initial b) []).map
    fun r => observe r.1 r.2

def Pass (b a) := check b a = some (expected b a)

theorem partialEmpty (b) : Pass b (.extract false) := by
  cases b <;> rfl

theorem partialSome (b) : Pass b (.extract true) := by
  cases b <;> rfl

theorem noWork (b) : Pass b .empty := by
  cases b <;> rfl

theorem flush (b) : Pass b (.attempt .flush) := by
  cases b <;> rfl

theorem store (b) : Pass b (.attempt .store) := by
  cases b <;> rfl

theorem checksum (b) : Pass b (.attempt .checksum) := by
  cases b <;> rfl

theorem memory (b) : Pass b (.attempt .barrier) := by
  cases b <;> rfl

theorem saved (b) : Pass b (.attempt (.registered false)) := by
  cases b <;> rfl

theorem late (b) : Pass b (.attempt (.registered true)) := by
  cases b <;> rfl

end MVCC.PostDevice
