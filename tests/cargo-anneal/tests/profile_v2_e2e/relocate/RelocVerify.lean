-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Proof
import RelocResult
import RelocProgram
import RelocDecode
import RelocReject

namespace RelocVerify
open Reloc

-- Extend the layout proof with both native programs and the value
-- projection of their relocation paths. Three allocator methods are
-- services in the native programs. Their additional projected code
-- connects these calls to the page and transaction contracts.
theorem verify : Expected.claim := by
  obtain ⟨scope, ptr, profile, bodies, entry, unique, safety, layout⟩ :=
    Proof.verify
  exact ⟨scope, ptr, profile, bodies, entry, unique, safety, layout,
    ⟨rfl, rfl, rfl, rfl⟩, NativeView.both,
    ⟨rfl, rfl, rfl⟩, pageCalls (Proof.as_spec Proof.page_number rfl) PageCodec.codec,
    empty, law, Decode.captured empty law⟩

end RelocVerify
