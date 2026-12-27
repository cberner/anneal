-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import Ids
import ReadClient
import WriterCodeProof
import CommitProof
import FinishProof
import PublicationProof
import WriterClient
import OutcomeProof
import EditCodeProof
import PathCodeProof
import CowClient

namespace Proof
open MVCC

theorem reading : Spec.Reading :=
  ⟨selectors, ReadCode.code, Handles.code, Readers.law, Readers.Untyped.law, Readers.atomic⟩

theorem control : Spec.Control :=
  ⟨WriterCode.law, FinishCode.law, FlushCode.law, CommitCode.law,
    Publication.law, ReturnCode.law⟩

theorem copying : Spec.Copying :=
  ⟨⟨AllocationCode.law, OwnershipCode.law, EditCode.law, PathCode.law,
      MoveCode.law, Subtrees.law⟩,
    Cow.law, Gates.law, Cow.access, Moves.law, Cow.Directory.law, Cow.snapshots,
    Packing.law⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact make_ok.entry.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact raw_ok.entry.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact next_ok.entry.safe
        | succ _ => cases h
  · exact ⟨ids, reading, ⟨control, issues, Writers.law, Cancellation.law, Outcome.law⟩, copying⟩

end Proof
