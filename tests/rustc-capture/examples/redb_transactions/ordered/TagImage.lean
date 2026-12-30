-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImage
import TagRun

namespace MVCC.TagImage
open TagRun TypedCalls DeviceImage

-- Decode a returning controller directly. Keep the machine and the
-- decoding function fixed when comparing possible service replies.
structure Invocation (M : Type) where
  input : TypedPath.Input M
  view : View M State

variable {M : Type}

def Accepts (i : Invocation M) (c : Case) :=
  Starts c.body (device c.request) (start c.request) i.input i.view

def Invocation.output (i : Invocation M) := report (i.view.read i.input.after)

structure Bound (i : Invocation M) (c : Case) (t : Call) : Prop where
  checked : TypedPath.Checked c.body c.projection i.input t
  seen : c.Seen t
  decisions : ControllerPath.decisions i.input.blocks = c.path
  output : i.output = c.expected
  image : Image c.body (device c.request) (start c.request) i.input i.view

abbrev Memory := ReplayDevice.Tracked State

-- A case supplies the primitive replies, not the actual path. Its
-- check is bounded only when constructing a witness. The refinement
-- applies to all admitted returns with the given local interpretation.
def Law :=
  (∀ c : Case, c.passes → ∃ i : Invocation Memory, Accepts i c) ∧
  ∀ (c : Case) name, MirView.Matches c.body name c.projection → c.Proven →
    ∀ (M : Type) (i : Invocation M), Accepts i c →
      (∃ t, Bound i c t) ∧ (∀ t, c.Seen t → Bound i c t) ∧
      ∀ ws y, ControllerPath.Run c.body i.input.machine (some 0) i.input.before ws y →
        ControllerPath.decisions ws = c.path ∧ report (i.view.read y) = c.expected

end MVCC.TagImage
