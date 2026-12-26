-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchInputSpec
import BranchMir

namespace BranchReceiver
open Trusted.MirAst Trusted.MirSemantics BranchMir BranchInput Spec PageInput

/-- The accessor refers to the wrapper, which in turn refers to the page.
The length and count words carry no pointer provenance. -/
structure Fields (page : Bytes) (w : Option Nat) (n : Nat)
    (ws bs : List AllocByte) : Prop where
  wrapperLength : ws.length = 16
  length : bs.length = 32
  wrapperDecoded : decodeValV2 profileV2TargetEndian ty_0 ws =
    .ok (some (.tuple [view page]))
  decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
    .ok (some (record n w))
  data : decodeValV2 profileV2TargetEndian
    (.ref .shared (.slice (.int .i8 false))) ws = .ok (some (view page))
  lengthClean : tbBytesHaveNoProv ((ws.drop 8).take 8) = true
  pageRef : decodeValV2 profileV2TargetEndian (.ref .shared ty_0)
    ((bs.drop 16).take 8) = .ok (some (.ptr wrapper))
  count : decodeValV2 profileV2TargetEndian (.int .isize false)
    ((bs.drop 24).take 8) = .ok (some (word n))
  countClean : tbBytesHaveNoProv ((bs.drop 24).take 8) = true
  key : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
    (width w) = .ok ((bs.drop 0).take 16)

end BranchReceiver
