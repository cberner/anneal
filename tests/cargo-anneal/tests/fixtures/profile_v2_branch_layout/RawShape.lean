-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawInputSpec
import WriterFields

namespace RawShape
open Trusted.MirAst Trusted.MirSemantics Spec PageInput RawInput SharedUse
open LeafRecord (Plain)

def Fields (kind : Kind) (bs : List AllocByte) : Prop :=
  match kind with
  | .branch w n i =>
    fits w ∧ n < 65536 ∧ i ≤ n ∧
    Plain opt (width w) ((bs.drop 0).take 16) ∧
    Plain usize (word n) ((bs.drop 32).take 8) ∧
    Plain usize (word i) ((bs.drop 40).take 8)
  | .mutator => True

structure Stored (kind : Kind) (page : Bytes) (bs : List AllocByte) : Prop where
  small : page.length < 2 ^ 63
  length : bs.length = kind.size
  checked : checkValV2 (kind.record page) kind.ty = true
  encoded : encodeValV2 profileV2TargetEndian kind.ty (kind.record page) = .ok bs
  decoded : decodeValV2 profileV2TargetEndian kind.ty bs =
    .ok (some (kind.record page))
  data : decodeValV2 profileV2TargetEndian
    (.ref .mut (.slice (.int .i8 false))) ((bs.drop kind.offset).take 16) =
      .ok (some (view page))
  lengthClean : tbBytesHaveNoProv
    ((((bs.drop kind.offset).take 16).drop 8).take 8) = true
  fields : Fields kind bs

end RawShape
