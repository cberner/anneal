-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditInputSpec
import WriterFields

namespace EditShape
open Trusted.MirAst Trusted.MirSemantics Spec PageInput SharedUse
open LeafRecord (Plain)
open EditMir EditInput

structure Stored (kw vw : Option Nat) (page : Bytes) (bs : List AllocByte) :
    Prop where
  keyFit : fits kw
  valueFit : fits vw
  small : page.length < 2 ^ 63
  length : bs.length = 48
  checked : checkValV2 (record kw vw page) ty_3 = true
  encoded : encodeValV2 profileV2TargetEndian ty_3 (record kw vw page) = .ok bs
  decoded : decodeValV2 profileV2TargetEndian ty_3 bs =
    .ok (some (record kw vw page))
  data : decodeValV2 profileV2TargetEndian
    (.ref .mut (.slice (.int .i8 false))) ((bs.drop 32).take 16) =
      .ok (some (view page))
  lengthClean : tbBytesHaveNoProv
    ((((bs.drop 32).take 16).drop 8).take 8) = true
  key : Plain opt (width kw) ((bs.drop 0).take 16)
  value : Plain opt (width vw) ((bs.drop 16).take 16)

end EditShape
