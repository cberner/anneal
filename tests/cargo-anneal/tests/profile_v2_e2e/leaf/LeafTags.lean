-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafStart
public import ReadTags

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {m : MemoryState} {aid d extent : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal}

theorem Width.tag (h : Width m aid off 0 w) :
    ∃ bs, readBytes m ⟨aid,off.toNat⟩ 16 3 = .ok bs ∧ PlainWidthTag bs w := h.tag_at

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {aid : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal}

theorem tag_read (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbAccessMem s (some aid) (tbExtractPtrTag? t) off.toNat 8 .read = .ok u ∧
      Stable s u :=
  (accessor_range shared).read (Nat.add_le_add_left (by decide : 8 ≤ 56) _)

theorem tag_read_at {d : Nat} (h : Width s.mem aid off d w)
    (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbAccessMem s (some aid) (tbExtractPtrTag? t) (startByte off d) 8 .read = .ok u ∧
      Stable s u :=
  tag_read_range h (accessor_range shared)

theorem discr_read_at {d : Nat} (h : Width s.mem aid off d w)
    (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbReadMemDiscriminant s aid (startByte off d) (tbExtractPtrTag? t) widthTy (.int .isize true) =
      .ok (disc w, u) ∧ Stable s u :=
  discr_read_range h (accessor_range shared)

theorem discr_read (h : Width s.mem aid off 0 w)
    (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbReadMemDiscriminant s aid off.toNat (tbExtractPtrTag? t) widthTy (.int .isize true) =
      .ok (disc w, u) ∧ Stable s u := discr_read_at h shared

theorem downcast_read_at {d : Nat} {width : Nat} (h : Width s.mem aid off d (some width))
    (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbDowncastOptionTag s aid (startByte off d) (tbExtractPtrTag? t) uint 8 = .ok u ∧
      Stable s u :=
  downcast_read_range h (accessor_range shared)

theorem downcast_read {width : Nat} (h : Width s.mem aid off 0 (some width))
    (shared : Shared s leaf (argument aid off) t) :
    ∃ u, tbDowncastOptionTag s aid off.toNat (tbExtractPtrTag? t) uint 8 = .ok u ∧
      Stable s u := downcast_read_at h shared

end Search
