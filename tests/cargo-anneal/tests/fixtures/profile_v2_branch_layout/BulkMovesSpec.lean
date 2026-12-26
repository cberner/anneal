-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkRouteSpec

namespace EraseRoute.Bulk
open Spec Dispatch LeafErase

-- Use the same holes and cursor updates as the byte sweep. Both locals
-- are passed by mutable reference at every invocation. The page handle
-- stays constant, while EraseTrace.Runs threads the bytes through them.
def moves (page : Bytes) (limit src dst : Nat) :
    List Span → List Dispatch.Event
  | [] => [.cursors 18 page src dst (.word limit) src (dst + (limit - src))]
  | h :: hs =>
    .cursors 17 page src dst (span h) h.stop (dst + (h.start - src)) ::
      moves page limit h.stop (dst + (h.start - src)) hs

namespace Args

def kw (a : Args) := stride a.c.keyWidth
def vw (a : Args) := stride a.c.valueWidth
def vt (a : Args) := valueTable a.c a.n

def saved (a : Args) :=
  [(1, a.m), (85, Data.word (a.n - a.ds.length))]

abbrev Reach (a : Args) := Before EraseMir.body_13 98 2 a.saved

def Sweep (a : Args) (pc : Nat) (s : Regs) (src dst : Nat) (hs : List Span) :=
  a.Reach pc s (moves a.page a.limit src dst hs)

def Removing (a : Args) :=
  a.Reach 0 (init [a.m, a.record])
    (a.shift :: moves a.page a.limit 4 4 (holes false a.c a.n a.ds))

end Args
end EraseRoute.Bulk
