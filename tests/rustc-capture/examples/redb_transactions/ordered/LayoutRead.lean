-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionBuild

namespace MVCC.LayoutRead
open FileGrowth LayoutOps DeviceCall LayoutMath MirEvidenceExtendMir

def template (f : Format) (x : Layout) :=
  request body_full ExtendMir.full .small (start (.layout f x)) [] (.row (full f))

-- In the read projection a zero page count encodes None. The
-- physical region count and region selector still test the tag,
-- disallowing a zero-sized trailing region.
def tail (f : Format) (x : Layout) :=
  request body_trailing ExtendMir.trailing .small (start (.layout f x)) []
    (.tail (part f x.tail))

def number (f : Format) (x : Layout) :=
  request body_count ExtendMir.count .small (start (.layout f x)) [] (.number x.full)

def bytes (f : Format) (x : Layout) :=
  request body_bytes ExtendMir.bytes .small (start (.layout f x)) []
    (.number (GrowMath.current f x))

def present (x : Layout) := decide (x.tail ≠ 0)

def count (f : Format) (x : Layout) :=
  request MirEvidenceTrimMir.body_count TrimMir.count (.count32 (present x))
    (start (.layout f x)) [if present x then 1 else 0] (.number x.count)

def offset (f : Format) (x : Layout) :=
  request body_base ExtendMir.base .small (start (.layout f x) (.number (index x)))
    [1] (.number (base f (index x))) [.length (full f), .count f x]

def region (f : Format) (x : Layout) :=
  request body_region ExtendMir.region (if present x then .partialLast else .fullLast)
    (start (.layout f x) (.number (index x))) [1, if present x then 1 else 0]
    (.row (part f (width f x))) [.count f x]

def length (f : Format) (x : Layout) :=
  request body_len ExtendMir.len .small (start (.layout f x)) [] (.number (x.len f))
    [.length (part f (width f x)), .select f x (index x), .base f x (index x), .count f x]

structure Checked (f : Format) (x : Layout) : Prop where
  fields : Valid (template f x) ∧ Valid (number f x) ∧ Valid (tail f x)
  total : Valid (count f x)
  usable : Valid (bytes f x)
  address : Valid (offset f x)
  selected : Valid (region f x)
  size : Valid (length f x)
  first : RegionBuild.Checked f f.capacity
  last : RegionBuild.Checked f (width f x)

def Law :=
  ∀ f x, Input f x → Checked f x

end MVCC.LayoutRead
