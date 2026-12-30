-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutDevice

namespace MVCC.RegionBuild
open FileGrowth LayoutOps DeviceCall MirEvidenceExtendMir

def pageSize (f : Format) :=
  request body_size ExtendMir.size .small (start (.memory f)) [] (.number f.size)

def storedSize (f : Format) :=
  request body_headerSize ExtendMir.headerSize .small (start (.header f)) [] (.number f.size)

def create (f : Format) :=
  request body_newRegion ExtendMir.newRegion .small
    (start (.number f.capacity) (.number f.header) (.number f.size)) [1] (.row (full f))

def round (f : Format) (n : Nat) :=
  request body_round ExtendMir.round .small
    (start (.number (n * f.size)) (.number f.size)) [1] (.number (n * f.size))

def portion (f : Format) (n : Nat) :=
  request body_portion ExtendMir.portion .small
    (start (.number (n * f.size)) (.number f.capacity) (.number f.header) (.number f.size))
    [1] (.row (part f n)) [.round (n * f.size) f.size]

def pages (r : Region) :=
  request body_pages ExtendMir.pages .small (start (.row r)) [] (.number r.pages)

def header (r : Region) :=
  request body_header ExtendMir.header .small (start (.row r)) [] (.number r.header)

def size (r : Region) :=
  request body_pageSize ExtendMir.pageSize .small (start (.row r)) [] (.number r.size)

def space (r : Region) :=
  request body_space ExtendMir.space .small (start (.row r)) [] (.number (r.pages * r.size))

def length (r : Region) :=
  request body_regionLen ExtendMir.regionLen .small (start (.row r)) []
    (.number (r.header * r.size + r.pages * r.size))

structure Checked (f : Format) (n : Nat) : Prop where
  multiple : Valid (round f n)
  constructed : Valid (portion f n)
  span : Valid (length (part f n))
  number : Valid (pages (part f n))
  padding : Valid (header (part f n))
  baseSize : Valid (size (part f n))
  usable : Valid (space (part f n))

structure Ready (f : Format) : Prop where
  pageSize : Valid (pageSize f)
  headerSize : Valid (storedSize f)
  template : Valid (create f)
  full : Checked f f.capacity
  partialRow : ∀ n, 0 < n → n < f.capacity → Checked f n

def Law :=
  ∀ f x, LayoutMath.Input f x → Ready f

end MVCC.RegionBuild
