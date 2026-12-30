-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantImage
import FirstWrite

namespace MVCC.FirstGrant
open PublicMap Reclaim Pages TableBytes
open FirstWrite (Seed)
open GrantImage (Job insert)

noncomputable def need (a : Seed) (f : File) :=
  Spec.leafSize f.format [(encode a.key, encode a.value)]

-- Use the page and allocation length seen by the builder. The
-- transaction service supplies the physical position and layout.
structure Attempt (f : File) (a : Seed) (h : Work) (x : MemoryOps.State)
    (j : Job) (b : BitmapOps.Grid) (pool : Pool) : Prop where
  build : FirstWrite.Checked a f
  requested : j.bytes = need a f
  page : j.key = a.page
  policy : ∃ low, j.method = .policy low
  allocator : GrantImage.Input f h x j b pool

noncomputable def written (a : Seed) (f : File) (h : Work) (pool : Pool) :=
  h.issue (api f).config (number a.page) (decode (a.image f)) pool

def tracked (a : Seed) (x : MemoryOps.State) (b : BitmapOps.Grid) (pool : Pool) :=
  x.issued (number a.page) b pool (insert (number a.page) x.user)

structure Paid (f : File) (a : Seed) (h : Work) (x : MemoryOps.State)
    (j : Job) (b : BitmapOps.Grid) (pool : Pool) : Prop where
  stack : ∃ u, GrantImage.Report f h x j b pool u
  base : f.size < 4294967296
  slice : a.reserve.length < 2 ^ 63
  length : (a.image f).length = a.reserve.length
  capacity : a.reserve.length = Pages.capacity f.size (number a.page)
  minimum : ∀ q, need a f ≤ Pages.capacity f.size q → a.page.order ≤ (page q).order
  delivered : FirstWrite.Delivered a f h x (written a f h pool) (tracked a x b pool)

def Law :=
  ∀ f a h x j b pool, Attempt f a h x j b pool → Paid f a h x j b pool

end MVCC.FirstGrant
