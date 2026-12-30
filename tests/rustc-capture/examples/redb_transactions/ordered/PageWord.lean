-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocRun
import TableBytes

namespace MVCC.PageWord
open AllocCells TableBytes Pages

-- The region search supplies z and the buddy supplies i. Compute
-- the order from the byte request before encoding the page number.
def select (g : Geometry) (n z i : Nat) : Spec.Page :=
  ⟨z, i, GrantSize.order g.size n⟩

def word (g : Geometry) (n z i : Nat) := number (select g n z i)

def localPage (p : Spec.Page) : M1.Page := ⟨p.region, p.index, p.order⟩

structure Located (g : Geometry) (n z i : Nat) : Prop where
  positive : 0 < g.size
  valid : (select g n z i).valid
  fits : Buddy.Fits g.layout (localPage (select g n z i))
  limit : Buddy.stop g.layout (localPage (select g n z i)) < SpanRun.word

structure Encoded (p : Spec.Page) : Prop where
  indices : page (number p) = localPage p
  valid : (page (number p)).valid
  canonical : Pages.canonical (number p) = number p
  small : number p < SpanRun.word

def Law :=
  (∀ p : Spec.Page, p.valid → Encoded p) ∧
  ∀ g n z i, Located g n z i → AllocRun.Sized g n (word g n z i) ∧
    ∀ bs : Spec.Bytes, bs.length = capacity g.size (word g n z i) →
      Shape g.size (word g n z i) (decode bs)

end MVCC.PageWord
