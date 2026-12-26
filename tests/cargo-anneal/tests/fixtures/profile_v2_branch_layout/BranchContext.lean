-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchRecord
import FieldsSpec
import SharedCall
import SharedReturn
import SharedRules
import SharedArith
import SharedGet
import SharedArray
import SharedTry
import SharedWord

namespace BranchContext
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

structure Data where
  c : Config
  page : Bytes
  used : Bytes
  children : List Page
  keys : List Bytes
  ws : List AllocByte
  bs : List AllocByte

-- The constructor needs the page and wrapper. The reader also has
-- a materialized accessor. In both calls the wrapper stores the page
-- root tag, whose number depends on the number of allocations.
structure Backing (d : Data) (s : StateTb) (pg : Nat) : Prop where
  fields : Fields.BranchFields d.c d.page d.used d.children d.keys
  small : d.page.length < 9223372036854775808
  stored : BranchReceiver.Fields d.page d.c.keyWidth d.keys.length d.ws d.bs
  mem : s.mem = entryMemoryWithCaller s.callerMem
  page : findAllocation 1 s.callerMem.allocations =
    some ⟨1, 0, .shared, PageInput.storage d.page, true⟩
  wrap : findAllocation 2 s.callerMem.allocations =
    some ⟨2, 3, .shared, d.ws, true⟩
  tag : tbLookupMemTag 2 0 s.memTags = some pg
  found : Found s.mem 1 d.page.length
  wrapped : Found s.mem 2 16
  ref : refValidInMemTb s.mem .shared ty_0 (.ptr wrapper) {} none [] = .ok ()

structure Ready (d : Data) (s : StateTb) : Prop extends Backing d s 3 where
  valid : ∀ p, p ∈ d.children → p.valid
  entry : ValidEntryArgsTb body_5 (query d.page d.ws d.bs none)
  caller : s.callerMem = (query d.page d.ws d.bs none).callerMem
  ptr : tbLookupMemTag 3 16 s.memTags = some 2
  receiver : Found s.mem 3 32
  self : refValidInMemTb s.mem .shared ty_2 (.ptr accessor) {} none [] =
    .ok ()

structure Live (s : StateTb) (x : Loans) (t : Nat) : Prop where
  valid : Valid s.mem x
  self : x.known 3 t
  page : x.known 1 3
  wrapper : x.known 2 2

variable {s : StateTb} {d : Data} {x y : Loans} {t : Nat}

theorem Live.extend (h : Live s x t) (ok : Valid s.mem y)
    (more : Extends x y) : Live s y t :=
  ⟨ok, more.keep _ _ h.self, more.keep _ _ h.page, more.keep _ _ h.wrapper⟩

theorem Ready.len (h : Ready d s) : d.keys.length < 65536 :=
  h.fields.header.count.fits

theorem Ready.bound (h : Ready d s) : d.keys.length < 18446744073709551616 :=
  Nat.lt_trans h.len (by decide)

theorem Ready.index (h : Ready d s) {i : Nat} (hi : i ≤ d.keys.length) :
    i < 18446744073709551616 := Nat.lt_of_le_of_lt hi h.bound

theorem Ready.children (h : Ready d s) :
    d.keys.length + 1 < 18446744073709551616 :=
  Nat.lt_of_le_of_lt h.len (by decide)

theorem Backing.find {pg : Nat} (h : Backing d s pg) :
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .shared, PageInput.storage d.page, true⟩ := by
  rw [h.mem]
  exact h.page

end BranchContext
