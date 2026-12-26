-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootCombine

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

namespace Pack

noncomputable abbrev endSlots (r i o : Nat) (temp scratch : LocalSlot) :=
  [live (wire (packed r i o)),live (page r i o),temp,dead,dead,dead,dead,dead,dead,
    unset,unset,dead,dead,dead,dead,unset,unset,scratch]

noncomputable abbrev stop (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 2 6 2 (endSlots r i o dead dead) tags

theorem emit (k : Link) (s : StateTb) (r i o : Nat) :
    Steps (prog 2) (whole k s r i o) (stop k s r i o) := by
  let x := packed r i o
  let ls := fun (tmp : LocalSlot) =>
    [unset,live (page r i o),live (long x),dead,dead,dead,dead,dead,dead,
      unset,unset,dead,dead,dead,dead,unset,unset,tmp]
  let st := k.atPc s 2 5 6 (ls (live (long x))) tags
  refine Steps.move (t := k.atPc s 2 5 5 (ls unset) tags) rfl ?_
  refine Steps.move (t := st)
    (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid (packed_ok r i o)) rfl rfl rfl rfl) ?_
  refine Steps.move (t := k.atPc s 2 6 0 (endSlots r i o (live (long x)) unset) tags)
    (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (serialize st (packed_ok r i o)) (write_at (wire_ok x) rfl rfl rfl rfl)) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem build (k : Link) (s : StateTb) {r i o : Nat}
    (hr : Short r) (hi : Short i) (ho : Octet o) :
    Steps (prog 2) (atEntry k s r i o) (stop k s r i o) := by
  refine (index k s r hi o).thenDo ?_
  refine (fetch_region k s hr hi o).thenDo ?_
  refine (check_first k s hr i o).thenDo ?_
  refine (fetch_order k s r i ho).thenDo ?_
  refine (check_last k s r i ho).thenDo ?_
  refine (combine k s r i o).thenDo ?_
  exact emit k s r i o

theorem returns {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    Exact 2 ⟨[page r i o],cm⟩ (wire (packed r i o)) :=
  finish valid (enter valid hr hi ho) (build root (framed cm) hr hi ho) rfl (fun _ => rfl)

end Pack
end Branch
