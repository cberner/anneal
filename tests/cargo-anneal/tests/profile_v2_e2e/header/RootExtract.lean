-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootCast
public import RootCommon

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

namespace Pack

abbrev tags := TbTagVal.none :: pTag :: List.replicate 16 TbTagVal.none
abbrev atEntry (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 2 0 0 [unset,live (page r i o),dead,dead,dead,dead,dead,dead,dead,unset,unset,
    dead,dead,dead,dead,unset,unset,dead] tags

abbrev atIndex (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 2 1 0 [unset,live (page r i o),unset,live (long i),unset,dead,dead,dead,dead,
    unset,unset,dead,dead,dead,dead,unset,unset,dead] tags

abbrev atRegion (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 2 2 0 [unset,live (page r i o),live (long (cut i)),dead,dead,unset,unset,
    live (long r),unset,unset,unset,dead,dead,dead,dead,unset,unset,dead] tags

abbrev shiftFirst (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 2 3 0 [unset,live (page r i o),live (long (cut i)),dead,dead,unset,
    live (long (cut r)),dead,dead,unset,unset,dead,dead,dead,dead,unset,unset,dead] tags

abbrev slot (k : Link) (s : StateTb) (r i o bb pc : Nat)
    (a b c d e f g : LocalSlot) :=
  k.atPc s 2 bb pc [unset,live (page r i o),a,b,c,d,e,f,g,
    unset,unset,dead,dead,dead,dead,unset,unset,dead] tags

theorem enter {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    initStateTbWith (prog 2) tbProgramMeta ⟨[page r i o],cm⟩ =
      .ok (atEntry root (framed cm) r i o) := by
  change (if !validCallerMemory cm then Except.error FaultKind.unsupported
    else if !checkArgsMatchV2 [page r i o] [ty_0] then .error .unsupported
    else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
      | .err _ _ => .error .undefined
      | .ok tb => .ok (atEntry root (opened cm tb) r i o)) = _
  have ok : checkArgsMatchV2 [page r i o] [ty_0] = true := by
    change (checkValV2 (page r i o) ty_0 && true) = true
    rw [shape hr hi ho]
    rfl
  rw [valid,ok,SharedBorrow.beginFrame (SharedBorrow.rooted_preserves cm).2.2]
  rfl

variable (k : Link) (s : StateTb) {r i o : Nat}

theorem index (r : Nat) (hi : Short i) (o : Nat) :
    Steps (prog 2) (atEntry k s r i o) (atIndex k s r i o) := by
  let st := k.atPc s 2 0 4 [unset,live (page r i o),unset,unset,live (field .i32 i),
    dead,dead,dead,dead,unset,unset,dead,dead,dead,dead,unset,unset,dead] tags
  refine Steps.move (t := slot k s r i o 0 1 unset dead dead dead dead dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 0 2 unset unset dead dead dead dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 0 3 unset unset unset dead dead dead dead)
    rfl ?_
  refine Steps.move (t := st) (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid hi)
    rfl rfl rfl rfl) ?_
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen st 3 (.inl rfl) hi (short64 hi)) (write_at (field_valid (short64 hi)) rfl rfl rfl rfl))

theorem fetch_region (hr : Short r) (hi : Short i) (o : Nat) :
    Steps (prog 2) (atIndex k s r i o) (atRegion k s r i o) := by
  let st := k.atPc s 2 1 8 [unset,live (page r i o),live (long (cut i)),dead,dead,
    unset,unset,unset,live (field .i32 r),unset,unset,dead,dead,dead,dead,unset,unset,dead] tags
  refine Steps.move (t := slot k s r i o 1 1 unset (live (long i)) dead dead dead dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 1 2 (live (long (cut i))) unset dead dead dead dead dead)
    (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inr rfl)) rfl rfl (trim (short64 hi))) (field_valid (cut64 i))
    rfl rfl rfl rfl) ?_
  refine Steps.move (t := slot k s r i o 1 3 (live (long (cut i))) dead dead dead dead dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 1 4 (live (long (cut i))) dead dead unset dead dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 1 5 (live (long (cut i))) dead dead unset unset dead dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 1 6 (live (long (cut i))) dead dead unset unset unset dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 1 7 (live (long (cut i))) dead dead unset unset unset unset)
    rfl ?_
  refine Steps.move (t := st) (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid hr)
    rfl rfl rfl rfl) ?_
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen st 7 (.inl rfl) hr (short64 hr)) (write_at (field_valid (short64 hr)) rfl rfl rfl rfl))

theorem check_first (hr : Short r) (i o : Nat) :
    Steps (prog 2) (atRegion k s r i o) (shiftFirst k s r i o) := by
  refine Steps.move (t := slot k s r i o 2 1 (live (long (cut i))) dead dead unset unset (live (long r)) dead)
    rfl ?_
  refine Steps.move (t := slot k s r i o 2 2 (live (long (cut i))) dead dead unset (live (long (cut r))) unset dead)
    (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inr rfl)) rfl rfl (trim (short64 hr))) (field_valid (cut64 r))
    rfl rfl rfl rfl) ?_
  refine Steps.move (t := slot k s r i o 2 3 (live (long (cut i))) dead dead unset (live (long (cut r))) dead dead)
    rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Pack
end Branch
