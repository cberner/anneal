-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedArray
import ReadMir

namespace SharedArray
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec
open Spec PageInput

theorem success_ok (n : Nat) :
    checkValV2 (success 4 n) ReadMir.ty_11 = true :=
  result_ok 4 n

variable {m : MemoryState} {n off t : Nat} {x : Loans} {page : Bytes}
  {cm : CallerMemory}

theorem arrayTryFromSlice (valid : Valid m x) (found : Found m 1 page.length)
    (known : x.known 1 t) (mem : m = entryMemoryWithCaller cm)
    (find : findAllocation 1 cm.allocations =
      some ⟨1, 0, .shared, storage page, true⟩)
    (small : page.length < 9223372036854775808)
    (field : Fields.WordAt page off 4 n) (dst : Nat) :
    SharedSteps.Calls x m {} dst {} (.arrayTryFromSlice byte 4)
      [(refBytes, .slicePtr (pagePtr off) 4)] [TbTrace.tag t]
      ReadMir.ty_11 (success 4 n) .none := by
  subst m
  exact copyWord valid found known find small field (by decide) dst

theorem resultUnwrap (s : StateTb) (dst n : Nat) :
    execCoreCallTb {} dst {} s (.resultUnwrap (.array byte 4) ReadMir.ty_1)
      [(ReadMir.ty_11, success 4 n)] [.none] (.array byte 4) [] =
      (.ok (arrayVal (little 4 n)) s.mem, .none, s) :=
  unwrapWord s dst 4 n

end SharedArray
