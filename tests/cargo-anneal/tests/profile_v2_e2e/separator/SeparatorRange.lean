-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorLengths

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {n : Nat}

abbrev partVal (a : Key) (n : Nat) := Val.slicePtr a.ptr (UInt64.ofNat n)
abbrev rangeTo (n : Nat) := Val.rangeTo (UInt64.ofNat n)
abbrev index := CoreCallOp.sliceIndexRangeTo .shared byte

theorem indexPrefix {a : Key} (h : a.At s r ys) (below : Below s.nextFrameId s.tbState.frames)
    (le : n ≤ a.len.toNat) :
    ∃ (z : StateTb) (t : TbTagVal),
      execCoreCallTb {} 30 {} s index [(slice, a.val), (.rangeTo uint, rangeTo n)]
        [r, .none] slice [] = (.ok (partVal a n) z.mem, t, z) ∧
      Stable s z ∧ View z (partVal a n) t (ys.take n) := by
  have bound := Nat.le_trans le (Nat.le_of_eq h.plain.size)
  have offset : advance a.ptr 0 = a.ptr := by
    have eq : UInt64.ofNat a.ptr.offsetBytes.toNat = a.ptr.offsetBytes :=
      u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt _))
    unfold advance
    rw [Nat.add_zero, eq]
  have same : portion a.ptr 0 n = partVal a n := by
    unfold portion
    rw [offset, Nat.sub_zero]
  let ⟨u, w, entry, keep, top, loan⟩ := transient h.view.live below
  have init := h.retag keep loan
  have part := init.view.subslice_at init.limit (Nat.zero_le _) bound
  rw [same, List.drop_zero, Nat.sub_zero] at part
  let ⟨k, t, retag, pres, valid⟩ := part.live.share
  let ⟨z, endOk, stable, last⟩ := endTransient (keep.trans pres.toPreserve) (pres.top top)
    (partVal a n) t
  have result : execCoreCallOpWithMemOutcome u.mem index
      [(slice, a.val), (.rangeTo uint, rangeTo n)] slice = .ok (partVal a n) u.mem := by
    rw [← same]
    exact index_memory init.plain (Nat.zero_le _) bound
  refine ⟨z, t, ?_, stable, (part.retag pres.mem valid).keep last⟩
  dsimp only [execCoreCallTb, index, slice, bytes, Key.val]
  rw [entry]
  dsimp only
  erw [result]
  dsimp only
  change tbEndTransientSliceCall s.nextFrameId (match tbReborrowVal u none .default_ false
      (.ref .shared bytes) (partVal a n) w {} none [] [] with
    | .error e => (.fault e, .none, u)
    | .ok (z, t) => (.ok (partVal a n) z.mem, t, z)) = _
  rw [retag]
  exact endOk

end Separator.Method
