-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorPrefix

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

-- The method keeps its input loans. Both iterators retain the fresh
-- shared tag they received on entry to the slice iterator constructor.
structure Method where
  k : Link
  a : Key
  b : Key
  t : TbTagVal
  r : TbTagVal

namespace Method

structure Ready (m : Method) (s : StateTb) (xs ys : List UInt8) : Prop where
  left : m.a.At s m.t xs
  right : m.b.At s m.r ys
  safe : Safe s
  below : Below s.nextFrameId s.tbState.frames

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

theorem Ready.grow (h : m.Ready s xs ys) (g : Progress s u) : m.Ready u xs ys :=
  ⟨h.left.grow g.grow, h.right.grow g.grow, g.safe h.safe, g.below h.below⟩

theorem Ready.keep (h : m.Ready s xs ys) (g : Stable s u) : m.Ready u xs ys :=
  h.grow (.stable g)

abbrev iter (m : Method) := Val.tuple [m.a.val]
abbrev zip (m : Method) := Val.tuple [m.a.val, m.b.val]
abbrev takeWhile (m : Method) := Val.tuple [m.a.val, m.b.val, .tuple []]

theorem iterCall (m : Method) (a : m.a.At s l xs)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ (z : StateTb) (t : TbTagVal),
      execCoreCallTb {} 15 {} s .sliceIter [(slice, m.a.val)] [l] ByteMir.ty_6 [] =
        (.ok m.iter z.mem, .seq [t], z) ∧ Stable s z ∧ m.a.At z t xs := by
  let ⟨mid, t, enter, keep, top, shared⟩ := transient a.view.live below
  let ⟨z, close, stable, pres⟩ := endTransient keep top m.iter (.seq [t])
  refine ⟨z, t, ?_, stable, a.retag stable.toPreserve (shared.keep pres)⟩
  change (match tbBeginTransientSliceCall {} {} s slice m.a.val l with
    | .error k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .ok (fid, st, ct) => tbEndTransientSliceCall fid
      (.ok m.iter st.mem, .seq [ct], st)) = _
  rw [enter]
  exact close

theorem zipCall (m : Method) (l : TbTagVal) (b : m.b.At s r ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ (z : StateTb) (t : TbTagVal),
      execCoreCallTb {} 14 {} s .sliceZip [(ByteMir.ty_6, m.iter), (slice, m.b.val)]
        [.seq [l], r] ByteMir.ty_5 [] = (.ok m.zip z.mem, .seq [l, t], z) ∧
      Stable s z ∧ m.b.At z t ys := by
  let ⟨mid, t, enter, keep, top, shared⟩ := transient b.view.live below
  let ⟨inner, q, enter', keep', top', shared'⟩ := transient shared top.below
  let ⟨last, close', stable', pres'⟩ := endTransient keep' top' m.zip (.seq [l, q])
  let ⟨z, close, stable, pres⟩ := endTransient (keep.trans stable'.toPreserve)
    (stable'.top top) m.zip (.seq [l, q])
  refine ⟨z, q, ?_, stable, b.retag stable.toPreserve (shared'.keep (pres'.trans pres))⟩
  change (match tbBeginTransientSliceCall {} {} s slice m.b.val r with
    | .error k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .ok (fid, st, ct) =>
      match tbBeginTransientSliceCall {} {} st slice m.b.val ct with
      | .error k => (.fault k, .none, st)
      | .ok (next, u, tag) => tbEndTransientSliceCall fid (tbEndTransientSliceCall next
        (.ok m.zip u.mem, .seq [l, tag], u))) = _
  rw [enter]
  dsimp only
  rw [enter']
  dsimp only
  rw [close']
  exact close

end Method

end Separator
