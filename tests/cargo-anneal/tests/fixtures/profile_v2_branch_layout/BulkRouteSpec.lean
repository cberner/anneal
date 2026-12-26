-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseRouteSpec

namespace EraseRoute.Bulk
open Spec Dispatch LeafErase

structure Args where
  c : Config
  page : Bytes
  n : Nat
  limit : Nat
  ds : List Removal

def index (d : Removal) := Data.word d.index
def span (s : Span) := Data.range s.start s.stop
def key (d : Removal) := span d.key
def val (d : Removal) := span d.value

namespace Args

def m (a : Args) := arg a.c a.page
def rd (a : Args) := view a.c a.page a.n
def ids (a : Args) := a.ds.map index

def record (a : Args) :=
  Data.fields [.vector a.ids, .vector (a.ds.map key), .vector (a.ds.map val),
    .word (total Removal.key a.ds), .word (total Removal.value a.ds),
    .word a.limit, .word a.n]

def collect (a : Args) : List Removal → List Dispatch.Event
  | [] => [.call 12 [a.rd] (.word a.limit), .call 3 [a.rd] (.word a.n),
    .call 13 [a.m, a.record] Dispatch.unit]
  | d :: ds =>
    .call 11 [a.rd, index d] (.tagged 1 [.fields [key d, val d]]) ::
      a.collect ds

def ordered (ds : List Removal) :=
  ds.Pairwise (fun d e => d.index < e.index) ∧
    ∀ d e, d ∈ ds → e ∈ ds → d.index < e.index →
      Trace EraseMir.body_10 [Dispatch.unit, .vector [index d, index e]] []
        (.test (d.index < e.index))

def Collected (a : Args) :=
  ordered a.ds ∧
    Trace EraseMir.body_1 [a.m, .vector a.ids]
      (fetch a.c a.page a.n :: .windowsAll 10 a.ids true ::
        .call 3 [a.rd] (.word a.n) :: .call 3 [a.rd] (.word a.n) ::
        a.collect a.ds) Dispatch.unit

def pointer (a : Args) := ptrBytes a.c a.ds.length

def shift (a : Args) :=
  Event.call 16 [a.m, .word a.pointer, a.record] Dispatch.unit

end Args

noncomputable def formed (c : Config) (page : Bytes) (xs : List Entry) (ds : List Removal) :
    Args := ⟨c, page, xs.length, leafSize c xs, ds⟩

def OnSelection (op : Args → Prop) :=
  ∀ c s p xs page ids, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → Legal xs.length ids →
    0 < ids.length → ids.length < xs.length →
    op (formed c page xs (plan c xs ids))

end EraseRoute.Bulk
