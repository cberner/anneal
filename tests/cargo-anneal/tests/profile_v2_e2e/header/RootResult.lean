-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootHeader
public import RootNumber
public import RootWire
public import RootEmit

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

open Trusted.Framework

theorem header (q : Query) (h : ValidEntryArgsTb body_0 q) :
    Exact 0 q (.tuple q.args) ∧ ValidMirReturnValTb body_0 (.tuple q.args) q.callerMem := by
  cases q with
  | mk args cm =>
    let ⟨x,y,z,eq,hx,hy,hz⟩ := three (a := ty_0) (b := .int .i128 false)
      (c := .int .i64 false) (vs := args) h.2.1
    let ⟨r,i,o,hp,hr,hi,ho⟩ := page_checked hx
    let ⟨c,he,hc⟩ := scalar_checked hy
    let ⟨n,hnv,hn⟩ := scalar_checked hz
    rw [hp,he,hnv] at eq
    subst args
    exact ⟨Header.returns h.1 hr hi ho hc hn,header_ok hr hi ho hc hn,h.1,rfl,rfl,rfl,rfl⟩

theorem number (q : Query) (h : ValidEntryArgsTb body_1 q) :
    Exact 1 q (.tuple q.args) ∧ ValidMirReturnValTb body_1 (.tuple q.args) q.callerMem := by
  cases q with
  | mk args cm =>
    let ⟨r,i,o,eq,hr,hi,ho⟩ := parts_checked (vs := args) h.2.1
    subst args
    exact ⟨Number.returns h.1 hr hi ho,shape hr hi ho,h.1,rfl,rfl,rfl,rfl⟩

theorem encoder (q : Query) (h : ValidEntryArgsTb body_2 q) :
    ∃ r i o, Short r ∧ Short i ∧ Octet o ∧ q.args = [page r i o] ∧
      Exact 2 q (wire (packed r i o)) ∧
      ValidMirReturnValTb body_2 (wire (packed r i o)) q.callerMem := by
  cases q with
  | mk args cm =>
    have ok : checkArgsMatchV2 args [ty_0] = true := h.2.1
    cases args with
    | nil => cases ok
    | cons x xs =>
      change (checkValV2 x ty_0 && checkArgsMatchV2 xs []) = true at ok
      have tail := bool_and_right ok
      cases xs with
      | cons => cases tail
      | nil =>
        let ⟨r,i,o,eq,hr,hi,ho⟩ := page_checked (bool_and_left ok)
        subst x
        exact ⟨r,i,o,hr,hi,ho,rfl,Pack.returns h.1 hr hi ho,
          wire_ok _,h.1,rfl,rfl,rfl,rfl⟩

end Branch
