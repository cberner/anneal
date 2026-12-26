-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadAccess

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

/-- A shared pointer whose tag can be read for the given byte count.
Rust also allows non-dereferenceable pointers to empty slices. -/
inductive Range (s : StateTb) (p : PtrVal) (tv : TbTagVal) : Nat → Prop where
  | empty (none : p.allocId = Option.none) : Range s p tv 0
  | backed {aid t size : Nat} {a : Allocation} (alloc : p.allocId = some aid)
      (parent : tbExtractPtrTag? tv = some t) (tag : Tag s aid t)
      (find : findAllocation aid s.mem.allocations = some a)
      (bound : p.offsetBytes.toNat + size ≤ a.bytes.length) : Range s p tv size

variable {s u : StateTb} {p : PtrVal} {tv : TbTagVal} {size id : Nat}
  {tail : List MiriFrameProtectors}

theorem Range.keep (range : Range s p tv size) (pres : Preserve s u) : Range u p tv size := by
  cases range with
  | empty none => exact .empty none
  | backed alloc parent tag find bound =>
    exact .backed alloc parent (pres.tags tag) (by rw [pres.mem, find]) bound

theorem Range.read (range : Range s p tv size) {start width : Nat}
    (part : p.offsetBytes.toNat + size ≥ start + width) :
    ∃ v, tbAccessMem s p.allocId (tbExtractPtrTag? tv) start width .read = .ok v ∧
      Stable s v := by
  cases range with
  | empty none => exact ⟨s, by rw [none]; rfl, .refl _⟩
  | backed alloc parent tag find bound =>
    rw [alloc, parent]
    exact ReadState.read tag find (Nat.le_trans part bound)

theorem Range.share (range : Range s p tv size) (writes : Bool) :
    ∃ u t, tbReborrowOnePtr s none .default_ writes .shared false p tv { isFreeze := true } size = .ok (u,t) ∧
      Stable s u ∧ Range u p t size := by
  cases range with
  | empty missing =>
    exact ⟨s, .ptrTag none, by unfold tbReborrowOnePtr; rw [missing], .refl _, .empty missing⟩
  | backed alloc parent tag find bound =>
    let ⟨v, step, keep, child, frames⟩ :=
      ReadState.reborrow (fid := none) (mode := .default_) tag alloc parent find bound rfl rfl writes
    exact ⟨v, .ptrTag (some s.nextTag), step, ⟨keep, frames⟩,
      .backed alloc rfl child.plain (by rw [keep.mem, find]) bound⟩

theorem Range.enter (range : Range s p tv size) (top : Top s id tail) :
    ∃ u t, tbReborrowOnePtr s (some id) .fnEntry true .shared false p tv { isFreeze := true } size = .ok (u,t) ∧
      Preserve s u ∧ Range u p t size ∧ Top u id tail := by
  cases range with
  | empty missing =>
    exact ⟨s, .ptrTag none, by unfold tbReborrowOnePtr; rw [missing], .refl _, .empty missing, top⟩
  | backed alloc parent tag find bound =>
    let ⟨v, step, keep, child, frames⟩ :=
      ReadState.reborrow (mode := .fnEntry) tag alloc parent find bound top.check rfl true
    exact ⟨v, .ptrTag (some s.nextTag), step, keep,
      .backed alloc rfl child.plain (by rw [keep.mem, find]) bound, top.register keep frames child⟩

inductive Shared (s : StateTb) (ty : MirTy) : Val → TbTagVal → Prop where
  | ptr {p : PtrVal} {tv : TbTagVal} {n : Nat}
      (size : tbPointeeSize ty none none = some n)
      (range : Range s p tv n) : Shared s ty (.ptr p) tv
  | slice {p : PtrVal} {tv : TbTagVal} {n : Nat} {len : UInt64}
      (size : tbPointeeSize ty (some len.toNat) none = some n)
      (range : Range s p tv n) : Shared s ty (.slicePtr p len) tv

variable {ty : MirTy} {v : Val}

theorem Shared.keep (h : Shared s ty v tv) (pres : Preserve s u) : Shared u ty v tv := by
  cases h with
  | ptr size range => exact .ptr size (range.keep pres)
  | slice size range => exact .slice size (range.keep pres)

theorem Shared.enter (h : Shared s ty v tv) (top : Top s id tail) :
    ∃ u t, tbReborrowVal s (some id) .fnEntry true (.ref .shared ty) v tv { isFreeze := true } none [] [] =
      .ok (u,t) ∧ Preserve s u ∧ Shared u ty v t ∧ Top u id tail := by
  cases h with
  | @ptr p _ n size range =>
    let ⟨u, t, step, keep, live, next⟩ := range.enter top
    refine ⟨u, t, ?_, keep, .ptr size live, next⟩
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some sz => tbReborrowOnePtr s (some id) .fnEntry true .shared false p tv { isFreeze := true } sz) = _
    rw [size]
    exact step
  | @slice p _ n len size range =>
    let ⟨u, t, step, keep, live, next⟩ := range.enter top
    refine ⟨u, t, ?_, keep, .slice size live, next⟩
    change (match tbPointeeSize ty (some len.toNat) none with
      | none => Except.error FaultKind.unsupported
      | some sz => tbReborrowOnePtr s (some id) .fnEntry true .shared false p tv { isFreeze := true } sz) = _
    rw [size]
    exact step

end Anneal.MirWp.ReadState
