-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadTransfer

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

variable {s u : StateTb} {aid t id : Nat} {tail : List MiriFrameProtectors}

private theorem ite_bool_true {α : Type} {x y : α} {b : Bool} (h : b = true) :
    (if b then x else y) = x := by cases h; rfl

private theorem ite_bool_false {α : Type} {x y : α} {b : Bool} (h : b = false) :
    (if b then x else y) = y := by cases h; rfl

private theorem older_find (h : Below id tail) (x : Option MiriFrameProtectors) :
    tail.foldl (fun acc f => if Nat.beq f.frameId id then some f else acc) x = x := by
  induction tail with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl, ite_bool_false (no_beq (Nat.ne_of_lt (h f (.head _))))]
    exact ih (fun a ha => h a (.tail _ ha))

theorem Below.find {tags : List (Nat × Nat)} (h : Below id tail) :
    miriFindFrame? id (⟨id,tags⟩ :: tail) = some ⟨id,tags⟩ := by
  unfold miriFindFrame?
  rw [List.foldl]
  dsimp only
  rw [ite_bool_true (Nat.beq_refl id)]
  exact older_find h _

theorem Top.check (h : Top s id tail) :
    miriCheckFrameOpt (some id) s.tbState.frames = .ok () := by
  let ⟨tags, eq, _, below, _⟩ := h
  dsimp only [miriCheckFrameOpt]
  rw [eq, below.find]

abbrev push (s : StateTb) : StateTb :=
  {s with
    nextFrameId := s.nextFrameId + 1
    tbState := {s.tbState with frames := ⟨s.nextFrameId, []⟩ :: s.tbState.frames}}

theorem begin_frame (h : Below s.nextFrameId s.tbState.frames) :
    miriBeginFrame s.tbState s.nextFrameId = .ok (push s).tbState ∧
    Preserve s (push s) ∧ Top (push s) s.nextFrameId s.tbState.frames := by
  have miss : miriFindFrame? s.nextFrameId s.tbState.frames = none := older_find h _
  refine ⟨?_, ⟨fun tag => tags_same rfl rfl (Nat.le_refl _) tag, Nat.le_succ _,
    Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Origins.same rfl⟩, ⟨[], rfl, Nat.lt_succ_self _, h, Every.nil⟩⟩
  unfold miriBeginFrame
  rw [miss]

theorem older_map (h : Below id tail) (aid t : Nat) :
    tail.map (fun f => if Nat.beq f.frameId id then
      {frameId := f.frameId, protectedTags := f.protectedTags ++ [(aid,t)]} else f) = tail := by
  induction tail with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, ite_bool_false (no_beq (Nat.ne_of_lt (h f (.head _)))),
      ih (fun a ha => h a (.tail _ ha))]

theorem Top.register (h : Top s id tail) (pres : Preserve s u)
    (eq : u.tbState.frames = (miriRegisterProtectorOpt s.tbState (some id) aid t).frames)
    (tag : Tag u aid t true) : Top u id tail := by
  let ⟨tags, frames, lt, old, protect⟩ := h
  refine ⟨tags ++ [(aid,t)], ?_, Nat.lt_of_lt_of_le lt pres.next, old,
    Every.append (fun p hp => pres.tags (protect p hp)) (.cons tag .nil)⟩
  dsimp only [miriRegisterProtectorOpt] at eq
  rw [eq, frames, List.map_cons]
  dsimp only
  rw [ite_bool_true (Nat.beq_refl _), older_map old]

theorem older_pop (h : Below id tail) (xs : List MiriFrameProtectors) :
    tail.foldl (fun acc f => if Nat.beq f.frameId id then acc else acc ++ [f]) xs = xs ++ tail := by
  induction tail generalizing xs with
  | nil => exact (List.append_nil xs).symm
  | cons f fs ih =>
    rw [List.foldl, ite_bool_false (no_beq (Nat.ne_of_lt (h f (.head _)))),
      ih (fun a ha => h a (.tail _ ha)), List.append_assoc]
    rfl

theorem Top.pop (h : Top s id tail) : (miriEndCall s.tbState id).frames = tail := by
  let ⟨tags, eq, _, old, _⟩ := h
  dsimp only [miriEndCall]
  rw [eq, List.foldl]
  dsimp only
  rw [ite_bool_true (Nat.beq_refl id), older_pop old]
  rfl

end Anneal.MirWp.ReadState
