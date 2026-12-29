-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallLocate

namespace CallPause
open Spec Dispatch TreeFlow Update Update.Machine EditCheck EditCheck.Worker

variable {σ : Type} {w : Worker σ} {m : Call.Method}

variable (w m) (init : Regs)

noncomputable def layer (name : Nat) (l : Call.Layer) :=
  locate w m name l 24 0 (Public.frame l.owner m.before m.args)

noncomputable def initial : Option (AtBlock σ) :=
  match w.t.e.boot w.t.q with
  | .ok x =>
    (layer w m w.t.id m.outer x).bind fun y =>
      (layer w m m.outer.target m.inner y).bind fun z =>
        some ⟨0, init, w.q.events, w.q.drops, z⟩
  | _ => none

noncomputable def origin (stop : Direct.Transfer → Bool := recursive) :=
  (initial w m init).bind (seek w stop record w.fuel)

noncomputable def next (stop : Direct.Transfer → Bool) (f : σ → Option σ) :=
  seek w stop (savedCall w f) w.fuel

noncomputable def checkVia (act : AtBlock σ → Option (Reply σ)) : Bool :=
  match w.t.e.boot w.t.q, Memory.inputs w.t.q m.fixed with
  | .ok x, some vs =>
    Nat.beq (w.t.e.depth x) 1 && atStart w.t.e w.t.id x &&
      compare vs m.args &&
      matchesData ((Memory.root w.t.e.program w.t.id w.t.q w.t.q.callerMem).map
        Memory.encode) m.before && Nat.beq (w.t.posted x) 0 &&
      match w.stage m w.t.id m.outer (w.stage m m.outer.target m.inner fun z =>
          if Nat.beq (w.t.visible z) 0 then
            act ⟨0, init, w.q.events, w.q.drops, z⟩
          else none) x with
      | some r =>
        match w.t.e.tick r.exit with
        | .done (.returned out) => Nat.beq (w.t.saved out.callerMem) w.q.requests.length
        | _ => false
      | _ => false
  | _, _ => false

noncomputable def checkWith (f : σ → Option σ)
    (stop : Direct.Transfer → Bool := recursive) :=
  checkVia w m init fun a =>
    (next w stop f a).bind fun b => w.walk b.1 b.2

variable {w m init}

-- The worker receives exactly the state found inside both wrappers.
theorem joined {act : AtBlock σ → Option (Reply σ)} {f : σ → Option σ}
    {u stop} (whereAt : origin w m init stop = some u) (good : Valid w f u)
    (check : ∀ a, initial w m init = some a →
      ∀ v, act a = some v → ∃ k b, next w stop f a = some (k, b) ∧ w.walk k b = some v)
    (h : checkVia w m init act = true) : w.check m init = true := by
  unfold checkVia at h
  unfold Worker.check
  split at h
  · rename_i x _ boot args
    simp only [boot, args]
    rw [Bool.and_eq_true] at h
    rw [Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have last := h.2
    split at last
    · rename_i r result
      obtain ⟨a, located, entry⟩ := Option.bind_eq_some_iff.mp whereAt
      have found := located
      simp only [initial, boot, Option.bind_eq_some_iff] at found
      obtain ⟨y, outer, z, inner, point⟩ := found
      cases point
      have checked : w.visit m init x = some r := by
        refine nested outer ?_ result
        intro s active
        refine nested inner ?_ active
        intro v run
        split at run
        · rename_i ok
          rw [ite_eq_left ok]
          obtain ⟨k, b, hit, tail⟩ := check _ located v run
          exact entered entry good hit tail
        · cases run
      unfold Worker.returned
      rw [checked]
      exact last
    · cases last
  · cases h

-- For short suffixes reduce the continuation in the same proof.
theorem full {f : σ → Option σ} {u stop}
    (whereAt : origin w m init stop = some u) (good : Valid w f u)
    (h : checkWith w m init f stop = true) : w.check m init = true := by
  refine joined whereAt good ?_ h
  intro a _ v run
  obtain ⟨⟨k,b⟩, hit, tail⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨k, b, hit, tail⟩

-- For large suffixes bind the next block separately. Its state,
-- registers and outstanding events are checked by the prefix.
theorem splitAtCall {f : σ → Option σ} {u stop k b r}
    (whereAt : origin w m init stop = some u) (good : Valid w f u)
    (saved : (initial w m init).bind (next w stop f) = some (k, b))
    (tail : w.walk k b = some r)
    (h : checkVia w m init (fun _ => some r) = true) : w.check m init = true := by
  refine joined whereAt good ?_ h
  intro a located v run
  cases run
  refine ⟨k, b, ?_, tail⟩
  rw [located] at saved
  exact saved

end CallPause
