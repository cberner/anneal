-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedSpec
import ServiceFilter

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

variable {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : History τ} {pos : σ → Nat}

open Machine.Caller.Restrict

variable {l : Call.Layer} {m : Call.Method} {ok narrowed : σ → Prop}

-- Passing to a subset of service replies preserves all conditions
-- on observed calls, store transfers, publication counts and slots.
private theorem links (includeStart : ∀ x, narrowed x → input x)
    (p : WrapperStore.Links e a id m l input) :
    WrapperStore.Links e (Restrict.view a ok) id m l narrowed :=
  ⟨fun h => p.jump (seen includeStart h),
   fun h st diff call lead path =>
     p.other (seen includeStart h) st diff call lead (segment path),
   fun h st lead tick last =>
     p.back (seen includeStart h) st lead tick (exit last)⟩

private theorem clock (includeStart : ∀ x, narrowed x → input x)
    (p : FrameClock e a id m l (Seen e a id m l input) pos) :
    let small := Restrict.view a ok
    FrameClock e small id m l (Seen e small id m l narrowed) pos :=
  ⟨fun h => p.jump (seen includeStart h),
   fun h st diff call lead path =>
     p.other (seen includeStart h) st diff call lead (segment path),
   fun h => p.child (seen includeStart h),
   fun h st lead step last => p.back (seen includeStart h) st lead step (exit last),
   fun h => p.close (seen includeStart h)⟩

private theorem arrived (includeStart : ∀ x, narrowed x → input x)
    (p : Arrived e (Restrict.view a ok) c id b init q narrowed pc s es ds x) :
    Arrived e a c id b init q input pc s es ds x := by
  induction p with
  | first start => exact .first (includeStart _ start)
  | step _ step take lead path ih => exact .step ih step take lead (segment path)

variable {finisher : Option Finisher.Supply}

private theorem worker (includeStart : ∀ x, narrowed x → input x)
    (p : Worker fixed k d e a db h pos c id b init q input finisher) :
    Worker fixed k d e (Restrict.view a ok) db h pos c id b init q narrowed finisher := by
  refine ⟨fun _ start => p.start _ (includeStart _ start), ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ live step take lead
    have advance := p.advance _ _ _ _ _ _ _ _ _ _ _ _
      (arrived includeStart live) step take lead
    exact fun _ _ path => advance _ _ (segment path)
  · exact ⟨fun _ start => p.stores.initial _ (includeStart _ start),
      fun live step take lead path =>
        p.stores.cross (arrived includeStart live) step take lead (segment path)⟩
  · intro _ _ _ _ _ _ _ live
    exact p.exit _ _ _ _ _ _ _ (arrived includeStart live)

theorem narrowedLocal {reader : Option (σ → Option Out)}
    (p : Local k d e a db h pos id m b init q x reader finisher) :
    Local k d e (Restrict.view a ok) db h pos id m b init q x reader finisher := by
  obtain ⟨outer, inner, top, mid, work⟩ := p
  refine ⟨?_, ⟨links ?_ inner.1, frame ?_ inner.2⟩, clock ?_ top,
    clock ?_ mid, worker ?_ work⟩
  · cases reader <;> exact ⟨links (fun _ h => h) outer.1, frame (fun _ h => h) outer.2⟩
  · exact fun _ h => called (fun _ h => h) h
  · exact fun _ h => called (fun _ h => h) h
  · exact fun _ h => h
  · exact fun _ h => called (fun _ h => h) h
  · exact fun _ h => called (fun _ h => called (fun _ h => h) h) h

end Update.Descent.Versioned
