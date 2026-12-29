-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceRun
import PublicationsClient
import TraceLedger
import CutPath

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

open EditCheck Public Machine.Caller
variable {w : EditCheck.Worker σ} {m : Call.Method} {init : Regs}
    {k : Bytes} {d : Subcall} {a : Adapter σ τ}
    {start exit : σ} {receiver dst : Nat} {r : Ledger} {x : σ}

private theorem samePlace {n} {p : AtBlock σ}
    (seen : CallPause.seek w (stop false) (note false) n p = some (x, dst)) :
    CallPause.enter w CallPause.record n p = some x := by
  induction n generalizing p with
  | zero => cases seen
  | succ n ih =>
    rw [CallPause.seek] at seen
    rw [CallPause.enter, CallPause.seek]
    rw [stop] at seen
    split at seen
    · rename_i z t op _ _
      split at seen
      · rename_i yes
        rw [ite_eq_left yes]
        cases op <;> try cases yes
        rw [note] at seen
        split at seen
        · cases seen
          rfl
        · cases seen
      · rename_i no
        rw [ite_eq_right no]
        split at seen
        · split at seen
          · rename_i paid
            simp only [paid, ite_true, ih seen]
          · cases seen
        · cases seen
    · cases seen

-- Both checks start at the same recursive call. The new one also
-- obtains the destination slot from the decoded instruction.
theorem original (h : locate w m init = some (x, dst)) :
    CallPause.origin w m init = some x := by
  unfold locate at h
  split at h
  · cases h
  · rename_i y boot
    split at h
    · cases h
    · rename_i z outer
      split at h
      · cases h
      · rename_i u inner
        unfold CallPause.origin
        simp only [CallPause.initial, boot, CallPause.layer, outer, inner,
          Option.bind_some]
        exact samePlace h

-- The worker location, the cut trajectory, and the resumed
-- public caller must use the same machine and destination.
theorem fromCuts
    (code : m.inner.target = w.id) (width : m.fixed = w.t.fixed)
    (conf : m.config = w.t.c)
    (whereAt : locate w m init = some (start, receiver))
    (trace : CallPause.Observed w (record w.t.fixed w.t.e (localView w m a))
        start exit Ledger.start r)
    (good : Sample.Valid w.t.fixed w.t.c k d
      (r.sample ((localView w m a).abi.reg exit receiver))) :
    Audit k d w.t.e w.t.id m w.b init w.q a w.t.pages w.t.f w.t.q := by
  obtain ⟨path, actual, _, rows⟩ := trace
  refine auditedAt code width conf whereAt ⟨exit, path, actual, ?_⟩
  exact observes rows good

theorem deliver {P : Prop} {db : Direct.Backend τ} {h : Payment.History τ}
    (law : Charges.Law m.fixed m.config k d)
    (ok : w.Ready m init db h)
    (extra : Audit k d w.t.e w.t.id m w.b init w.q
      (w.adapter h) w.t.pages w.t.f w.t.q)
    (post : Aligned k d w.t.e w.t.id m w.b init db (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q → P) : P := by
  obtain ⟨_, _, aligned⟩ := ok
  exact post (verified law (Publications.forget aligned) extra)

end Update.Descent.Client
