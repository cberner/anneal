-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitRead
import ReturnFrame

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {id pc : Nat}
    {m : Call.Method} {l : Call.Layer} {ord : σ → σ → Regs → Data → Prop}
    {start x : σ} {s : Regs} {due : Bool}

-- Every prefix to which the local rules apply is on this run.
-- A service or child may use many frames. On resumption the
-- public frame has exactly its original depth.
theorem prefixAt (rules : FrameRules e a id m l (fun y => y = start) ord)
    (p : Seen e a id m l (fun y => y = start) pc s due x) :
    Past e a.service start x ∧ e.depth x = e.depth start := by
  induction p with
  | first h =>
    cases h
    exact ⟨.first, rfl⟩
  | jump p act lead tick ih =>
    obtain ⟨path, eq⟩ := lead.reach a.service
    have jump := rules.jump _ _ _ _ _ _ _ p act lead
    have motion := jump.2 _ (.tick tick)
    exact ⟨(ih.1.follow path).step (.tick tick), motion.2.1.trans (eq.trans ih.2)⟩
  | other _ _ _ _ lead seg ih =>
    obtain ⟨path, eq⟩ := lead.reach a.service
    exact ⟨(ih.1.follow path).follow seg.reach.1, seg.reach.2.trans (eq.trans ih.2)⟩
  | back p act lead push exit pop ih =>
    obtain ⟨path, eq⟩ := lead.reach a.service
    have child := rules.child _ _ _ _ _ _ _ _ _ p act lead
    have back := rules.back _ _ _ _ _ _ _ _ _ _ _ _ p act lead push exit
    have up := (back.2 _ (.tick pop)).2.1
    have down := (child.2.2.2 _ (.tick push)).2.1
    have same := Nat.succ.inj (up.symm.trans down)
    exact ⟨(((ih.1.follow path).step (.tick push)).follow exit.1).step (.tick pop),
      same.trans (eq.trans ih.2)⟩

end Update.Machine.Caller.ReturnSlot
