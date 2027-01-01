-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Cover
public import Anneal.EquivV2.Enter

public section

/-!
# Certificates for a pair of bodies (`Anneal.EquivV2.Check`)

A certificate lists pairs of bodies, and for each pair the blocks that both
reach at the same time, with what is then known.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Two bodies, by position, with the blocks at which their paths wait for each
other, the heads of loops, what is known where both wait, and whether each side
enters small bodies alone. If `top` holds, then the bodies are not called, but
start with the arguments of an execution. -/
structure PairCert where
  top : Bool
  left : DefId
  right : DefId
  stops₁ : List BasicBlockId
  stops₂ : List BasicBlockId
  heads₁ : List BasicBlockId
  heads₂ : List BasicBlockId
  alone : Bool
  syncs : List Sync

/-- Whether the certificate has the pair of bodies. -/
@[expose] def hasPair (top : Bool) (l r : DefId) : List PairCert → Bool
  | [] => false
  | c :: cs =>
    match boolEq c.top top && (Nat.beq c.left l && Nat.beq c.right r) with
    | true => true
    | false => hasPair top l r cs

/-- Whether some description of these blocks covers the state. -/
@[expose] noncomputable def covered (s : Sync) : List Sync → Bool
  | [] => false
  | s' :: ss =>
    match (Nat.beq s'.left s.left && Nat.beq s'.right s.right) &&
        covers s' s.es s.σ₁ s.σ₂ with
    | true => true
    | false => covered s ss

/-- Whether a path may end at this arrival. -/
@[expose] noncomputable def arrivalOk (C : List PairCert) (c : PairCert) :
    Arrival → Bool
  | .sync s => covered s c.syncs
  | .callee l r => hasPair false l r C

end Anneal.EquivV2
