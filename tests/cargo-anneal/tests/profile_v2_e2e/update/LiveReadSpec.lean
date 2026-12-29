-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertionCallSpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ : Type}

-- Read the typed arguments in this frame with the installed engine.
-- Both builders and the deletion finisher use the same reader.
noncomputable def fromOperands (e : Engine σ) (id : Nat) (c : Config)
    (fixed : Bool) (input : Query) (pages : Pages)
    (writes : List PageLog.Request) (s : σ) (ops : List Operand) :
    Option (List Data) := do
  let f ← e.active s
  let outer := Nat.beq f.defId id
  let put := Nat.beq id (insertId fixed)
  let helper := if put then Call.putHelper fixed else Call.cutHelper fixed
  if !put && !Nat.beq id (removeId fixed) then none
  else
    let r ← receiver e.program id input
    let vs ← e.operands s ops
    let cm : CallerMemory := ⟨(e.memory s).allocations⟩
    if outer && 1 < f.blockIdx then
      r.cleanup e.program id cm c pages fixed put input writes f.blockIdx vs
    else if outer || Nat.beq f.defId helper then
      r.forward cm c fixed put outer f.blockIdx vs
    else if put && Nat.beq f.defId (Call.putWorker fixed) then
      let x : Insertion.View := ⟨e.program, id, fixed, c, input, r, pages, cm, writes⟩
      x.args f.blockIdx vs
    else if !put && Nat.beq f.defId (Call.cutWorker fixed) then
      r.remove e.program c fixed pages cm f.blockIdx vs
    else none

-- No adapter supplies projected locals or arguments in the
-- installed view. Resolve every request at a known frame and
-- slot. Reject requests outside those cases.
noncomputable def fromLocal (e : Engine σ) (id : Nat) (c : Config)
    (fixed : Bool) (input : Query) (pages : Pages)
    (writes : List PageLog.Request) (s : σ) (i : Nat) : Option Data :=
  fromFrame e id c fixed input pages writes s i fun f => do
    let put := Nat.beq id (insertId fixed)
    let helper := if put then Call.putHelper fixed else Call.cutHelper fixed
    if Nat.beq f.defId id then
      let v ← localValue e.program f (e.memory s) i
      let dst := if put then 4 else 3
      if Nat.beq i dst then
        let r ← receiver e.program id input
        if r.handle v then some (operation c slot) else none
      else
        let .unit := v | none
        if (if put then [17, 42, 44, 46] else [15, 23]).contains i then
          some unit
        else none
    else if Nat.beq f.defId helper then
      if (if put then [8, 13] else [7]).contains i then
        let v ← localValue e.program f (e.memory s) i
        encodedValue ⟨(e.memory s).allocations⟩ v
      else none
    else if !put && Nat.beq id (removeId fixed) then
      let v ← localValue e.program f (e.memory s) i
      let cm : CallerMemory := ⟨(e.memory s).allocations⟩
      if Nat.beq f.defId (Call.cutWorker fixed) then
        Removal.worker e.program fixed pages cm i v
      else if Nat.beq i 0 &&
          [191, 181, 180, 190].any (fun n => Nat.beq f.defId (Descent.native fixed n)) then
        Removal.reply e.program fixed pages cm
          (Nat.beq f.defId (Descent.native fixed 180)) v
      else none
    else if put then
      let r ← receiver e.program id input
      let cm : CallerMemory := ⟨(e.memory s).allocations⟩
      let x : Insertion.View := ⟨e.program, id, fixed, c, input, r, pages, cm, writes⟩
      let v ← localValue e.program f (e.memory s) i
      if Nat.beq f.defId (Call.putWorker fixed) then x.worker i v
      else if Nat.beq i 0 && Nat.beq f.defId (Descent.native fixed 183) then x.reply v
      else none
    else none

end Update.Machine.Memory
