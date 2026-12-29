-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackEnterTb

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Each adapter either invokes its closure, continues in
-- the caller, or stops without a successful public return.
variable {body cb a : Body} {f : FrameTb} {rest : List FrameTb} {st : StateTb}
    {dst : Place} {dstTy : MirTy} {exit target : BasicBlockId}
    {progMeta : TbProgramMeta} {p : Program}
    {callee kept inserted : DefId} {args : List Operand}
    {typed : List (MirTy × Val)} {tags : List TbTagVal}
    {admitted : Body → Bool}

theorem keepStartChildChainTb :
    Tagged (rest.length + 1) (startChildChainTb admitted progMeta p body f
      rest st kept inserted a args typed tags dst dstTy exit) := by
  unfold startChildChainTb
  -- The cursor is the only operand. A rejected receiver cannot
  -- enter an adapter or change the earlier frames.
  dsimp only
  cases p.panicStrategy <;> try exact .fault
  rcases args with _ | ⟨op, tail⟩ <;> try exact .fault
  cases op <;> try exact .fault
  rename_i place
  rcases place with ⟨_, _ | _⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  rcases typed with _ | ⟨⟨ty, ptr⟩, tail⟩ <;> try exact .fault
  cases ty <;> try exact .fault
  rename_i mu targetTy
  cases mu <;> try exact .fault
  cases ptr <;> try exact .fault
  cases tail <;> try exact .fault
  rcases tags with _ | ⟨_, _ | _⟩ <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepStartMapNextTb :
    Tagged (rest.length + 1) (startMapNextTb progMeta p body f rest st callee
      cb args typed tags dst dstTy target) := by
  unfold startMapNextTb
  dsimp only
  rcases typed with _ | ⟨⟨ty, ptr⟩, tail⟩ <;> try exact .fault
  cases ty <;> try exact .fault
  rename_i mu targetTy
  cases mu <;> try exact .fault
  cases ptr <;> try exact .fault
  rename_i cursor
  cases tail <;> try exact .fault
  rcases tags with _ | ⟨_, _ | _⟩ <;> try exact .fault
  cases tbCoreRecvFacts (lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta)
    args [(.ref .mut targetTy, .ptr cursor)] <;> try exact .fault
  rcases cb.locals with _ | ⟨ret, locals⟩ <;> try exact .fault
  cases ret <;> try exact .fault
  rename_i w sign
  cases w <;> try exact .fault
  cases sign <;> try exact .fault
  rcases locals with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  dsimp only
  cases targetTy <;> try exact .fault
  rename_i fields
  rcases fields with _ | ⟨view, fields⟩ <;> try exact .fault
  cases view <;> try exact .fault
  rename_i mu elem
  cases mu <;> try exact .fault
  cases elem <;> try exact .fault
  rcases fields with _ | ⟨_, _ | _⟩ <;> try exact .fault
  cases cursor.allocId <;> try exact .fault
  cases p.panicStrategy <;> try exact .fault
  rcases args with _ | ⟨op, tail⟩ <;> try exact .fault
  cases op <;> try exact .fault
  rename_i place
  rcases place with ⟨_, _ | _⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

end Update.Machine.Caller.Stack
