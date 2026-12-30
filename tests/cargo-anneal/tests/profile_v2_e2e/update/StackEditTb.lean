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

-- Each edit or adapter either invokes its closure, continues in
-- the caller, or stops without a successful public return.
variable {body cb a : Body} {f : FrameTb} {rest : List FrameTb} {st : StateTb}
    {dst : Place} {ty inner dstTy ret : MirTy} {exit target : BasicBlockId}
    {v x : Val} {tag loan : TbTagVal} {progMeta : TbProgramMeta} {p : Program}
    {via : CallVia} {callee kept inserted : DefId} {args : List Operand}
    {typed : List (MirTy × Val)} {tags : List TbTagVal}
    {admitted : Body → Bool}

theorem keepFinishEditTb :
    Tagged (rest.length + 1) (finishEditTb body f rest st dst ty exit v tag) := by
  unfold finishEditTb
  repeat' first
    | exact .fault
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepFinishInsertTb :
    Tagged (rest.length + 1) (finishInsertTb body f rest st dst inner exit x
      loan) := by
  unfold finishInsertTb
  repeat' first
    | exact .fault
    | exact keepFinishEditTb
    | apply branch
    | dsimp only
    | split

theorem keepStartEditTb :
    Tagged (rest.length + 1) (startEditTb progMeta p body f rest st via callee
      cb args typed tags dst dstTy exit) := by
  unfold startEditTb
  -- Check the two moves, their typed values and their loans
  -- separately. A single split also builds the equations for
  -- every way a callback and its arguments can disagree.
  cases p.panicStrategy <;> try exact .fault
  rcases args with _ | ⟨a, tail⟩ <;> try exact .fault
  cases a <;> try exact .fault
  rename_i lhs
  rcases lhs with ⟨_, _ | _⟩ <;> try exact .fault
  rcases tail with _ | ⟨b, tail⟩ <;> try exact .fault
  cases b <;> try exact .fault
  rename_i rhs
  rcases rhs with ⟨_, _ | _⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  rcases typed with _ | ⟨⟨src, val⟩, _ | ⟨⟨env, g⟩, _ | _⟩⟩ <;>
    try exact .fault
  rcases tags with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  dsimp only
  apply branch
  · exact .fault
  split
  · exact .fault
  · rename_i fid s loan closure loans
    clear loans
    cases via <;> try exact .fault
    case boundMap =>
      cases val <;> try exact .fault
      rename_i i payload
      rcases i with _ | _ | _ | _ <;>
        cases payload <;> try exact .fault
      all_goals
        rename_i fields
        rcases fields with _ | ⟨_, _ | _⟩ <;> try exact .fault
        all_goals try exact keepFinishEditTb
        all_goals rcases boundEncoderV2 cb src env dstTy with _ | ⟨_, _⟩ <;>
          try exact .fault
        all_goals cases loan <;> try exact .fault
        all_goals
          rename_i tag
          cases tag <;> try exact .fault
          rename_i tags
          rcases tags with _ | ⟨_, _ | _⟩ <;>
            first | exact .fault | exact keepEnterCalleeTb
    · cases val <;> try exact .fault
      rename_i tag val
      rcases tag with _ | _ | _ <;> try exact .fault
      · cases val <;> try exact .fault
        rename_i fields
        rcases fields with _ | ⟨u, _ | _⟩ <;> try exact .fault
        all_goals cases u <;> first
          | exact .fault
          | exact keepEnterCalleeTb
      · cases val <;> try exact .fault
        rename_i fields
        rcases fields with _ | ⟨_, _ | _⟩ <;>
          first | exact .fault | exact keepFinishEditTb
    · cases val <;> try exact .fault
      rename_i tag val
      rcases tag with _ | _ | _ <;> try exact .fault
      · cases val <;> try exact .fault
        rename_i fields
        rcases fields with _ | ⟨_, _ | _⟩ <;>
          first | exact .fault | exact keepFinishEditTb
      · cases src <;> try exact .fault
        rename_i _ variants
        rcases variants with _ | ⟨_, _ | ⟨err, rest⟩⟩ <;> try exact .fault
        cases err <;> try exact .fault
        rename_i _ fields
        rcases fields with _ | ⟨errTy, _ | _⟩ <;> try exact .fault
        cases rest <;> try exact .fault
        change Tagged (rest.length + 1) (match (_ : Except FaultKind
            (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb)) with
          | .error k => .fault k
          | .ok (arg, t, [.indirect slot], _, s1) =>
            enterCalleeTb progMeta p
              { f with pending := some (.inspect fid slot) } rest s1 callee cb
              [(env, g), (.ref .shared errTy, arg)] [closure, t] dst (some exit)
          | .ok _ => .fault .unsupported)
        split <;> first | exact .fault | exact keepEnterCalleeTb
    · cases src <;> try exact .fault
      rename_i mu ty
      cases mu <;> try exact .fault
      cases val <;> try exact .fault
      rename_i ptr
      cases dstTy <;> try exact .fault
      rename_i mu inner
      cases mu <;> try exact .fault
      change Tagged (rest.length + 1) (match (_ : Except FaultKind
          (StateTb × Val × TbTagVal)) with
        | .error k => .fault k
        | .ok (s1, .optionVal (some x), .some t) =>
          finishInsertTb body { f with pending := some (.insert fid ty ptr loan) }
            rest s1 dst inner exit x t
        | .ok (s1, .optionVal none, _) =>
          enterCalleeTb progMeta p { f with pending := some (.insert fid ty ptr loan) }
            rest s1 callee cb [(env, g)] [closure] dst (some exit)
        | _ => .fault .unsupported)
      split <;> first
        | exact .fault
        | exact keepEnterCalleeTb
        | exact keepFinishInsertTb

theorem keepResumeEditTb :
    Tagged (rest.length + 1) (resumeEditTb body f rest st via dst dstTy exit
      ret v tag) := by
  unfold resumeEditTb
  -- Each adapter needs its own pending continuation. An inspection
  -- callback must also return unit before the saved value is read.
  cases via <;> try exact .fault
  all_goals
    rcases f.pending with _ | saved <;> try exact .fault
    cases saved <;> try exact .fault
  case resultInspectErr.some.inspect =>
    cases v <;> try exact .fault
    repeat' first
      | exact .fault
      | exact keepFinishEditTb
      | dsimp only
      | split
  all_goals
    repeat' first
      | exact .fault
      | exact keepFinishEditTb
      | exact keepFinishInsertTb
      | apply branch
      | dsimp only
      | split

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
  cases Trusted.MirSemantics.getElem? p.bodies inserted <;> try exact .fault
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
