-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCalls
import SubmitRun
import PublishSite
import DurableTurns
import WriterNative

namespace MVCC.DurableCalls
open TypedCalls Outcome ReturnCode MirEvidencePublishMir MirEvidenceCommitMir

inductive Path where
  | disk (fault : PublishRun.Fault)
  | write (policy : Policy) (sweep : Sweep)

def Path.request : Path → Request
  | .disk e => .disk e.site
  | .write cfg sweep => .write cfg sweep

def Path.io : Path → Bool
  | .disk _ => true
  | .write .. => false

def Path.error : Path → Option Publication.Error
  | .disk f => some f.site
  | .write .. => none

def errorAt (t : Call) :=
  match Flow.reply t.events with
  | some true => PublishSite.origin t.events
  | _ => none

def Path.post : Path → Sweep
  | .disk _ => .off
  | .write _ sweep => sweep

def Path.memory (quick : Bool) : Path → List Nat
  | .disk e => (PublishRun.failure (e.effective quick)).path
  | .write cfg _ => Publication.choices cfg.shrink (quick || cfg.two) cfg.shrunk ++ [1]

-- The bound uses the same captured call, including the concrete
-- Result of try_shrink and stores through both mutable borrows.
def Path.atMemory (quick : Bool) : Path → TagRun.Case
  | .disk e => PublishRun.failure (e.effective quick)
  | .write cfg _ => PublishRun.success cfg.shrink (quick || cfg.two) cfg.shrunk

def Path.reply (p : Path) := PostCalls.response p.post
def Path.failed (p : Path) := p.io || p.reply.getD false

structure Stack where
  submit : SubmitCalls.Stack
  durable : Call
  publish : Call
  post : Option PostCalls.Stack

-- The barrier inside a nonempty post-commit pass shares the header
-- left by the first memory call. A failed primary cannot start it.
-- As in DeferredCalls, follow loop exhaustion in the main worker and
-- require separate service records for the iterations.
structure Bound (batch : DurableTurns.Batch) (r : Repair) (restore : Bool) (released : List Nat) (p : Path)
    (s : Stack) : Prop where
  memory : Uses body_publish (p.memory r.quick) s.publish
  post : PostCalls.Bound released p.post s.post
  worker : Uses body_durableCommit (DurableTurns.path batch r p.io p.reply) s.durable
  submit : SubmitCalls.Bound r.quick restore (.worker .immediate p.failed) s.submit

def result (p : Path) : Report := ⟨some .immediate, p.reply.isSome, false, p.failed⟩

def projected (s : Stack) :=
  (Flow.reply s.publish.events).bind fun io =>
    (PostCalls.read s.post).bind fun after =>
      (inspect s.durable.events).map fun ret => (io, after, ret)

def Frames {M : Type} (s : Stack) (h : Header M) (w : Draft M)
    (exposed : Header M) (releases : List Durability) :=
  ∃ first, HeaderFrames.ResultOf h w.version s.publish first ∧
    match s.post.bind PostCalls.Stack.memory with
    | none => first.header = exposed ∧ first.releases = releases
    | some t =>
      first.error = false ∧
      ∃ system second,
        HeaderFrames.ResultOf first.header (Writers.extra w.version system) t.barrier second ∧
        second.header = exposed ∧ first.releases ++ second.releases = releases

structure Seen (batch : DurableTurns.Batch) (r : Repair) (restore : Bool) (released : List Nat) (p : Path)
    (s : Stack) : Prop where
  submit : SubmitCalls.Seen r.quick restore (.worker .immediate p.failed) s.submit
  dispatch : SubmitRun.Selected r.quick restore (.worker .immediate p.failed) s.submit
  memory : (p.atMemory r.quick).Seen s.publish
  cause : errorAt s.publish = p.error
  callbacks : PostCalls.Seen released p.post s.post
  worker : DurableTurns.Calls batch p.io p.reply s.durable
  decision : projected s = some (p.io, PostCalls.report p.post, result p)
  failed : p.failed = Writers.invalidate p.request.expected
  frames : ∀ (M : Type) (h : Header M) (w : Draft M),
    Frames s h w (Writers.evolve h w p.request.expected) (WriterNative.marks p.request.expected)

def Law :=
  ∀ batch r restore released p, (∃ s, Bound batch r restore released p s) ∧
    ∀ s, Bound batch r restore released p s → Seen batch r restore released p s

end MVCC.DurableCalls
