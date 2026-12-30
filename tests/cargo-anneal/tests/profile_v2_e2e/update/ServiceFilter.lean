-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnWorker

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {start x y z : σ}
    {id pc i d : Nat} {b : Direct.Instance} {m : Call.Method} {q : Schedule}
    {db : Direct.Backend τ} {init : Regs} {c : Config} {out : Out}

-- A frame contract applies to every permitted reply. Keeping fewer
-- replies can only remove prefixes and transitions from its premises.
-- In particular, it never changes an argument, a return or a write.
namespace Restrict

variable {ok : σ → Prop} {l : Call.Layer} {input narrowed : σ → Prop}

def service (h : Service σ) (ok : σ → Prop) : Service σ :=
  fun i x y => h i x y ∧ ok y

def view (a : Adapter σ τ) (ok : σ → Prop) :=
  { a with service := service a.service ok }

variable {h : Service σ}

theorem next (p : Next e (service h ok) x y) : Next e h x y := by
  cases p with
  | tick step => exact .tick step
  | external call reply => exact .external call reply.1

theorem moves {rule : σ → Prop} (p : Moves e h x rule) :
    Moves e (service h ok) x rule :=
  ⟨p.1, fun _ edge => p.2 _ (next edge)⟩

theorem segment {path} (p : Segment e (service h ok) d x y path) :
    Segment e h d x y path := by
  induction p with
  | stop edge depth => exact .stop (next edge) depth
  | more edge depth _ ih => exact .more (next edge) depth ih

private theorem span (p : Span e (service h ok) d x y) : Span e h d x y := by
  induction p with
  | nil => exact .nil
  | cons edge depth _ ih => exact .cons (next edge) depth ih

theorem exit {v cell} (p : AtExit e (view a ok) id x y v cell) :
    AtExit e a id x y v cell := ⟨span p.1, p.2⟩

theorem seen {s due} (includeStart : ∀ x, narrowed x → input x)
    (p : Seen e (view a ok) id m l narrowed pc s due x) :
    Seen e a id m l input pc s due x := by
  induction p with
  | first start => exact .first (includeStart _ start)
  | jump _ step lead tick ih => exact .jump ih step lead tick
  | other _ step diff call lead path ih =>
    exact .other ih step diff call lead (segment path)
  | back _ step lead tick last pop ih =>
    exact .back ih step lead tick (exit last) pop

theorem called (includeStart : ∀ x, narrowed x → input x)
    (p : CalledFrom e (view a ok) id m l narrowed y) :
    CalledFrom e a id m l input y := by
  obtain ⟨_, _, _, _, _, _, _, _, live, step, lead, tick⟩ := p
  exact ⟨_, _, _, _, _, _, _, _, seen includeStart live, step, lead, tick⟩

theorem frame {source : FrameSource}
    {reads : Bool → σ → σ → Regs → Data → Prop}
    (includeStart : ∀ x, narrowed x → input x)
    (p : FrameLocal e a id m l input source reads) :
    FrameLocal e (view a ok) id m l narrowed source reads := by
  constructor
  · intro _ _ _ _ _ _ _ live step lead
    have go := p.jump _ _ _ _ _ _ _ (seen includeStart live) step lead
    cases source with
    | observed => exact moves go
    | installed => exact go
  · intro _ _ _ _ _ _ _ _ _ _ _ _ live step diff call lead
    obtain ⟨start, finish⟩ :=
      p.other _ _ _ _ _ _ _ _ _ _ _ _ (seen includeStart live) step diff call lead
    refine ⟨?_, fun _ _ path => finish _ _ (segment path)⟩
    cases source with
    | observed => exact ⟨moves start.1, start.2⟩
    | installed => exact start
  · intro _ _ _ _ _ _ _ _ _ live step lead
    have start := p.child _ _ _ _ _ _ _ _ _ (seen includeStart live) step lead
    cases source with
    | observed => exact ⟨start.1, start.2.1, moves start.2.2⟩
    | installed => exact start
  · intro _ _ _ _ _ _ _ _ _ _ _ _ live step lead tick last
    have back := p.back _ _ _ _ _ _ _ _ _ _ _ _
      (seen includeStart live) step lead tick (exit last)
    cases source with
    | observed => exact moves back
    | installed => exact back
  · intro _ _ _ _ _ _ _ live step lead
    exact p.close _ _ _ _ _ _ _ (seen includeStart live) step lead

private theorem spent {s es ds rs} (includeStart : ∀ x, narrowed x → input x)
    (p : Spent e (view a ok) c id b init q narrowed pc s es ds rs x) :
    Spent e a c id b init q input pc s es ds rs x := by
  induction p with
  | first start => exact .first (includeStart _ start)
  | step _ step take lead path ih => exact .step ih step take lead (segment path)

private theorem worker (includeStart : ∀ x, narrowed x → input x)
    (p : WorkerABI e a db c id b init q input) :
    WorkerABI e (view a ok) db c id b init q narrowed := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ live step take lead
    obtain ⟨stay, finish⟩ :=
      p.advance _ _ _ _ _ _ _ _ _ _ _ _ _ (spent includeStart live) step take lead
    exact ⟨moves stay, fun _ _ path => finish _ _ (segment path)⟩
  · intro _ _ _ _ _ _ _ _ live step lead
    exact p.close _ _ _ _ _ _ _ _ (spent includeStart live) step lead

theorem localRules (p : Local e a db id m b init q x) :
    Local e (view a ok) db id m b init q x := by
  obtain ⟨outer, inner, work⟩ := p
  exact ⟨frame (fun _ h => h) outer,
    frame (fun _ h => called (fun _ h => h) h) inner,
    worker (fun _ h => called (fun _ h => called (fun _ h => h) h) h) work⟩

end Restrict
end Update.Machine.Caller
