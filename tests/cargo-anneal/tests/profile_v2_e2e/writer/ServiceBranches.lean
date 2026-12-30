-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyStart
import ServiceSuffix
import VersionedFilter
import WrapperStore

namespace EmptyEdit.ServiceBranches
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public Caller

-- Two handlers on a path with one external call. Before the reply
-- both executions support a prefix. After the reply a single
-- execution supports the rest of it. No mixed prefix is possible.
variable {σ τ : Type} {e : Engine σ} {f : Bool → Stub σ}
  {a : Adapter σ τ} {x y z : σ} {id pc i d : Nat} {m : Call.Method}
  {l : Call.Layer} {db : Direct.Backend τ} {init : Regs} {c : Config}
  {b : Direct.Instance} {q : Schedule}

def choices (e : Engine σ) (f : Bool → Stub σ) : Service σ :=
  fun i x y => ∃ k, EmptyEdit.serve e (f k) i x y

-- Read a test counter in the terminal state. The output alone
-- may identify several such states in a single invocation.
noncomputable def countAtEnd (e : Engine σ) (f : Stub σ)
    (pos : σ → Nat) : Nat → σ → Option Nat
  | 0, _ => none
  | n+1, x =>
    match e.tick x with
    | .step y => countAtEnd e f pos n y
    | .fault .unsupported => (f x).bind fun r => countAtEnd e f pos n r.2
    | .done (.returned _) => some (pos x)
    | _ => none

theorem counted {start : σ} {k : Bool} {out ids n j} {pos : σ → Nat}
    (log : Calls e (f k) out ids x)
    (reach : Caller.Past e (choices e f) start x)
    (seen : countAtEnd e (f k) pos n x = some j) :
    ∃ z, Caller.Past e (choices e f) start z ∧
      e.tick z = .done (.returned out) ∧ pos z = j := by
  induction log generalizing n with
  | done h =>
    cases n with
    | zero => cases seen
    | succ _ =>
      rw [countAtEnd, h] at seen
      exact ⟨_, reach, h, Option.some.inj seen⟩
  | step h _ ih =>
    cases n with
    | zero => cases seen
    | succ _ =>
      rw [countAtEnd, h] at seen
      exact ih (.step reach (.tick h)) seen
  | service call ok _ ih =>
    cases n with
    | zero => cases seen
    | succ _ =>
      rw [countAtEnd, ok.2, ok.1] at seen
      exact ih (.step reach (.external call ⟨k, ok⟩)) seen

private def usingService (a : Adapter σ τ) (h : Service σ) := { a with service := h }

private inductive Prefix (e : Engine σ) (f : Bool → Stub σ)
    (x : σ) (p : Bool → Prop) : Prop where
  | waiting : (∀ k, p k ∧ ∃ out i, Calls e (f k) out [i] x) → Prefix e f x p
  | chosen (k : Bool) : p k → (∃ out, Calls e (f k) out [] x) → Prefix e f x p

variable {p r : Bool → Prop}

private theorem Prefix.map (h : Prefix e f x p) (g : ∀ k, p k → r k) :
    Prefix e f x r := by
  cases h with
  | waiting both => exact .waiting fun k => ⟨g k (both k).1, (both k).2⟩
  | chosen k ok rest => exact .chosen k (g k ok) rest

private theorem Prefix.one (h : Prefix e f x p) : ∃ k, p k := by
  cases h with
  | waiting both => exact ⟨false, (both false).1⟩
  | chosen k ok _ => exact ⟨k, ok⟩

private theorem ticked {fn : Stub σ} {out ids}
    (h : Calls e fn out ids x) (tick : e.tick x = .step y) : Calls e fn out ids y := by
  cases h with
  | done last => cases last.symm.trans tick
  | step go next => cases go.symm.trans tick; exact next
  | service _ ok _ => cases ok.2.symm.trans tick

private theorem Prefix.tick (h : Prefix e f x p) (go : e.tick x = .step y) :
    Prefix e f y p := by
  cases h with
  | waiting both =>
    apply waiting
    intro k
    obtain ⟨ok, out, i, log⟩ := both k
    exact ⟨ok, out, i, ticked log go⟩
  | chosen k ok rest =>
    obtain ⟨out, log⟩ := rest
    exact .chosen k ok ⟨out, ticked log go⟩

private theorem Prefix.step (h : Prefix e f x p) (n : Next e (choices e f) x y) :
    Prefix e f y (fun k => p k ∧ Next e (EmptyEdit.serve e (f k)) x y) := by
  cases n with
  | tick go => exact (h.tick go).map fun _ ok => ⟨ok, .tick go⟩
  | external call reply =>
    obtain ⟨k, ok⟩ := reply
    cases h with
    | waiting both =>
      obtain ⟨valid, out, i, log⟩ := both k
      refine .chosen k ⟨valid, .external call ok⟩ ⟨out, ?_⟩
      cases log with
      | step go => cases ok.2.symm.trans go
      | service _ seen rest =>
        cases Option.some.inj (seen.1.symm.trans ok.1)
        exact rest
    | chosen _ _ rest =>
      obtain ⟨_, log⟩ := rest
      cases log with
      | done last => cases last.symm.trans ok.2
      | step go => cases go.symm.trans ok.2

private theorem Prefix.moves {rule} (h : Prefix e f x p)
    (part : ∀ k, p k → Moves e (EmptyEdit.serve e (f k)) x rule) :
    Moves e (choices e f) x rule := by
  obtain ⟨k, ok⟩ := h.one
  refine ⟨(part k ok).1, ?_⟩
  intro y n
  obtain ⟨k, pk, edge⟩ := (h.step n).one
  exact (part k pk).2 _ edge

private theorem Prefix.lead (h : Prefix e f x p) (s : Lead e id pc i x y) :
    Prefix e f y p := by
  induction s with
  | stop => exact h
  | more _ go _ _ ih => exact ih (h.tick go)

private theorem Prefix.span (h : Prefix e f x p) (s : Span e (choices e f) d x y) :
    Prefix e f y (fun k => p k ∧ Span e (EmptyEdit.serve e (f k)) d x y) := by
  induction s generalizing p with
  | nil => exact h.map fun _ ok => ⟨ok, .nil⟩
  | cons n depth _ ih =>
    exact (ih (h.step n)).map fun _ ok => ⟨ok.1.1, .cons ok.1.2 depth ok.2⟩

private theorem Prefix.segment {path} (h : Prefix e f x p)
    (s : Segment e (choices e f) d x y path) :
    Prefix e f y (fun k => p k ∧ Segment e (EmptyEdit.serve e (f k)) d x y path) := by
  induction s generalizing p with
  | stop n depth => exact (h.step n).map fun _ ok => ⟨ok.1, .stop ok.2 depth⟩
  | more n depth _ ih =>
    exact (ih (h.step n)).map fun _ ok => ⟨ok.1.1, .more ok.1.2 depth ok.2⟩

private noncomputable def choose (e : Engine σ) (a : Adapter σ τ) (f : Bool → Stub σ) :=
  usingService a (choices e f)

private noncomputable def single (e : Engine σ) (a : Adapter σ τ) (f : Bool → Stub σ)
    (k : Bool) := usingService a (EmptyEdit.serve e (f k))

variable {input : σ → Prop} {part : Bool → σ → Prop}

private def Included (e : Engine σ) (f : Bool → Stub σ) (input : σ → Prop)
    (part : Bool → σ → Prop) := ∀ x, input x → Prefix e f x (fun k => part k x)

private theorem seen {s due} (start : Included e f input part)
    (past : Seen e (choose e a f) id m l input pc s due x) :
    Prefix e f x (fun k => Seen e (single e a f k) id m l (part k) pc s due x) := by
  induction past with
  | first enter => exact (start _ enter).map fun _ ok => .first ok
  | jump _ op lead go ih =>
    exact ((ih.lead lead).tick go).map fun _ ok => .jump ok op lead go
  | other _ op diff call lead path ih =>
    exact ((ih.lead lead).segment path).map fun _ ok =>
      .other ok.1 op diff call lead ok.2
  | back _ op lead go last pop ih =>
    exact ((((ih.lead lead).tick go).span last.1).tick pop).map fun _ ok =>
      .back ok.1 op lead go ⟨ok.2, last.2⟩ pop

private theorem calledFrom (start : Included e f input part) :
    Included e f (CalledFrom e (choose e a f) id m l input)
      (fun k => CalledFrom e (single e a f k) id m l (part k)) := by
  rintro _ ⟨_, _, _, _, _, _, _, _, past, op, lead, go⟩
  exact (((seen start past).lead lead).tick go).map fun _ ok =>
    ⟨_, _, _, _, _, _, _, _, ok, op, lead, go⟩

private theorem wrappers {source : FrameSource}
    {reads : Bool → σ → σ → Regs → Data → Prop}
    (start : Included e f input part)
    (valid : ∀ k, FrameLocal e (single e a f k) id m l (part k) source reads) :
    FrameLocal e (choose e a f) id m l input source reads := by
  constructor
  · intro _ _ _ _ _ _ _ past op lead
    have h := (seen start past).lead lead
    cases source with
    | observed => exact h.moves fun k ok => (valid k).jump _ _ _ _ _ _ _ ok op lead
    | installed =>
      obtain ⟨k, ok⟩ := h.one
      exact (valid k).jump _ _ _ _ _ _ _ ok op lead
  · intro _ _ _ _ _ _ _ _ _ _ _ _ past op diff call lead
    have h := (seen start past).lead lead
    obtain ⟨k, ok⟩ := h.one
    constructor
    · cases source with
      | observed =>
        exact ⟨h.moves (fun k w =>
          ((valid k).other _ _ _ _ _ _ _ _ _ _ _ _ w op diff call lead).1.1),
          ((valid k).other _ _ _ _ _ _ _ _ _ _ _ _ ok op diff call lead).1.2⟩
      | installed =>
        exact ((valid k).other _ _ _ _ _ _ _ _ _ _ _ _ ok op diff call lead).1
    intro _ _ path
    obtain ⟨j, w, segment⟩ := (h.segment path).one
    exact ((valid j).other _ _ _ _ _ _ _ _ _ _ _ _ w op diff call lead).2 _ _ segment
  · intro _ _ _ _ _ _ _ _ _ past op lead
    have h := (seen start past).lead lead
    obtain ⟨k, ok⟩ := h.one
    cases source with
    | observed =>
      obtain ⟨due, args, _⟩ := (valid k).child _ _ _ _ _ _ _ _ _ ok op lead
      exact ⟨due, args, h.moves fun j w =>
        ((valid j).child _ _ _ _ _ _ _ _ _ w op lead).2.2⟩
    | installed => exact (valid k).child _ _ _ _ _ _ _ _ _ ok op lead
  · intro _ _ _ _ _ _ _ _ _ _ _ _ past op lead go last
    have span := (((seen start past).lead lead).tick go).span last.1
    cases source with
    | observed =>
      exact span.moves fun k ok =>
        (valid k).back _ _ _ _ _ _ _ _ _ _ _ _ ok.1 op lead go ⟨ok.2, last.2⟩
    | installed =>
      obtain ⟨k, ok, run⟩ := span.one
      exact (valid k).back _ _ _ _ _ _ _ _ _ _ _ _ ok op lead go ⟨run, last.2⟩
  · intro _ _ _ _ _ _ _ past op lead
    obtain ⟨k, ok⟩ := (seen start past).one
    exact (valid k).close _ _ _ _ _ _ _ ok op lead

open Publications in
private theorem arrived {s es ds} (start : Included e f input part)
    (past : Arrived e (choose e a f) c id b init q input pc s es ds x) :
    Prefix e f x (fun k => Arrived e (single e a f k) c id b init q (part k) pc s es ds x) := by
  induction past with
  | first enter => exact (start _ enter).map fun _ ok => .first ok
  | step _ op take lead path ih =>
    exact ((ih.lead lead).segment path).map fun _ ok =>
      .step ok.1 op take lead ok.2

private theorem workers (start : Included e f input part)
    (valid : ∀ k, Publications.Worker e (single e a f k) db c id b init q (part k)) :
    Publications.Worker e (choose e a f) db c id b init q input := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ past op take lead
    have h := (arrived start past).lead lead
    refine ⟨h.moves fun k ok =>
      ((valid k).advance _ _ _ _ _ _ _ _ _ _ _ _ ok op take lead).1, ?_⟩
    intro _ _ path
    obtain ⟨k, ok, segment⟩ := (h.segment path).one
    exact ((valid k).advance _ _ _ _ _ _ _ _ _ _ _ _ ok op take lead).2 _ _ segment
  · intro _ _ _ _ _ _ _ past op lead
    obtain ⟨k, ok⟩ := (arrived start past).one
    exact (valid k).close _ _ _ _ _ _ _ ok op lead

-- Each local proof is for a deterministic handler. Lift both to
-- the same relation, before selecting a return.
theorem connected {before pages query}
    (log : ∀ k, ∃ out i, Calls e (f k) out [i] x)
    (valid : ∀ k, Publications.Connected e id m b init db before q
      { a with service := EmptyEdit.serve e (f k) } pages query x) :
    Publications.Connected e id m b init db before q
      { a with service := choices e f } pages query x := by
  have start : Included e f (· = x) (fun _ => (· = x)) := by
    intro y eq
    subst y
    exact .waiting fun k => ⟨rfl, log k⟩
  let base := Memory.view e id m.config m.fixed a pages query q.requests
  have outer : ∀ k, Publications.Local e (single e base f k) db id m b init q x :=
    fun k => (valid k).2.2.2.2
  obtain ⟨state, owner, keys, root, _⟩ := valid false
  refine ⟨state, owner, keys, root, ?_⟩
  change Publications.Local e (choose e base f) db id m b init q x
  exact ⟨wrappers start (fun k => (outer k).1),
    wrappers (calledFrom start) (fun k => (outer k).2.1),
    workers (calledFrom (calledFrom start)) (fun k => (outer k).2.2)⟩

-- The service relation must preserve the actual per-frame checks
-- and counters, even before a final version has been selected.
private theorem kept (start : Included e f input part)
    (valid : ∀ k, WrapperStore.Kept e (single e a f k) id m l (part k)) :
    WrapperStore.Kept e (choose e a f) id m l input := by
  refine ⟨?_, wrappers start (fun k => (valid k).2)⟩
  constructor
  · intro _ _ _ _ _ _ _ _ past op lead step
    obtain ⟨k, ok⟩ := (seen start past).one
    exact (valid k).1.jump ok op lead step
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ past op diff call lead path
    obtain ⟨k, ok, run⟩ := (((seen start past).lead lead).segment path).one
    exact (valid k).1.other ok op diff call lead run
  · intro _ _ _ _ _ _ _ _ _ _ _ _ past op lead go last
    obtain ⟨k, ok, run⟩ := ((((seen start past).lead lead).tick go).span last.1).one
    exact (valid k).1.back ok op lead go ⟨run, last.2⟩

variable {pos : σ → Nat} {h : Payment.History τ} {key : Bytes}
  {task : Descent.Subcall} {fixed : Bool}

private theorem clock (start : Included e f input part)
    (valid : ∀ k, FrameClock e (single e a f k) id m l
      (Seen e (single e a f k) id m l (part k)) pos) :
    FrameClock e (choose e a f) id m l (Seen e (choose e a f) id m l input) pos := by
  constructor
  · intro _ _ _ _ _ _ _ _ past op lead step
    obtain ⟨k, ok⟩ := (seen start past).one
    exact (valid k).jump ok op lead step
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ past op diff call lead path
    obtain ⟨k, ok, run⟩ := (((seen start past).lead lead).segment path).one
    exact (valid k).other ok op diff call lead run
  · intro _ _ _ _ _ _ _ _ _ past op lead step
    obtain ⟨k, ok⟩ := (seen start past).one
    exact (valid k).child ok op lead step
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ past op lead go last pop
    obtain ⟨k, ok, run⟩ := ((((seen start past).lead lead).tick go).span last.1).one
    exact (valid k).back ok op lead go ⟨run, last.2⟩ pop
  · intro _ _ _ _ _ _ past op lead
    obtain ⟨k, ok⟩ := (seen start past).one
    exact (valid k).close ok op lead

private theorem journal (start : Included e f input part)
    (valid : ∀ k, Descent.Versioned.Worker fixed key task e (single e a f k)
      db h pos c id b init q (part k)) :
    Descent.Versioned.Worker fixed key task e (choose e a f) db h pos c id b init q input := by
  constructor
  · intro _ src
    obtain ⟨k, ok⟩ := (start _ src).one
    exact (valid k).start _ ok
  · intro _ _ _ _ _ _ _ _ _ _ _ _ past op take lead
    have pre := (arrived start past).lead lead
    intro _ _ path
    obtain ⟨k, ok, run⟩ := (pre.segment path).one
    exact (valid k).advance _ _ _ _ _ _ _ _ _ _ _ _ ok op take lead _ _ run
  · constructor
    · intro _ src
      obtain ⟨k, ok⟩ := (start _ src).one
      exact (valid k).stores.initial _ ok
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ past op take lead path
      obtain ⟨k, ok, run⟩ := (((arrived start past).lead lead).segment path).one
      exact (valid k).stores.cross ok op take lead run
  · intro _ _ _ _ _ _ _ past op lead
    obtain ⟨k, ok⟩ := (arrived start past).one
    exact (valid k).exit _ _ _ _ _ _ _ ok op lead

theorem history {before pages query}
    (log : ∀ k, ∃ out i, Calls e (f k) out [i] x)
    (valid : ∀ k, Descent.Versioned.OnHistory key task e id m b init db h pos before q
      { a with service := EmptyEdit.serve e (f k) } pages query x) :
    Descent.Versioned.OnHistory key task e id m b init db h pos before q
      { a with service := choices e f } pages query x := by
  have start : Included e f (· = x) (fun _ => (· = x)) := by
    intro y eq
    subst y
    exact .waiting fun k => ⟨rfl, log k⟩
  let base := Memory.view e id m.config m.fixed
    (Descent.Versioned.instrument a q pos) pages query q.requests
  have outer : ∀ k, Descent.Versioned.Local key task e (single e base f k)
      db h pos id m b init q x := fun k => (valid k).2.2.2.2
  obtain ⟨state, owner, keys, root, _⟩ := valid false
  refine ⟨state, owner, keys, root, ?_⟩
  change Descent.Versioned.Local key task e (choose e base f) db h pos id m b init q x
  exact ⟨kept start (fun k => (outer k).1),
    kept (calledFrom start) (fun k => (outer k).2.1),
    clock start (fun k => (outer k).2.2.1),
    clock (calledFrom start) (fun k => (outer k).2.2.2.1),
    journal (calledFrom (calledFrom start)) (fun k => (outer k).2.2.2.2)⟩

end EmptyEdit.ServiceBranches
