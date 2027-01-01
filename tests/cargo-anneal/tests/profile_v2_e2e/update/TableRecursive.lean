-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableChecked
import DescentWorker
import PhysicalReplay
import VersionedReturn
import VersionedFinish
import DescentEvents

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {s : Snapshot τ} {f : Feed.Supply}
    {k : Bytes} {v : Option Bytes} {root : Option Child} {n : Nat}

variable {ins del : Direct.Instance} {q : Schedule}

private theorem alignedBy {i : Invocation σ τ} {task : Descent.Subcall}
    (law : Descent.Explains fixed c k q task)
    (localABI : FromReturns task fixed c ins del db s k v q i) :
    Aligned fixed c ins del db s k v q i := by
  cases v with
  | none =>
    exact Descent.full (m := Call.cut fixed c s.header k) law localABI
  | some b =>
    exact Descent.full (m := Call.put fixed c s.header k b) law localABI

def OnCode (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (q : Schedule) :=
  Projected m b init q ∧
    ∀ {σ : Type} {e : Engine σ}, Plan.Installed id e → Installed e id m b

theorem onCode {id m b init before post}
    (launch : Launch id m b init db before q post) : OnCode id m b init q := by
  refine ⟨launch.1.1.1.2, ?_⟩
  intro σ e actual
  cases actual with
  | ordinary => exact launch.1.1.1.1.1
  | tagged => exact launch.1.1.2.1.1

def WorkerPlan (fixed : Bool) (c : Config) (ins del : Direct.Instance)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  match value with
  | some v =>
    OnCode (insertId fixed) (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) q
  | none =>
    OnCode (removeId fixed) (Call.cut fixed c s.header k) del (Driver.initial c k true s.header) q

private theorem byHistory {task : Descent.Subcall}
    (plan : WorkerPlan fixed c ins del s k v q)
    (known : Direct.Constructors (!fixed) q.events)
    (all : Publications.Complete q)
    (law : Descent.Explains fixed c k q task)
    (history : Descent.Physical.Law fixed c k q task)
    (service : ByService fixed c cmp ins del db s k v q) :
    ByHistory task fixed c cmp ins del db s k v q := by
  intro σ i x h pos reader finisher installed selected ready valid boot external obs
    z out past last
  let cut := Descent.Versioned.restricted i.e i.adapter q pos z
  let chosen : ServiceCall σ τ := { i with adapter := cut }
  have checked : Connected fixed c ins del db s k v q chosen x ∧
      Machine.Run i.e cut.service (.done (.returned out)) x ∧
      Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
      pos x = 0 ∧ pos z = q.requests.length ∧
      ReturnsAt i.e (entry fixed v) z ∧ i.e.depth z = 1 ∧
      ∀ r, Caller.ReturnSlot.Installed (entry fixed v) i.e r → r z = some out := by
    have path := Caller.Restrict.path past
    cases v with
    | none =>
      change OnCode _ (Call.cut fixed c s.header k) _ _ _ at plan
      exact Descent.Versioned.observed (m := Call.cut fixed c s.header k)
        (reader := reader) (finisher := finisher) (a := i.adapter)
        known all law history plan.1 (ReturnBlocks.cut installed (plan.2 installed))
        installed selected ready valid boot external obs path last
    | some value =>
      change OnCode _ (Call.put fixed c s.header k value) _ _ _ at plan
      exact Descent.Versioned.observed (m := Call.put fixed c s.header k value)
        (reader := reader) (finisher := finisher) (a := i.adapter)
        known all law history plan.1 (ReturnBlocks.put installed (plan.2 installed))
        installed selected ready valid boot external obs path last
  obtain ⟨localABI, run, result⟩ := checked
  obtain ⟨effect, read⟩ := service σ chosen x installed boot
    (fun _ _ _ call reply => external _ _ _ call reply.1) localABI out run
  exact ⟨effect, read, result⟩

-- A functional handler supplies a particular service. Use the
-- relational conclusion at every terminal state to recover Counted.
private theorem byVersions {task : Descent.Subcall}
    (law : ByHistory task fixed c cmp ins del db s k v q) :
    ByVersions task fixed c cmp ins del db s k v q ∧
      BySlot task fixed c cmp ins del db s k v q := by
  suffices both : ∀ (σ : Type) (i : Invocation σ τ) (h : Payment.History τ)
      pos (reader : Option (σ → Option Out)),
      Plan.Installed (entry fixed v) i.e →
      (∀ r, reader = some r → Caller.ReturnSlot.Installed (entry fixed v) i.e r) →
      h.Valid db → FromVersions task fixed c ins del db s k v q i h pos reader →
      ∀ n out, Caller.invoke i.e i.handler i.input n = some out →
        Result fixed c cmp db s k v q i out ∧
        Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
        Descent.Versioned.Counted i.e i.handler i.input out pos q.requests.length ∧
        ∀ r, reader = some r →
          Caller.ReturnSlot.AtReturn (entry fixed v) i.e r i.handler i.input out by
    refine ⟨?_, Caller.ReturnSlot.checkedExit, ?_⟩
    · intro σ i h pos installed valid obs n out raw
      obtain ⟨result, held, count, _⟩ := both σ i h pos none installed
        (fun _ eq => by cases eq) valid obs n out raw
      exact ⟨result, held, count⟩
    · intro σ i h pos r actual valid obs n out raw
      have installed := Caller.ReturnSlot.engine actual
      obtain ⟨result, held, count, read⟩ := both σ i h pos (some r) installed
        (fun _ eq => by cases eq; exact actual) valid obs n out raw
      exact ⟨result, held, count, read r rfl⟩
  intro σ i h pos reader installed selected valid obs n out raw
  unfold Caller.invoke at raw
  cases boot : i.e.boot i.input with
  | error _ => rw [boot] at raw; cases raw
  | ok x =>
    rw [boot] at raw
    have seen : FromHistory task fixed c ins del db s k v q
        i.serviceCall x h pos reader := by
      cases v <;> rw [FromVersions, Descent.Versioned.Aligned, boot] at obs <;>
        exact obs
    have answer := law σ i.serviceCall x h pos reader none installed selected
      (fun _ eq => by cases eq) valid boot (fun _ _ _ _ r => r.2) seen
    obtain ⟨z, path, last⟩ := Caller.Restrict.endpoint (Caller.sound raw)
    have past := Caller.Past.follow .first path
    obtain ⟨result, _, held, _, _, ret, level, read⟩ := answer z out past last
    refine ⟨result, held, ?_, ?_⟩
    · intro start final initial live done
      rw [boot] at initial
      cases initial
      obtain ⟨_, _, _, zero, count, _⟩ := answer final out live done
      exact ⟨zero, count⟩
    · intro r eq
      exact ⟨x, z, boot, past, ret, level, read r (selected r eq), last⟩

def Prepared (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (db : Direct.Backend τ) (s : Snapshot τ) (f : Feed.Supply)
    (k : Bytes) (v : Option Bytes) (q : Schedule) :=
  ∀ t, s.tree = some t → v = none → lookup k t.rows ≠ none →
    ∃ j w g, Returns (Direct.Primitive.delete (f.input c cmp) pick
      s.directory (db.read s.version) c s.height t.root k true) (j, w, g) ∧
      Descent.Finisher.Supply.Ready ⟨j, g, s.header⟩ fixed c q

private theorem byRoot {task : Descent.Subcall}
    (prepared : Prepared fixed c cmp pick db s f k v q)
    (slot : BySlot task fixed c cmp ins del db s k v q) :
    ByRoot task fixed c cmp pick ins del db s f k v q := by
  intro t nonempty cut hit
  obtain ⟨j, w, g, ret, ready⟩ := prepared t nonempty cut hit
  subst v
  refine ⟨j, w, g, ret, ready, slot.1, ?_⟩
  intro σ i h pos reader installed valid seen
  exact slot.2 σ i h pos reader installed valid
    (Descent.Versioned.finished (m := Call.cut fixed c s.header k)
      (a := i.adapter) ready seen)

-- Keep the installed controller and its constructor events for
-- the progress proof. The public table result alone can forget
-- them, but starting a run needs the same issued schedule again.
def Planned (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (v : Option Bytes) :=
  Executes fixed c cmp pick ins del db s f k v ∧
    ∀ q, Returns (respond fixed c cmp pick db s f k v) q →
      Direct.Constructors (!fixed) q.events ∧ WorkerPlan fixed c ins del s k v q

theorem withReturns {w : Plan.Work} (all : Publications.Complete w.q)
    (known : Direct.Constructors (!fixed) w.q.events)
    (plan : WorkerPlan fixed c ins del s k v w.q)
    (data : Descent.Derived fixed c cmp pick db s f k v w.q)
    (prepared : Prepared fixed c cmp pick db s f k v w.q)
    (issued : Returns (issue fixed c cmp pick db s f k v) w)
    (entryRule : FromEntry fixed c cmp ins del db s k v w.q) :
    Planned fixed c cmp pick ins del db s f k v := by
  have service := fromService all entryRule
  have call := service.run
  have reply : Returns (respond fixed c cmp pick db s f k v) w.q :=
    fun post => issued (fun x => post x.q)
  refine ⟨?_, fun q selected => by
    have same : q = w.q := (selected (· = w.q)).mp ((reply _).mpr rfl)
    subst q
    exact ⟨known, plan⟩⟩
  refine ⟨w.q, reply, all,
    ⟨⟨call, service⟩, fromCheck issued call⟩, ?_⟩
  obtain ⟨task, linked, law⟩ := data
  have history := Descent.Physical.replay law
  have raw := byHistory plan known all law history service
  obtain ⟨versions, slot⟩ := byVersions raw
  refine ⟨task, linked, law, Descent.Charges.checked,
    ⟨⟨Descent.Blocks.replay law, raw⟩, history, versions, slot, byRoot prepared slot⟩, ?_⟩
  intro σ i installed localABI
  exact call σ i installed (alignedBy law localABI)

end Update.Table
