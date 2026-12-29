-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentWorkerSpec
import VersionedSpec

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

-- A caller chooses the query, service responses and page resolver.
-- It supplies no execution budget to the ABI or the page service.
structure Invocation (σ τ : Type) where
  e : Engine σ
  handler : Caller.Handler σ
  input : Query
  adapter : Adapter σ τ
  pages : Memory.Pages

def entry (fixed : Bool) : Option Bytes → Nat
  | some _ => insertId fixed
  | none => removeId fixed

noncomputable def Aligned (fixed : Bool) (c : Config) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : Invocation σ τ) :=
  match value with
  | some v =>
    Publications.Aligned i.e (insertId fixed) (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db s.version q
      i.adapter i.pages i.handler i.input
  | none =>
    Publications.Aligned i.e (removeId fixed) (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db s.version q
      i.adapter i.pages i.handler i.input

noncomputable def FromReturns (task : Descent.Subcall) (fixed : Bool) (c : Config)
    (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : Invocation σ τ) :=
  match value with
  | some v =>
    Descent.Aligned k task i.e (insertId fixed) (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db s.version q
      i.adapter i.pages i.handler i.input
  | none =>
    Descent.Aligned k task i.e (removeId fixed) (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db s.version q
      i.adapter i.pages i.handler i.input

-- Match a deferred write to the key and the exact old slot. Two
-- different rows may carry the same bytes.
def Deferred (k : Bytes) (old : Option Bytes) : Option Memory.Removal →
    List Request → Prop
  | none, rs => rs = []
  | some r, rs => ∃ xs v, xs[r.slot]? = some (k, v) ∧ old = some v ∧
      rs = [⟨r.page, .erase xs [r.slot] true⟩]

-- The same transaction, after releasing the returned guard, can
-- serve as the input to another call. The new root and count come
-- from the original caller's memory.
def Next (fixed : Bool) (c : Config) (cmp : Compare) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (root : Option Child) (n : Nat) (rs : List Request) (held : τ)
    (due : Option Memory.Removal) (after : τ) :=
  ∃ pending, ∃ t : Snapshot τ,
    Deferred k (lookup k (rows s.tree)) due pending ∧ Direct.Run db c held pending after ∧
    t.directory = final s.directory (rs ++ pending) ∧
    t.version = after ∧ t.root = root ∧ Ready db c t ∧
    (rows t.tree).length = n ∧ rows t.tree = edit cmp k value (rows s.tree) ∧
    Output fixed c cmp (db.read s.version) s.height s.tree k value
      (lookup k (rows s.tree)) (db.read after) root n

-- Here the adapter supplies a relation of permitted service replies.
-- Each reply may depend on the whole state at the call. The table
-- theorem applies separately to every successful run of this relation.
structure ServiceCall (σ τ : Type) where
  e : Engine σ
  input : Query
  adapter : Adapter σ τ
  pages : Memory.Pages

def Invocation.serviceCall (i : Invocation σ τ) : ServiceCall σ τ :=
  ⟨i.e, i.input, { i.adapter with service := Caller.serve i.e i.handler }, i.pages⟩

-- Keep the returned guard in the table result. The span and the
-- destructor come from the same loan. A delayed erase consumes the
-- caller's pre-drop page and leaves every other page unchanged.
def GuardDrop (fixed : Bool) (c : Config) (db : Direct.Backend τ)
    (held : τ) (k : Bytes) (old : Option Bytes) (a : Memory.Pages)
    (out : Out) : Option Memory.Removal → Prop
  | none =>
    out.ret = .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) ∨
    ∃ raw g, out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
      (Memory.loan a out.callerMem raw).map Memory.Loan.data = some g ∧
      Guard.Quiet fixed g
  | some r => ∃ raw image, ∃ xs : List Entry, ∃ v,
    let g := Guard.payload c r.page image r.slot v .pending
    out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
    (Memory.loan a out.callerMem raw).map Memory.Loan.data = some g ∧
    db.read held r.page = some image ∧ r.width = c.keyWidth ∧
    xs[r.slot]? = some (k, v) ∧ old = some v ∧ 1 < xs.length ∧
    Point.Route (Guard.destructor fixed) Point.straight [g]
      (Guard.erase fixed c r.page image r.slot) unit ∧
    collect c image [r.slot] = LeafErase.plan c xs [r.slot] ∧
    Spec.leaf c (db.read held) r.page xs ∧
    (TreeFlow.entryAt c image r.slot = (k, v) ∧
      LeafEdit.valueAt c image (r.slot + 1) =
        LeafEdit.valueAt c image r.slot + v.length) ∧
    (EraseTrace.SingleLaw → EraseTrace.Result true c r.page xs [r.slot] image ∧
      EraseTrace.SinglePlan c xs r.slot image) ∧
    ∀ y, Release db c held (some r) y →
      Direct.Run db c held [⟨r.page, .erase xs [r.slot] true⟩] y ∧
      db.read y = PageLog.put (db.read held) r.page
        (some (Guard.erased c image r.slot))

def Outcome (fixed : Bool) (c : Config) (cmp : Compare) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : ServiceCall σ τ) (out : Out) :=
  let held := i.adapter.held out.callerMem
  let old := lookup k (rows s.tree)
  let header := Memory.root i.e.program (entry fixed value) i.input out.callerMem
  Direct.Run db c s.version q.requests held ∧
    Memory.value i.pages (db.read held) out = some old ∧
    ∃ root n due,
      header = some (Plan.Trial.headerAt root n) ∧ header.map Memory.size = some n ∧
      n + old.toList.length = (rows s.tree).length + value.toList.length ∧
      Memory.owed i.pages out = some due ∧
      ((∃ after, Release db c held due after) ∧
        GuardDrop fixed c db held k old i.pages out due) ∧
      ∀ after, Release db c held due after →
        Next fixed c cmp db s k value root n q.requests held due after

def Result (fixed : Bool) (c : Config) (cmp : Compare) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : Invocation σ τ) (out : Out) :=
  Outcome fixed c cmp db s k value q i.serviceCall out

-- The live bytes are immediately available if the caller owes no
-- erase. For a pending deletion, identify the actual guard, release
-- and writable handle. Matching the held page is sufficient for the
-- live read. Matching the value alone need not certify the whole page.
def Readback (a : Memory.Pages) (store : Store) (out : Out) (old : Option Bytes) :=
  (Memory.owed a out = some none → Memory.live a out = some old) ∧
  ∀ r, Memory.owed a out = some (some r) →
    ∃ raw lo n token current image v,
      out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
      Memory.loan a out.callerMem raw =
        some ⟨.pending r.page current, lo, n, .tagged 1 [.word r.slot, .column r.width]⟩ ∧
      (∃ start len drop, raw = .tuple [.adtVal 1 (.tuple [.bytes token]),
        start, len, drop, .unit]) ∧
      token.length = 48 ∧ a.writable out.callerMem token = some (r.page, current) ∧
      old = some v ∧ store r.page = some image ∧ Memory.select lo n image = some v ∧
      (Memory.agrees a store out = true ↔ image = current) ∧
      (Memory.live a out = some old ↔ Memory.select lo n current = some v)

-- Check the local contract for all allowed transitions before
-- choosing a run. There is no determinism or termination premise.
noncomputable def Connected (fixed : Bool) (c : Config) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : ServiceCall σ τ) (x : σ) :=
  match value with
  | some v =>
    Publications.Connected i.e (insertId fixed) (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db s.version q
      i.adapter i.pages i.input x
  | none =>
    Publications.Connected i.e (removeId fixed) (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db s.version q
      i.adapter i.pages i.input x

def ByService (fixed : Bool) (c : Config) (cmp : Compare) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) :=
  ∀ (σ : Type) (i : ServiceCall σ τ) x,
    Plan.Installed (entry fixed value) i.e → i.e.initial i.input x →
    Caller.External i.e i.adapter.service →
    Connected fixed c ins del db s k value q i x →
    ∀ out, Machine.Run i.e i.adapter.service (.done (.returned out)) x →
      Outcome fixed c cmp db s k value q i out ∧
      Readback i.pages (db.read (i.adapter.held out.callerMem)) out (lookup k (rows s.tree))

-- No preselected hit, miss, worker return, publication log or edit.
-- The ABI obligations apply to the actual prefixes of this call.
-- They concern local arguments, replies, continuations and writes.
-- There is no condition on which writes remain at any step.
def Run (fixed : Bool) (c : Config) (cmp : Compare) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) :=
  ∀ (σ : Type) (i : Invocation σ τ),
    Plan.Installed (entry fixed value) i.e →
    Aligned fixed c ins del db s k value q i →
    ∀ fuel out, Caller.invoke i.e i.handler i.input fuel = some out →
      Result fixed c cmp db s k value q i out

-- A third route reads complete page images or retirements. The
-- only root operation must agree with the primitive root request.
-- No expected recursive reply, subtree charge or remaining list
-- is passed to the observed frame or the page service.
noncomputable def FromVersions (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (ins del : Direct.Instance) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule)
    (i : Invocation σ τ) (h : Payment.History τ) (pos : σ → Nat)
    (reader : Option (σ → Option Out) := none)
    (finisher : Option Descent.Finisher.Supply := none) :=
  match value with
  | some v =>
    Descent.Versioned.Aligned k task i.e (insertId fixed)
      (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db h pos s.version q
      i.adapter i.pages i.handler i.input reader finisher
  | none =>
    Descent.Versioned.Aligned k task i.e (removeId fixed)
      (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db h pos s.version q
      i.adapter i.pages i.handler i.input reader finisher

noncomputable def FromHistory (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (ins del : Direct.Instance) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule)
    (i : ServiceCall σ τ) (x : σ) (h : Payment.History τ) (pos : σ → Nat)
    (reader : Option (σ → Option Out) := none)
    (finisher : Option Descent.Finisher.Supply := none) :=
  match value with
  | some v =>
    Descent.Versioned.OnHistory k task i.e (insertId fixed)
      (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db h pos s.version q
      i.adapter i.pages i.input x reader finisher
  | none =>
    Descent.Versioned.OnHistory k task i.e (removeId fixed)
      (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db h pos s.version q
      i.adapter i.pages i.input x reader finisher

-- Derive the subtree batch from observed recursive returns and
-- per-frame writes under the original relation. In particular each
-- reached terminal state has the correct count, even if distinct
-- service paths end with identical caller memories. Recover slot zero
-- with the installed reader even when the local rules use no reader.
def ByHistory (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (cmp : Compare) (ins del : Direct.Instance) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∀ (σ : Type) (i : ServiceCall σ τ) x (h : Payment.History τ) pos
      (reader : Option (σ → Option Out)) (finisher : Option Descent.Finisher.Supply),
    Plan.Installed (entry fixed value) i.e →
    (∀ r, reader = some r → Caller.ReturnSlot.Installed (entry fixed value) i.e r) →
    (∀ src, finisher = some src → src.Ready fixed c q) →
    h.Valid db → i.e.initial i.input x → Caller.External i.e i.adapter.service →
    FromHistory task fixed c ins del db s k value q i x h pos reader finisher →
    ∀ z out, Caller.Past i.e i.adapter.service x z →
      i.e.tick z = .done (.returned out) →
        Outcome fixed c cmp db s k value q i out ∧
        Readback i.pages (db.read (i.adapter.held out.callerMem)) out
          (lookup k (rows s.tree)) ∧
        Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
        pos x = 0 ∧ pos z = q.requests.length ∧
        ReturnsAt i.e (entry fixed value) z ∧ i.e.depth z = 1 ∧
        ∀ r, Caller.ReturnSlot.Installed (entry fixed value) i.e r → r z = some out

def ByVersions (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (cmp : Compare) (ins del : Direct.Instance) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∀ (σ : Type) (i : Invocation σ τ) (h : Payment.History τ) pos,
    Plan.Installed (entry fixed value) i.e → h.Valid db →
    FromVersions task fixed c ins del db s k value q i h pos →
    ∀ fuel out, Caller.invoke i.e i.handler i.input fuel = some out →
      Result fixed c cmp db s k value q i out ∧
      Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
      Descent.Versioned.Counted i.e i.handler i.input out pos q.requests.length

-- Instead check the public slot-zero rule. Supply neither a
-- terminal step nor the resulting caller memory. The invocation
-- identifies the applicable frame, value and surviving allocations.
def BySlot (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (cmp : Compare) (ins del : Direct.Instance) (db : Direct.Backend τ)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (q : Schedule)
    (finisher : Option Descent.Finisher.Supply := none) :=
  Caller.ReturnSlot.Law ∧
  ∀ (σ : Type) (i : Invocation σ τ) (h : Payment.History τ) pos reader,
    Caller.ReturnSlot.Installed (entry fixed value) i.e reader → h.Valid db →
    FromVersions task fixed c ins del db s k value q i h pos (some reader) finisher →
    ∀ fuel out, Caller.invoke i.e i.handler i.input fuel = some out →
      Result fixed c cmp db s k value q i out ∧
      Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) ∧
      Descent.Versioned.Counted i.e i.handler i.input out pos q.requests.length ∧
      Caller.ReturnSlot.AtReturn (entry fixed value) i.e reader i.handler i.input out

-- At a successful removal, recover the root update from the actual
-- finisher frame and its page service. The source leaf and builder
-- reservation come from the same primitive feed used for the descent.
def ByRoot (task : Descent.Subcall) (fixed : Bool)
    (c : Config) (cmp : Compare) (pick : Separator) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (f : Feed.Supply)
    (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∀ t, s.tree = some t → value = none → lookup k t.rows ≠ none →
    ∃ j w g, Returns (Direct.Primitive.delete (f.input c cmp) pick
      s.directory (db.read s.version) c s.height t.root k true) (j, w, g) ∧
      let src : Descent.Finisher.Supply := ⟨j, g, s.header⟩
      src.Ready fixed c q ∧ BySlot task fixed c cmp ins del db s k value q (some src)

-- Choose the frame inputs before the caller starts. For each actual
-- execution the worker's recursive replies and service batches need
-- only satisfy the per-frame interpretation of the observed returns.
-- Blocks.Law derives that interpretation from local checks of block
-- positions, return statements and the primitive page operations.
-- Physical.Law recovers all frame charges and state transitions
-- from the same local checks on whole page images and retirements.
def Recursive (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∃ task, Descent.BoundTo fixed c cmp pick db s f k value task ∧
    Descent.Explains fixed c k q task ∧ Descent.Charges.Law fixed c k task ∧
    ((Descent.Blocks.Law fixed c k q task ∧
       ByHistory task fixed c cmp ins del db s k value q) ∧
      Descent.Physical.Law fixed c k q task ∧
      ByVersions task fixed c cmp ins del db s k value q ∧
      BySlot task fixed c cmp ins del db s k value q ∧
      ByRoot task fixed c cmp pick ins del db s f k value q) ∧
    ∀ (σ : Type) (i : Invocation σ τ),
      Plan.Installed (entry fixed value) i.e →
      FromReturns task fixed c ins del db s k value q i →
      ∀ fuel out, Caller.invoke i.e i.handler i.input fuel = some out →
        Result fixed c cmp db s k value q i out

-- Require a terminal report. For a returned guard, check its loan
-- and compare the entire pending image with the last private page.
-- Result supplies the separate bound on the value span.
noncomputable def confirms (a : Plan.Trial σ τ) (b : Direct.Instance)
    (m : Call.Method) (init : Regs) (w : Plan.Work) :=
  ((a.worker b m w).report m init).any (Memory.agrees a.raw.pages (a.db.read a.held))

-- The checked route starts with the actual query and transaction
-- history. It uses no supplied ABI, path, reply, schedule or result.
-- The fuel bounds the checks. Every successful evaluation, at any
-- budget, has the same result and an unbounded suffix of successes.
noncomputable def validates (fixed : Bool) (c : Config) (ins del : Direct.Instance)
    (s : Snapshot τ) (k : Bytes) (value : Option Bytes) (a : Plan.Trial σ τ) :
    Plan.Work → Prop :=
  match value with
  | some v => fun w => a.adding fixed c ins s.header k v w = true ∧
      confirms a ins (Call.put fixed c s.header k v)
        (Grow.initial c (.bytes k) (.bytes v) s.header) w = true
  | none => fun w => a.cutting fixed c del s.header k w = true ∧
      confirms a del (Call.cut fixed c s.header k) (Driver.initial c k true s.header) w = true

noncomputable def invocation (t : EditCheck.Case σ) (h : Payment.History τ)
    (q : Schedule) : Invocation σ τ :=
  ⟨t.e, t.f, t.q, t.accountWith h.state (Payment.charges q t.visible), t.pages⟩

def Checked (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∀ (σ : Type) (t : EditCheck.Case σ) (h : Payment.History τ) (fuel : Nat),
    let a : Plan.Trial σ τ := ⟨t, db, h, fuel⟩
    a.Valid fixed c (entry fixed value) → h.state 0 = s.version →
    issue fixed c cmp pick db s f k value (validates fixed c ins del s k value a) →
    ∃ out n, (∀ j, Caller.invoke t.e t.f t.q (n + j) = some out) ∧
      (∀ j v, Caller.invoke t.e t.f t.q j = some v → v = out) ∧
      t.saved out.callerMem = h.writes.length ∧ q.requests.length = h.writes.length ∧
      Memory.agrees t.pages (db.read (h.state h.writes.length)) out = true ∧
      Memory.live t.pages out = some (lookup k (rows s.tree)) ∧
      (∃ w : Plan.Work, w.q = q ∧ Returns (issue fixed c cmp pick db s f k value) w ∧
        validates fixed c ins del s k value a w) ∧
      Result fixed c cmp db s k value q (invocation t h q) out

def Executes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) :=
  ∃ q, Returns (respond fixed c cmp pick db s f k value) q ∧
    Publications.Complete q ∧
    ((Run fixed c cmp ins del db s k value q ∧
      ByService fixed c cmp ins del db s k value q) ∧
     Checked fixed c cmp pick ins del db s f k value q) ∧
    Recursive fixed c cmp pick ins del db s f k value q

def Edits (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  ∀ (τ : Type) (db : Direct.Backend τ), db.Contract c →
    ∀ (s : Snapshot τ) (f : Feed.Supply) k value, Ready db c s →
      Space fixed c cmp pick db s f k value →
      Executes fixed c cmp pick ins del db s f k value

def Law :=
  (∀ c, Edits true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Edits false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

end Update.Table
