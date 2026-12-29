-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableBytes
import TableInput
import HitClient
import ServiceSuffix
import ServiceEnd
import VersionedClient
import ServiceBranches

namespace EmptyEdit.ServiceChoices
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow
open Direct.Example (Cache backend initialCache)
open WriterPage (raw rawPage)

-- The call removes a missing word from an empty table. Its only
-- external operation is the release queue merge. Let the service
-- additionally overwrite the table root at that call. Both replies
-- keep the real continuation, return code and external call number.
private noncomputable def changed :=
  let root := Val.adtVal 1 (.tuple [.tuple [rawPage, raw .i128 999, raw .i64 1]])
  (call WriteSeq.body_11 true root).callerMem

private noncomputable def overwrite (x : State) : Option State := do
  let y ← resume x
  let some a := changed.allocations[2]? | none
  let mem := y.mem.allocations.map fun b => if Nat.beq b.allocId 9 then a else b
  return { y with mem := { y.mem with allocations := mem } }

private noncomputable def normal := Out.mk success word.q.callerMem
private noncomputable def altered := Out.mk success changed

private theorem mutation : evaluate word.e overwrite word.q = some altered := by
  redb_kernel_refl

private noncomputable def count (out : Out) :=
  (Memory.root word.e.program 11 word.q out.callerMem).map Memory.size

private theorem counts : (count normal, count altered) = (some 0, some 1) := by
  redb_kernel_refl

private noncomputable def either (i : Nat) (x y : State) :=
  service word.e resume i x y ∨ service word.e overwrite i x y

private theorem allowed : Caller.External word.e either := by
  intro _ _ _ _ reply
  cases reply with
  | inl h => exact h.2
  | inr h => exact h.2

private theorem liftRun {h : Service State} {f : Merge State} {out : Out}
    (issued : evaluate word.e f word.q = some out)
    (part : ∀ i x y, service word.e f i x y → h i x y) :
    ∃ x, word.e.initial word.q x ∧ Run word.e h (.done (.returned out)) x := by
  obtain ⟨x, boot, trace⟩ := runs issued
  refine ⟨x, boot, ?_⟩
  clear boot
  generalize StepResult.done (TerminalOut.returned out) = result at trace ⊢
  induction trace with
  | stop t => exact .stop t
  | more t _ next => exact .more t next
  | leaf call reply _ next => exact .leaf call (part _ _ _ reply) next
  | direct call reply => exact .direct call (part _ _ _ reply)

private theorem both :
    ∃ x, word.e.initial word.q x ∧
      Run word.e either (.done (.returned normal)) x ∧
      Run word.e either (.done (.returned altered)) x := by
  obtain ⟨x, start, first⟩ :=
    liftRun (h := either) (f := resume) (out := normal) wordRecord (fun _ _ _ h => Or.inl h)
  obtain ⟨y, other, second⟩ := liftRun (h := either) mutation (fun _ _ _ h => Or.inr h)
  have eq : Except.ok x = (Except.ok y : Except FaultKind State) := start.symm.trans other
  cases eq
  exact ⟨x, start, first, second⟩

-- This is a genuine branch at the same input. Each outcome can be
-- retained on its own. Treating the service as a function would
-- equate the two distinct counts.
example : ¬ Determinate word.e either ∧
    ∃ x, word.e.initial word.q x ∧
      ∀ out, out = normal ∨ out = altered →
        Caller.Execution word.e
          (Caller.Restrict.service either (Caller.Restrict.reaches word.e either out)) x out := by
  obtain ⟨x, boot, first, second⟩ := both
  refine ⟨?_, x, boot, ?_⟩
  · intro single
    obtain ⟨_, path, done⟩ := Caller.Restrict.endpoint first
    have eq := congrArg count (path.unique single done second)
    have same := (Prod.mk.inj counts).2.symm.trans (eq.trans (Prod.mk.inj counts).1)
    cases same
  · intro out seen
    apply Caller.Restrict.returning (Caller.sequentialSteps 11)
      (Caller.Stack.sequential 11) allowed
    rcases seen with rfl | rfl
    · exact first
    · exact second

private noncomputable def site (h : Service State) : Table.ServiceCall State Cache :=
  let a := (idle word Direct.Calls.deleteWord).adapter (Hit.history initialCache)
  ⟨word.e, word.q, { a with service := h }, closed⟩

private def fits (h : Service State) (x : State) :=
  Table.Connected true word.c Direct.Calls.insertWord Direct.Calls.deleteWord
    backend TableBytes.empty bytes none Plan.idle.q (site h) x

private theorem laws :
    Table.ByService true word.c compareWords Direct.Calls.insertWord
      Direct.Calls.deleteWord backend TableBytes.empty bytes none Plan.idle.q ∧
    ∃ d, Table.ByHistory d true word.c compareWords Direct.Calls.insertWord
      Direct.Calls.deleteWord backend TableBytes.empty bytes none Plan.idle.q := by
  have db : backend.Contract (Direct.words base) := by
    intro x _ p out _ _
    exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩
  have pages : RemovePath.Inputs (Direct.words base) Direct.Example.dir
      (backend.read initialCache) :=
    ⟨⟨by decide, fun _ h => by cases h <;> decide, fun _ h => by cases h <;> decide⟩,
      fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  obtain ⟨q, issued, _, ⟨⟨_, result⟩, _⟩, recursive⟩ :=
    tables.1 base _ backend db TableBytes.empty TableBytes.grant
      bytes none (TableBytes.fresh pages) (fun _ => rfl)
  have eq : q = Plan.idle.q := (issued (· = Plan.idle.q)).mp rfl
  subst q
  obtain ⟨d, _, _, _, ⟨⟨_, history⟩, _⟩, _⟩ := recursive
  exact ⟨result, d, history⟩

private theorem observed {σ τ : Type} {e : Engine σ} {x : σ}
    {a : Adapter σ τ} {reply pages id m b init db before q input}
    (boot : e.initial input x)
    (ok : Caller.Aligned e id m b init db before q a pages reply input) :
    Publications.Connected e id m b init db before q
      { a with service := Caller.serve e reply } pages input x := by
  have seen := Publications.forget ok
  rw [Publications.Aligned, boot] at seen
  exact seen

private theorem fromWorker {σ τ : Type} {w : EditCheck.Worker σ}
    {m init} {db : Direct.Backend τ} {h x}
    (ok : w.Prepared m db h) (checked : w.check m init)
    (boot : w.t.e.initial w.t.q x) :
    Publications.Connected w.t.e w.t.id m w.b init db (h.state 0) w.q
      { w.adapter h with service := Caller.serve w.t.e w.t.f } w.t.pages w.t.q x := by
  obtain ⟨⟨_, _, ready⟩, _⟩ := EditCheck.Worker.accepted ok checked
  exact observed boot ready

-- The ordinary reply satisfies the local contract. Project the raw
-- run and use the public rule for service relations on that run.
example : ∃ x, word.e.initial word.q x ∧ fits (service word.e resume) x ∧
    Run word.e (service word.e resume) (.done (.returned normal)) x ∧
    Table.Outcome true word.c compareWords backend TableBytes.empty bytes none
      Plan.idle.q (site (service word.e resume)) normal ∧
    Memory.live closed normal = some none := by
  obtain ⟨x, boot, trace⟩ := runs wordRecord
  let worker := idle word Direct.Calls.deleteWord
  let method := Call.cut true word.c absent bytes
  let init := Driver.initial word.c bytes true absent
  have ok : worker.Prepared method backend (Hit.history initialCache) :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ e => by cases e), rfl⟩
  have valid : fits (service word.e resume) x :=
    fromWorker (w := worker) (init := init) ok wordCheck boot
  obtain ⟨result, read⟩ := laws.1 State (site (service word.e resume)) x
    .ordinary boot (fun _ _ _ _ h => h.2) valid normal trace
  exact ⟨x, boot, valid, trace, result, read.1 rfl⟩

-- The service owns a byte of bookkeeping inside the release lock.
-- It may update this byte or leave it alone. Neither operation
-- changes the table, its header, the counts or the queue.
private def mark (a : Allocation) : Allocation :=
  if Nat.beq a.allocId 7 then { a with bytes := a.bytes.set 47 (.init 4 none) } else a

private noncomputable def refresh (x : State) : Option State := do
  let y ← resume x
  return { y with mem := { y.mem with allocations := y.mem.allocations.map mark } }

private noncomputable def refreshed :=
  Out.mk success ⟨word.q.callerMem.allocations.map mark⟩

private theorem updateLock : evaluate word.e refresh word.q = some refreshed := by
  redb_kernel_refl

private noncomputable def two (k : Bool) : Stub State :=
  mergeOnly word.e (if k then refresh else resume)

private noncomputable def permitted := ServiceBranches.choices word.e two

private theorem log {x : State} (boot : word.e.initial word.q x) :
    ∀ k, ∃ out i, Calls word.e (two k) out [i] x := by
  intro k
  have log : record word.e (two k) word.q [15] =
      some (if k then refreshed else normal) := by
    cases k
    · exact wordRecord
    · exact updateLock
  unfold record at log
  rw [boot] at log
  exact ⟨_, 15, executed log⟩

private theorem bothChecked (k : Bool) :
    check { word with f := two k } Direct.Calls.deleteWord = true := by
  cases k
  · exact wordCheck
  · redb_kernel_refl

private theorem spare {x : State} (boot : word.e.initial word.q x) :
    fits permitted x := by
  let a := (idle word Direct.Calls.deleteWord).adapter (Hit.history initialCache)
  refine ServiceBranches.connected (e := word.e) (f := two) (a := a)
    (id := 11) (m := Call.cut true word.c absent bytes) (b := Direct.Calls.deleteWord)
    (init := Driver.initial word.c bytes true absent) (before := initialCache)
    (db := backend) (pages := closed) (q := Plan.idle.q) (query := word.q) (log boot) ?_
  intro k
  let w := idle { word with f := two k } Direct.Calls.deleteWord
  have ready : w.Prepared (Call.cut true word.c absent bytes) backend
      (Hit.history initialCache) :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ e => by cases e), rfl⟩
  exact fromWorker (w := w) (init := Driver.initial word.c bytes true absent)
    ready (bothChecked k) boot

private theorem recorded {σ τ : Type} {w : EditCheck.Worker σ}
    {m init} {db : Direct.Backend τ} {h x} (key : Bytes) (d : Descent.Subcall)
    (ok : w.Prepared m db h) (checked : w.check m init)
    (none : w.q.events.filterMap Descent.selected = [])
    (boot : w.t.e.initial w.t.q x) :
    Descent.Versioned.OnHistory key d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q { w.adapter h with service := Caller.serve w.t.e w.t.f }
      w.t.pages w.t.q x := by
  have seen := (Descent.Versioned.ready (k := key) ok checked none).aligned d
  rw [Descent.Versioned.Aligned, boot] at seen
  exact seen

private theorem byHistory {x : State} (boot : word.e.initial word.q x)
    (d : Descent.Subcall) (f : Bool → Stub State)
    (calls : ∀ k, ∃ out i, Calls word.e (f k) out [i] x)
    (checked : ∀ k, check { word with f := f k } Direct.Calls.deleteWord = true) :
    Table.FromHistory d true word.c Direct.Calls.insertWord Direct.Calls.deleteWord
      backend TableBytes.empty bytes none Plan.idle.q (site (ServiceBranches.choices word.e f)) x
      (Hit.history initialCache) word.visible := by
  let a := (idle word Direct.Calls.deleteWord).adapter (Hit.history initialCache)
  refine ServiceBranches.history (e := word.e) (f := f) (a := a)
    (id := 11) (m := Call.cut true word.c absent bytes) (b := Direct.Calls.deleteWord)
    (init := Driver.initial word.c bytes true absent) (before := initialCache)
    (key := bytes) (task := d) (pos := word.visible) (h := Hit.history initialCache)
    (db := backend) (pages := closed) (q := Plan.idle.q) (query := word.q) calls ?_
  intro k
  let w := idle { word with f := f k } Direct.Calls.deleteWord
  have ready : w.Prepared (Call.cut true word.c absent bytes) backend
      (Hit.history initialCache) :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ e => by cases e), rfl⟩
  exact recorded (w := w) (init := Driver.initial word.c bytes true absent)
    bytes d ready (checked k) rfl boot

private def spareByte (cm : CallerMemory) := cm.allocations[0]?.bind fun a => a.bytes[47]?

private theorem replies :
    ∃ x, word.e.initial word.q x ∧
      Run word.e permitted (.done (.returned normal)) x ∧
      Run word.e permitted (.done (.returned refreshed)) x := by
  obtain ⟨x, boot, first⟩ :=
    liftRun (h := permitted) (f := resume) (out := normal) wordRecord
      (fun _ _ _ h => ⟨false, h⟩)
  obtain ⟨y, other, second⟩ :=
    liftRun (h := permitted) updateLock (fun _ _ _ h => ⟨true, h⟩)
  have eq : Except.ok x = (Except.ok y : Except FaultKind State) := boot.symm.trans other
  cases eq
  exact ⟨x, boot, first, second⟩

private theorem unchanged : spareByte normal.callerMem = some (.init 3 none) := by
  redb_kernel_refl

private theorem changedByte : spareByte refreshed.callerMem = some (.init 4 none) := by
  redb_kernel_refl

-- The same boot, service contract and transaction accept both
-- continuations. Apply the public rule to an arbitrary returning run.
example : ∃ x, word.e.initial word.q x ∧ fits permitted x ∧
    Run word.e permitted (.done (.returned normal)) x ∧
    Run word.e permitted (.done (.returned refreshed)) x ∧
    normal.callerMem ≠ refreshed.callerMem ∧
    ∀ out, Run word.e permitted (.done (.returned out)) x →
      Table.Outcome true word.c compareWords backend TableBytes.empty bytes none
        Plan.idle.q (site permitted) out ∧ Memory.live closed out = some none ∧
      count out = some 0 := by
  obtain ⟨x, boot, first, second⟩ := replies
  have valid := spare boot
  refine ⟨x, boot, valid, first, second, ?_, ?_⟩
  · intro same
    cases unchanged.symm.trans ((congrArg spareByte same).trans changedByte)
  · intro out run
    have legal : Caller.External word.e permitted := fun _ _ _ _ ⟨_, reply⟩ => reply.2
    obtain ⟨result, live⟩ := laws.1 State (site permitted) x .ordinary boot legal valid out run
    refine ⟨result, ?_, ?_⟩
    · obtain ⟨_, _, _, _, due, _, _, _, owed, _⟩ := result
      cases due with
      | none => exact live.1 owed
      | some r =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, impossible, _⟩ := live.2 r owed
        cases impossible
    · obtain ⟨_, _, _, n, _, _, size, length, _⟩ := result
      have eq : n + 0 = 0 := length
      exact size.trans (congrArg some eq)

-- The version rule sees the original relation with both replies.
-- Project any chosen terminal state. It still exposes the initial
-- private image and the counter has not advanced. Recover the slot
-- with the installed reader. The local contract specifies no reader.
example {x z : State} {out : Out} (boot : word.e.initial word.q x)
    (past : Caller.Past word.e permitted x z)
    (last : word.e.tick z = .done (.returned out)) :
    Table.Outcome true word.c compareWords backend TableBytes.empty bytes none
      Plan.idle.q (site permitted) out ∧
    (site permitted).adapter.held out.callerMem = initialCache ∧
    word.visible x = 0 ∧ word.visible z = 0 ∧ ReturnsAt word.e 11 z ∧
    word.e.depth z = 1 ∧ Caller.ReturnSlot.plain word.e.program z = some out := by
  obtain ⟨d, history⟩ := laws.2
  have legal : Caller.External word.e permitted := fun _ _ _ _ ⟨_, r⟩ => r.2
  have valid : (Hit.history initialCache).Valid backend :=
    fun _ _ _ e => by cases e
  obtain ⟨result, _, held, zero, count, endAt, depth, slot⟩ :=
    history State (site permitted) x _ _ none none .ordinary
      (fun _ eq => by cases eq) (fun _ eq => by cases eq) valid boot legal
      (byHistory boot d two (log boot) bothChecked) z out past last
  exact ⟨result, held.2, zero, count, endAt, depth, slot _ .ordinary⟩

-- Reserve fresh allocation IDs in the service without changing any
-- caller allocation. The interpreter returns the same Out in both
-- runs. Only the private state distinguishes the two endpoints.
private noncomputable def reserve (x : State) : Option State := do
  let y ← resume x
  return { y with mem := { y.mem with nextAllocId := y.mem.nextAllocId + 4096 } }

private noncomputable def same (k : Bool) : Stub State :=
  mergeOnly word.e (if k then reserve else resume)

private noncomputable def hidden := ServiceBranches.choices word.e same

private theorem hiddenCheck (k : Bool) :
    check { word with f := same k } Direct.Calls.deleteWord = true := by
  cases k
  · exact wordCheck
  · redb_kernel_refl

private theorem hiddenLog {x : State} (boot : word.e.initial word.q x) (k : Bool) :
    Calls word.e (same k) normal [15] x := by
  have recd : record word.e (same k) word.q [15] = some normal := by
    cases k
    · exact wordRecord
    · redb_kernel_refl
  unfold record at recd
  rw [boot] at recd
  exact executed recd

-- Miscount only at the terminal state of the second reply. All
-- other reads and the private transaction image stay the same.
private noncomputable def shifted (x : State) : Nat :=
  match word.e.tick x with
  | .done (.returned _) => if x.mem.nextAllocId ≥ 4096 then 1 else 0
  | _ => word.visible x

private theorem endpoint {x : State} (boot : word.e.initial word.q x) (k : Bool) :
    ∃ z, Caller.Past word.e hidden x z ∧
      word.e.tick z = .done (.returned normal) ∧ shifted z = (if k then 1 else 0) := by
  have seen : (match word.e.boot word.q with
      | .ok y => ServiceBranches.countAtEnd word.e (same k) shifted 3600 y
      | .error _ => none) = some (if k then 1 else 0) := by
    cases k <;> redb_kernel_refl
  rw [boot] at seen
  exact ServiceBranches.counted (f := same) (k := k) (pos := shifted)
    (n := 3600) (hiddenLog boot k) .first seen

example :
    ∃ x d, word.e.initial word.q x ∧
      Table.FromHistory d true word.c Direct.Calls.insertWord Direct.Calls.deleteWord
        backend TableBytes.empty bytes none Plan.idle.q (site hidden) x
        (Hit.history initialCache) word.visible ∧
      (∀ z, (Hit.history initialCache).state (shifted z) =
        (Hit.history initialCache).state (word.visible z)) ∧
      (∃ y z, y ≠ z ∧ Caller.Past word.e hidden x y ∧ Caller.Past word.e hidden x z ∧
        word.e.tick y = .done (.returned normal) ∧
        word.e.tick z = .done (.returned normal) ∧ shifted y = 0 ∧ shifted z = 1) ∧
      ¬Table.FromHistory d true word.c Direct.Calls.insertWord Direct.Calls.deleteWord
        backend TableBytes.empty bytes none Plan.idle.q (site hidden) x
        (Hit.history initialCache) shifted := by
  obtain ⟨x, boot, _⟩ := replies
  obtain ⟨d, history⟩ := laws.2
  obtain ⟨y, plainPath, left, zero⟩ := endpoint boot false
  obtain ⟨z, second, last, one⟩ := endpoint boot true
  have diff : y ≠ z := by
    intro eq
    have bad : 0 = (1 : Nat) := zero.symm.trans ((congrArg shifted eq).trans one)
    cases bad
  refine ⟨x, d, boot, byHistory boot d same
    (fun k => ⟨normal, 15, hiddenLog boot k⟩) hiddenCheck,
    fun _ => rfl, ⟨y, z, diff, plainPath, second, left, last, zero, one⟩, ?_⟩
  intro changed
  have legal : Caller.External word.e hidden := fun _ _ _ _ ⟨_, r⟩ => r.2
  have valid : (Hit.history initialCache).Valid backend :=
    fun _ _ _ e => by cases e
  obtain ⟨_, _, _, _, count, _⟩ :=
    history State (site hidden) x _ _ none none .ordinary
      (fun _ eq => by cases eq) (fun _ eq => by cases eq) valid boot legal
      changed z normal second last
  have impossible : 1 = (0 : Nat) := one.symm.trans count
  cases impossible

-- Keeping the first reply while adding the second invalidates
-- the local contract. The original success cannot hide the new
-- return with the wrong cardinality.
example : Caller.External word.e either ∧
    ∃ x, word.e.initial word.q x ∧
      Run word.e either (.done (.returned normal)) x ∧
      Run word.e either (.done (.returned altered)) x ∧ ¬ fits either x := by
  obtain ⟨x, boot, first, second⟩ := both
  refine ⟨allowed, x, boot, first, second, ?_⟩
  intro valid
  obtain ⟨⟨_, _, _, n, _, _, size, length, _⟩, _⟩ :=
    laws.1 State (site either) x .ordinary boot allowed valid altered second
  have len : n + 0 = 0 := length
  have wrong : count altered = some n := size
  have actual := (Prod.mk.inj counts).2
  cases Option.some.inj (wrong.symm.trans actual)
  cases len

-- Use the same call and query as the checked destructor. Read the
-- live bytes from the resolved handle and compare the whole page
-- against the private image of the transaction left at that return.
private theorem hit : Table.Readback Hit.resolve Hit.db Hit.publicReturn
    (some (little 8 9)) := by
  obtain ⟨q, plan, _, ⟨⟨_, rule⟩, _⟩, _⟩ := tables.1 Hit.base _ backend
    (Direct.Example.Pages.validBackend true) TableExample.start Hit.supply
    Hit.key none TableExample.ready TableExample.room
  have eq : q = Hit.schedule := (plan (· = Hit.schedule)).mp
    (Or.inr (Hit.submit _ ⟨⟨Hit.schedule, some (.keep WriterPage.page 2)⟩, rfl, rfl⟩))
  subst q
  obtain ⟨x, ⟨start, _⟩, _, ⟨out, call⟩, _⟩ := Hit.exercise
  have same := (recordedOut Hit.sequence start.1 call).2
  have ok : Hit.task.Prepared Hit.method backend (Hit.history Hit.held) :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ e => by cases e), rfl⟩
  have localABI := fromWorker (w := Hit.task) (init := Hit.init) ok Hit.checked start.1
  have found := rule State TableExample.second.serviceCall x .ordinary
    start.1 (fun _ _ _ _ h => h.2) localABI out call
  rw [← same, ← Hit.fromService.1]
  exact found.2

private def due : Memory.Removal := ⟨WriterPage.page, 1, some 8⟩

example : Memory.live Hit.resolve Hit.publicReturn = some (some (little 8 9)) := by
  have debt : Memory.owed Hit.resolve Hit.publicReturn = some (some due) := by
    redb_kernel_refl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, handle, _, stored, selected,
    _, live⟩ := hit.2 _ debt
  apply live.mpr
  unfold Hit.resolve at handle
  dsimp only at handle
  split at handle
  · split at handle
    · have current := (Prod.mk.inj (Option.some.inj handle)).2
      have storedImage : Hit.image = _ := Option.some.inj stored
      rw [← current, storedImage]
      exact selected
    · cases handle
  · cases handle

-- Change the reported image only. Byte 28 belongs to a different
-- value. Byte 36 belongs to the returned value. Neither substitution
-- changes the private read, handle identity or deferred operation.
private noncomputable def substitute (i : Nat) : Memory.Pages :=
  { Hit.resolve with writable := fun m h =>
    (Hit.resolve.writable m h).map (fun x => (x.1, x.2.set i 7)) }

private noncomputable def observe (i : Nat) :=
  let a := substitute i
  let out := Hit.publicReturn
  (Memory.owed a out, Memory.value a Hit.db out, Memory.agrees a Hit.db out,
    Memory.live a out)

example : observe 28 =
    (some (some due), some (some (little 8 9)), false, some (some (little 8 9))) := by
  redb_kernel_refl

example : observe 36 =
    (some (some due), some (some (little 8 9)), false, some (some (little 8 7))) := by
  redb_kernel_refl

end EmptyEdit.ServiceChoices
