-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Nat.TakeDrop
import CallPush
import CallPop
import PlanSpec
import PublicationsSite
import ReturnSequential
import JumpMotion
import WrapperStoreSpec

namespace Update.Machine.ReturnBlocks
open Trusted.MirAst Trusted.MirSemantics
open Spec Dispatch TreeFlow Public Caller

variable {σ : Type} {e : Engine σ} {id pc : Nat} {x z : σ}
    {b : Direct.Instance} {m : Call.Method}

-- Use the frame at the end of Lead, even when earlier steps
-- executed storage markers. A nonempty lead has positive length.
private theorem atEnd {i : Nat} (lead : Lead e id pc i x z) :
    ∃ raw block, e.program.bodies[id]? = some raw ∧
      raw.basicBlocks[pc]? = some block ∧
      (block.terminator = .return_ → ReturnsAt e id z) ∧
      (∀ {target ops dst j}, block.terminator =
        .call target ops dst (some j) .unreachable →
        CallPush.Site e z target ops dst j) ∧
      i ≤ block.statements.length ∧ (block.statements = [] → x = z) := by
  induction lead with
  | stop here active body pos len =>
    obtain ⟨g, started, source, name, which, index⟩ := here
    cases Option.some.inj (started.symm.trans active)
    have raw := body
    simp only [activeFrameBody, source, name, standardIndex] at raw
    refine ⟨_, _, raw, pos, ?_, ?_, Nat.le_of_eq len.symm, fun _ => rfl⟩
    · intro ret
      exact ⟨_, _, _, started, source, name, body, by rw [which]; exact pos,
        index.trans len.symm, ret⟩
    intro target ops dst j call
    exact ⟨_, _, _, started, source, body, by rw [which]; exact pos,
      index.trans len.symm, call⟩
  | more _ _ _ _ ih =>
    obtain ⟨raw, block, body, pos, ret, call, le, _⟩ := ih
    refine ⟨raw, block, body, pos, ret, call, Nat.le_of_succ_le le, ?_⟩
    intro empty
    rw [empty] at le
    exact False.elim (Nat.not_succ_le_zero _ le)

private theorem checkedAt {blocks : List BasicBlock} {bb : BasicBlock}
    {test : BasicBlock → Bool} (ok : blocks.all test = true)
    (pos : blocks[pc]? = some bb) : test bb = true := by
  induction blocks generalizing pc with
  | nil => cases pos
  | cons head rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      cases Option.some.inj pos
      exact ok.1
    | succ n => exact ih (pc := n) ok.2 pos

-- The continuation of the one mutable call starts a closed suffix.
-- Every successor stays inside it and no call there edits the tree.
def Suffix (l : Call.Layer) (first : Nat) :=
  (l.body.basicBlocks.drop first).all (fun bb =>
    wrapperOp bb.terminator && staysPast l.target first bb.terminator) = true

-- Up to the call that can edit the tree, only deterministic jumps
-- and passive calls can advance a wrapper. No return value or
-- post-edit header is needed to identify its destination.
inductive Before (m : Call.Method) (l : Call.Layer) : Nat → Regs → Prop where
  | target {pc s t args dst j} :
    step l.body pc s = some (t, .invoke l.target args dst j) →
    WrapperStore.Destination t dst → Suffix l j → Before m l pc s
  | jump {pc s t j} :
    step l.body pc s = some (t, .jump j) →
    Before m l j t → Before m l pc s
  | other {pc s t name args dst j v edit} :
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    Before m l j (resumeAt t dst v edit) → Before m l pc s

def Entry (m : Call.Method) (l : Call.Layer) :=
  Before m l 0 (frame l.owner m.before m.args)

variable {τ : Type} {a : Adapter σ τ} {l : Call.Layer} {input : σ → Prop}
    {s t : Regs} {args : List Data} {dst j : Nat}

private theorem reached {due} (init : Entry m l)
    (path : Seen e a id m l input pc s due x) : due = true → Before m l pc s := by
  induction path with
  | first => exact fun _ => init
  | jump _ op _ _ ih =>
    intro on
    cases ih on with
    | target act | other act => rw [act] at op; cases op
    | jump act after =>
      rw [act] at op
      cases op
      exact after
  | other _ op ne call _ _ ih =>
    intro on
    cases ih on with
    | jump act => rw [act] at op; cases op
    | target act =>
      rw [act] at op
      cases op
      exact False.elim (ne rfl)
    | other act _ got after =>
      rw [act] at op
      cases op
      rw [got] at call
      cases call
      exact after
  | back => intro bad; cases bad

theorem Entry.destination (init : Entry m l)
    (path : Seen e a id m l input pc s true x)
    (op : step l.body pc s = some (t, .invoke l.target args dst j)) :
    WrapperStore.Destination t dst ∧ Suffix l j := by
  cases reached init path rfl with
  | jump act => rw [act] at op; cases op
  | target act place suffix =>
    rw [act] at op
    cases op
    exact ⟨place, suffix⟩
  | other act ne =>
    rw [act] at op
    cases op
    exact False.elim (ne rfl)

private theorem forwardAt {floor out} (suffix : Suffix l floor)
    (within : floor ≤ pc) (op : step l.body pc s = some (t, out)) :
    ∃ term, Route t term out ∧ staysPast l.target floor term = true := by
  cases pos : l.body.basicBlocks[pc]? with
  | none =>
    unfold Dispatch.step at op
    rw [pos] at op
    cases op
  | some bb =>
    have ok := checkedAt (pc := pc - floor) (bb := bb) suffix (by
      rw [List.getElem?_drop, Nat.add_sub_of_le within, pos])
    rw [Bool.and_eq_true] at ok
    exact ⟨_, follows pos ok.1 op, ok.2⟩

private theorem later {due} (init : Entry m l)
    (path : Seen e a id m l input pc s due x) :
    due = false → ∃ floor, Suffix l floor ∧ floor ≤ pc := by
  induction path with
  | first => intro bad; cases bad
  | jump _ op _ _ ih =>
    intro done
    obtain ⟨floor, suffix, bound⟩ := ih done
    obtain ⟨_, flow, ok⟩ := forwardAt suffix bound op
    exact ⟨floor, suffix, flow.2 _ _ ok⟩
  | other _ op _ _ _ _ ih =>
    intro done
    obtain ⟨floor, suffix, bound⟩ := ih done
    obtain ⟨_, flow, ok⟩ := forwardAt suffix bound op
    exact ⟨floor, suffix, (callPast flow ok).2⟩
  | back before op =>
    intro _
    exact ⟨_, (init.destination before op).2, Nat.le_refl _⟩

theorem Entry.single {due} (init : Entry m l)
    (path : Seen e a id m l input pc s due x)
    (op : step l.body pc s = some (t, .invoke l.target args dst j)) :
    due = true := by
  cases due with
  | true => rfl
  | false =>
    obtain ⟨_, suffix, bound⟩ := later init path rfl
    obtain ⟨_, flow, ok⟩ := forwardAt suffix bound op
    exact False.elim ((callPast flow ok).1 rfl)

theorem Entry.finished {due v} (init : Entry m l)
    (path : Seen e a id m l input pc s due x)
    (op : step l.body pc s = some (t, .done v)) : due = false := by
  cases due with
  | false => rfl
  | true =>
    cases reached init path rfl with
    | jump act | target act | other act => rw [act] at op; cases op

private theorem putEntry {fixed c before k v} :
    let m := Call.put fixed c before k v
    Entry m m.outer ∧ Entry m m.inner := by
  constructor
  · cases fixed <;>
      exact .other rfl (by intro eq; cases eq) rfl
        (.target rfl ⟨by decide, .inr rfl⟩ rfl)
  · cases fixed <;>
      exact .other rfl (by intro eq; cases eq) rfl (.jump rfl
        (.other rfl (by intro eq; cases eq) rfl
          (.jump rfl (.target rfl ⟨by decide, .inl rfl⟩ rfl))))

private theorem cutEntry {fixed c before k} :
    let m := Call.cut fixed c before k
    Entry m m.outer ∧ Entry m m.inner := by
  constructor
  · cases fixed <;>
      exact .other rfl (by intro eq; cases eq) rfl
        (.target rfl ⟨by decide, .inr rfl⟩ rfl)
  · cases fixed <;>
      exact .other rfl (by intro eq; cases eq) rfl
        (.jump rfl (.target rfl ⟨by decide, .inl rfl⟩ rfl))

structure Wrapper (e : Engine σ) (id : Nat) (m : Call.Method)
    (l : Call.Layer) : Prop where
  entry : Entry m l
  motion : CallPush.Law e
  pop : CallPop.Law e
  privateChild : CallPush.Internal e l.target
  jump : ∀ {h pc x z s t j}, step l.body pc s = some (t, .jump j) →
    Lead e id pc 0 x z →
    (∀ y, e.tick z = .step y →
      checkSwitch e l.body.basicBlocks pc z t = true ∨
        e.depth y = e.depth z ∧ Here e id j 0 y) →
    Moves e h z fun y => e.tick z = .step y ∧ e.depth y = e.depth z ∧ Here e id j 0 y
  call : ∀ {pc x z s t name args dst j},
    step l.body pc s = some (t, .invoke name args dst j) →
    Lead e id pc 0 x z → ∃ ops, CallPush.Site e z name ops ⟨dst, []⟩ j ∧
      ∀ {h last}, ReturnsAt e name last → parked e id pc dst j last = true →
        Moves e h last fun w => e.tick last = .step w ∧
          e.depth last = e.depth w + 1 ∧ Here e id j 0 w
  close : ∀ {pc x z s t v}, step l.body pc s = some (t, .done v) →
    Lead e id pc 0 x z → ReturnsAt e id z ∧ WrapperStore.lastBlock l.body pc = true

structure Worker (e : Engine σ) (id : Nat) (b : Direct.Instance) : Prop where
  push : CallPush.Law e
  pop : CallPop.Law e
  motion : Jump.Law e
  close : ∀ {pc x z s t v root},
    Direct.step b.code pc s = some (t, .done v root) → Lead e id pc 0 x z →
    ReturnsAt e id z ∧ b.code[pc]? = some ⟨[], .return_⟩ ∧ x = z
  advance : ∀ {h c effect pc x z s t op es ds j u tail rest},
    Direct.step b.code pc s = some (t, op) →
    Take c effect t op es ds j u tail rest → Lead e id pc 0 x z →
    Stays e h z
  jump : ∀ {h pc x z y path s t op j}, Direct.step b.code pc s = some (t, op) →
    WorkerRoute.targetOf op = some j → Lead e id pc 0 x z → workerSwitch e z t = true →
    Segment e h (e.depth z) z y path → Here e id j 0 y

structure Checked (e : Engine σ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) : Prop where
  outer : Wrapper e id m m.outer
  inner : Wrapper e m.outer.target m m.inner
  worker : Worker e m.inner.target b

-- A wrapper can end other lifetimes at its return. Workers have
-- to return immediately since the version and root are read on entry.
def wrapperReturn (bb : BasicBlock) :=
  wrapperOp bb.terminator && match bb.terminator with
  | .return_ => bb.statements.all WrapperStore.cleanup
  | _ => true

def workerReturn (bb : BasicBlock) :=
  match bb.terminator with
  | .return_ => bb.statements.isEmpty && !bb.cleanup
  | _ => true

private theorem wrapper {l : Call.Layer} (installed : CodeAt e id l.body)
    (motion : CallPush.Law e) (pops : CallPop.Law e)
    (moving : Stack.Continuing e) (jumps : Jump.Law e)
    (internal : CallPush.Internal e l.target)
    (enter : Entry m l) (clean : l.body.basicBlocks.all wrapperReturn = true) :
    Wrapper e id m l := by
  refine ⟨enter, motion, pops, internal, ?_, ?_, ?_⟩
  · intro h pc x z s t j step lead
    obtain ⟨raw, equal, blocks⟩ := installed
    obtain ⟨body, bb, same, atPc, _⟩ := atEnd lead
    cases Option.some.inj (same.symm.trans equal)
    have valid := atPc
    rw [blocks] at valid
    have ok := (Bool.and_eq_true _ _).mp (checkedAt clean valid)
    have result := Jump.moves (h := h) jumps moving lead same atPc
      (follows valid ok.1 step).1
    rw [blocks] at result
    exact result
  · intro pc x z s t name args dst j step lead
    obtain ⟨raw, equal, blocks⟩ := installed
    obtain ⟨body, bb, same, atPc, _, atCall, _⟩ := atEnd lead
    cases Option.some.inj (same.symm.trans equal)
    have index := atPc
    rw [blocks] at atPc
    have ok := (Bool.and_eq_true _ _).mp (checkedAt clean atPc)
    obtain ⟨ops, call⟩ := follows atPc ok.1 step
    exact ⟨ops, atCall call, fun done kept =>
      CallPop.moves pops done kept same index call⟩
  intro pc x z s t v step lead
  obtain ⟨raw, equal, blocks⟩ := installed
  obtain ⟨body, bb, same, atPc, endingAt, _⟩ := atEnd lead
  cases Option.some.inj (same.symm.trans equal)
  rw [blocks] at atPc
  have h := checkedAt clean atPc
  rw [wrapperReturn, Bool.and_eq_true] at h
  have ending : bb.terminator = .return_ := follows atPc h.1 step
  refine ⟨endingAt ending, ?_⟩
  obtain ⟨_, ok⟩ := h
  rw [ending] at ok
  rw [WrapperStore.lastBlock, atPc]
  change (match bb.terminator with
    | .return_ => bb.statements.all WrapperStore.cleanup
    | _ => false) = true
  rw [ending]
  exact ok

-- Every successful step requires the complete projection to have
-- succeeded. Recover the projected instruction at this same index.
private theorem converted {α β : Type} {f : α → Option β} {xs : List α}
    {ys : List β} {a : α} (all : Direct.Calls.convert f xs = some ys)
    (atPc : xs[pc]? = some a) : ∃ b, f a = some b ∧ ys[pc]? = some b := by
  induction xs generalizing ys pc with
  | nil => cases atPc
  | cons h tail ih =>
    rw [Direct.Calls.convert] at all
    split at all
    · rename_i head rest got more
      cases all
      cases pc with
      | zero =>
        cases Option.some.inj atPc
        exact ⟨_, got, rfl⟩
      | succ n => exact ih (pc := n) (ys := rest) more atPc
    · cases all

-- Check both directions. A return in the decoded program must
-- identify a raw return, and a transfer with a successor must not.
def aligned (bb : BasicBlock) (k : Direct.End) :=
  match k with
  | .return_ =>
    match bb.terminator with
    | .return_ => workerReturn bb
    | _ => false
  | _ => match bb.terminator with
    | .return_ => false
    | _ => true

private def project (fixed : Bool) (bb : BasicBlock) :=
  let ports := if fixed then wordPorts else bytePorts
  let op := Dispatch.relocate (fun i => port i ports) bb.terminator
  Direct.Calls.block (!fixed) { bb with terminator := op }

-- Refuse a failed projection even for a block the run does not use.
def site (fixed : Bool) (bb : BasicBlock) :=
  match project fixed bb with
  | none => false
  | some op => aligned bb op.exit && WorkerRoute.accepts bb.terminator op.exit

private def checked (e : Engine σ) (fixed : Bool) (id : Nat) :=
  match e.program.bodies[id]? with
  | none => false
  | some raw => raw.basicBlocks.all (site fixed)

private theorem decoded {fixed : Bool} (installed : Matches e fixed id b)
    (check : checked e fixed id = true) {body : Body} {bb : BasicBlock}
    {s t op} (active : e.program.bodies[id]? = some body)
    (pos : body.basicBlocks[pc]? = some bb)
    (step : Direct.step b.code pc s = some (t, op)) :
    ∃ k, b.code[pc]? = some k ∧ project fixed bb = some k ∧
      aligned bb k.exit = true ∧ WorkerRoute.accepts bb.terminator k.exit = true := by
  obtain ⟨raw, same, rfl⟩ := installed
  cases Option.some.inj (active.symm.trans same)
  rw [checked, active] at check
  have h := checkedAt check pos
  unfold Direct.step at step
  dsimp only [controller, Direct.Calls.fromBody, Dispatch.renumber] at step ⊢
  generalize eq : Direct.Calls.convert _ _ = code at step ⊢
  cases code with
  | none => cases step
  | some blocks =>
    obtain ⟨k, link, loc⟩ := converted (pc := pc) eq (by
      rw [List.getElem?_map, pos]
      rfl)
    refine ⟨k, loc, link, ?_⟩
    dsimp only [site, project] at h
    rw [link, Bool.and_eq_true] at h
    exact h

private theorem worker {fixed : Bool} (installed : Matches e fixed id b)
    (moving : Stack.Continuing e) (jumps : Jump.Law e)
    (push : CallPush.Law e) (pop : CallPop.Law e)
    (check : checked e fixed id = true) : Worker e id b := by
  refine ⟨push, pop, jumps, ?_, ?_, ?motion⟩
  case motion =>
    intro h pc x z y path s t op j step edge lead read seg
    obtain ⟨body, bb, active, pos, _⟩ := atEnd lead
    obtain ⟨k, loc, _, _, linked⟩ := decoded installed check active pos step
    rw [Direct.step, loc] at step
    dsimp only [bind, Option.bind] at step
    cases instr : Direct.instructions s k.code with
    | none => rw [instr] at step; cases step
    | some regs =>
      rw [instr] at step
      exact Jump.chosen jumps moving lead active pos
        (WorkerRoute.jump linked step edge) read seg
  · intro pc x z s t v root step lead
    obtain ⟨body, bb, active, pos, atExit, _, _, stay⟩ := atEnd lead
    obtain ⟨op, loc, link, h, _⟩ := decoded installed check active pos step
    have done := Publications.returns step
    rw [loc] at done
    rw [Option.some.inj done, aligned] at h
    split at h
    · rename_i ending
      simp only [workerReturn, ending, Bool.and_eq_true, List.isEmpty_iff,
        Bool.not_eq_true'] at h
      refine ⟨atExit ending, ?_, stay h.1⟩
      simp only [project, h.1, h.2, ending] at link
      exact loc.trans link.symm
    · cases h
  intro h c effect pc x z s t op es ds j u tail rest step take lead
  obtain ⟨body, bb, active, pos, _⟩ := atEnd lead
  obtain ⟨k, loc, _, same, _⟩ := decoded installed check active pos step
  apply Stack.stays moving lead active pos
  intro ret
  have ending : k.exit = .return_ := by
    cases exit : k.exit <;> first
      | rfl
      | simp only [aligned, exit, ret] at same; cases same
  rw [Direct.step, loc] at step
  dsimp only [bind, Option.bind] at step
  cases instr : Direct.instructions s k.code with
  | none => rw [instr] at step; cases step
  | some regs =>
    rw [instr] at step
    change Direct.exit regs k.exit = some (t, op) at step
    rw [ending, Direct.exit] at step
    cases val : regs 0 <;> cases root : regs 1000 <;>
      rw [val, root] at step <;> cases step <;> cases take

private theorem checkedFrames (loaded : Installed e id m b)
    (motion : CallPush.Law e) (pops : CallPop.Law e)
    (moving : Stack.Continuing e) (jumps : Jump.Law e)
    (helpers : CallPush.Internal e m.outer.target ∧
      CallPush.Internal e m.inner.target)
    (start : Entry m m.outer ∧ Entry m m.inner)
    (outer : m.outer.body.basicBlocks.all wrapperReturn = true)
    (inner : m.inner.body.basicBlocks.all wrapperReturn = true)
    (ok : checked e m.fixed m.inner.target = true) : Checked e id m b :=
  ⟨wrapper loaded.2.1 motion pops moving jumps helpers.1 start.1 outer,
    wrapper loaded.2.2.1 motion pops moving jumps helpers.2 start.2 inner,
    worker loaded.2.2.2 moving jumps motion pops ok⟩

theorem put {fixed c before k v} (actual : Plan.Installed (insertId fixed) e)
    (loaded : Installed e (insertId fixed) (Call.put fixed c before k v) b) :
    Checked e (insertId fixed) (Call.put fixed c before k v) b := by
  have entries := putEntry (fixed := fixed) (c := c) (before := before) (k := k) (v := v)
  have motion : CallPush.Law e := CallPush.installed actual
  have moving : Stack.Continuing e := Stack.continuing actual
  have jumps : Jump.Law e := Jump.installed actual
  have pops : CallPop.Law e := CallPop.installed actual
  cases actual <;> cases fixed <;>
    exact checkedFrames loaded motion pops moving jumps ⟨rfl, rfl⟩ entries rfl rfl rfl

theorem cut {fixed c before k} (actual : Plan.Installed (removeId fixed) e)
    (loaded : Installed e (removeId fixed) (Call.cut fixed c before k) b) :
    Checked e (removeId fixed) (Call.cut fixed c before k) b := by
  have entries := cutEntry (fixed := fixed) (c := c) (before := before) (k := k)
  have motion : CallPush.Law e := CallPush.installed actual
  have moving : Stack.Continuing e := Stack.continuing actual
  have jumps : Jump.Law e := Jump.installed actual
  have pops : CallPop.Law e := CallPop.installed actual
  cases actual <;> cases fixed <;>
    exact checkedFrames loaded motion pops moving jumps ⟨rfl, rfl⟩ entries rfl rfl rfl

end Update.Machine.ReturnBlocks
