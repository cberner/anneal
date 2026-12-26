-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Panic
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Known
public import Anneal.EquivV2.Leave
public import Anneal.EquivV2.Lost
public import Anneal.EquivV2.Passed
public import Anneal.EquivV2.Solo

public section

/-!
# Calls that one side makes alone (`Anneal.EquivV2.Alone`)

A body can enter a small body that it calls while the other side waits. The
table then describes the locals of the called body, and of the bodies that wait
for it. `cross` enters or leaves a call, and `cross_ok` proves it.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A call that one side makes alone. The body `callee` runs. Its result, of
type `d`, goes to local `k` of the body that waits for it, which then goes on at
block `t`. `σ` describes the locals of the body that waits. -/
structure Alone where
  callee : Body
  d : MirTy
  k : LocalId
  t : BasicBlockId
  σ : List Loc

/-- One side of a comparison: the calls that it makes alone, the innermost one
first, and where the innermost body is. -/
structure Side where
  calls : List Alone
  cur : Cur

/-- The innermost body moved to `c`. -/
@[expose] def Side.to (s : Side) (c : Cur) : Side := ⟨s.calls, c⟩

/-- `s`, with `knownLoc` for the locals of the innermost body. -/
@[expose] noncomputable def Side.known (s : Side) (es : List Entry) : Side :=
  match s.cur with
  | .enter t σ => s.to (.enter t (σ.map (knownLoc es)))
  | .run bb rest σ => s.to (.run bb rest (σ.map (knownLoc es)))

/-- The innermost body, if `a` made the calls. -/
@[expose] def running (a : Body) : List Alone → Body
  | [] => a
  | c :: _ => c.callee

/-- Whether a body never takes the address of a local, so that its locals stay
out of memory. -/
@[expose] def noAddresses (body : Body) : Bool :=
  body.basicBlocks.all (fun bb => bb.statements.all (fun stmt =>
    match stmt with
    | .assign _ (.ref _ pl) | .assign _ (.addressOf _ pl) =>
      match pl.projection with
      | .deref :: _ => true
      | _ => false
    | _ => true))

/-- Whether all paths from block `t` end after at most `fuel` blocks, and
`callee` holds for the bodies that they call. Only if `branches` holds may there
be more than one path. -/
@[expose] noncomputable def pathsEnd (branches : Bool) (callee : DefId → Bool)
    (bbs : List BasicBlock) : Nat → BasicBlockId → Bool
  | 0, _ => false
  | fuel + 1, t =>
    match nth bbs t with
    | none => false
    | some bb =>
      match bb.terminator with
      | .goto t | .assert _ _ _ t _ | .drop _ t _
      | .coreCall _ _ _ (some t) _ => pathsEnd branches callee bbs fuel t
      | .call f _ _ (some t) _ =>
        callee f && pathsEnd branches callee bbs fuel t
      | .switchInt _ targets =>
        branches && (pathsEnd branches callee bbs fuel targets.otherwise &&
          targets.branches.all (fun q => pathsEnd branches callee bbs fuel q.2))
      | .return_ | .unreachable | .coreCall _ _ _ none _ => true
      | _ => false

/-- Whether one side should run a body alone. This bounds the work of a
comparison. Soundness does not depend on it. -/
@[expose] noncomputable def short (code : List Body) (branches : Bool) :
    Nat → DefId → Bool
  | 0, _ => false
  | depth + 1, f =>
    match nth code f with
    | some body => noAddresses body &&
        pathsEnd branches (short code branches depth) body.basicBlocks 12 0
    | none => false

/-- The entry of the value that a body returns, if its locals are not in
memory. -/
@[expose] noncomputable def leaveAlone (es : List Entry) (σ : List Loc) :
    Option Nat :=
  match entryOf es σ 0, inMem es σ with
  | some (n, e), some [] => match e.mem with | true => none | false => some n
  | _, _ => none

/-- Enter or leave a call on one side alone. -/
@[expose] noncomputable def cross (ps : PanicStrategy) (code : List Body)
    (branches : Bool) (a : Body) (es : List Entry) (s : Side) :
    Option (List Entry × Side) :=
  match s.cur with
  | .run bb [] σ =>
    match bb.terminator with
    | .call f ops dst (some t) uw =>
      match AutoV2.unwindOk ps uw && short code branches 4 f, nth code f,
          prepCall (running a s.calls).locals es σ ops dst with
      | true, some cb, some (as, d, σ') =>
        match cb.vtables, enterAlone es cb as with
        | [], some (es', τ) =>
          some (es', ⟨⟨cb, d, dst.localId, t, σ'⟩ :: s.calls, .enter 0 τ⟩)
        | _, _ => none
      | _, _, _ => none
    | .return_ =>
      match s.calls, leaveAlone es σ with
      | c :: calls, some n =>
        some (es, ⟨calls, .enter c.t (putAt c.k (.at n) c.σ)⟩)
      | _, _ => none
    | _ => none
  | _ => none

/-- The caller `c` of the frame `f` waits for a result of type `d` in local `k`,
and then goes on at block `t`. -/
structure WaitsAt (p : Program) (body : Body) (f c : FrameState) (k : LocalId)
    (t : BasicBlockId) (d : MirTy) (es : List Entry) (σ : List Loc)
    (ρ : List LocalSlot) : Prop where
  code : activeFrameBody p c = some body
  term : ∃ bb callee args uw,
    Trusted.MirSemantics.getElem? body.basicBlocks c.blockIdx = some bb ∧
      bb.terminator = .call callee args ⟨k, []⟩ (some t) uw
  dst : f.retDst? = some ⟨k, []⟩
  target : f.retTarget? = some t
  ty : Trusted.MirSemantics.getElem? body.locals k = some d
  slot : ∃ o, Trusted.MirSemantics.getElem? c.locals k = some (.immediate o)
  tracks : Tracks body.locals c.locals σ (tysOf es) ρ

/-- The frames `f :: cs` run the calls that `a` made alone, and then `a`, whose
frame returns to the same place as `g` and has the callers `ds`. -/
@[expose] def Nested (p : Program) (a : Body) (es : List Entry)
    (ρ : List LocalSlot) : List Alone → FrameState → List FrameState →
      FrameState → List FrameState → Prop
  | [], f, cs, g, ds => SameRet g f ∧ cs = ds
  | _ :: _, _, [], _, _ => False
  | c :: calls, f, f' :: cs, g, ds =>
    (WaitsAt p (running a calls) f f' c.k c.t c.d es c.σ ρ ∧
      LeavesOnPanic p f' ∧ (running a calls).vtables = [] ∧
      Trusted.MirSemantics.getElem? c.callee.locals 0 = some c.d) ∧
    Nested p a es ρ calls f' cs g ds

/-- `s` describes the frames `f :: cs`, down to the callers `ds` of the body
`a`. -/
structure Side.Ok (p : Program) (a : Body) (es : List Entry)
    (ρ : List LocalSlot) (f : FrameState) (cs : List FrameState)
    (g : FrameState) (ds : List FrameState) (s : Side) : Prop where
  cur : s.cur.Ok p (running a s.calls) es ρ f
  nest : Nested p a es ρ s.calls f cs g ds
  noVt : (running a s.calls).vtables = []

section
variable {p : Program} {a body : Body} {es es' : List Entry}
  {ρ ρ' : List LocalSlot} {f f' g : FrameState} {cs ds : List FrameState}
  {s : Side} {cm : CallerMemory} {m : MemoryState}

theorem SameRet.refl (f : FrameState) : SameRet f f := ⟨rfl, rfl⟩

theorem SameRet.trans {f₁ f₂ f₃ : FrameState} (h : SameRet f₁ f₂)
    (h' : SameRet f₂ f₃) : SameRet f₁ f₃ :=
  ⟨h'.dst.trans h.dst, h'.target.trans h.target⟩

theorem WaitsAt.same {c : FrameState} {k : LocalId} {t : BasicBlockId}
    {d : MirTy} {σ : List Loc} (h : WaitsAt p body f c k t d es σ ρ)
    (hS : SameRet f f') : WaitsAt p body f' c k t d es σ ρ :=
  ⟨h.code, h.term, hS.dst.trans h.dst, hS.target.trans h.target, h.ty, h.slot,
    h.tracks⟩

theorem WaitsAt.grow {c : FrameState} {k : LocalId} {t : BasicBlockId}
    {d : MirTy} {σ : List Loc} (h : WaitsAt p body f c k t d es σ ρ)
    (hT : Grows (tysOf es) (tysOf es')) (hR : Grows ρ ρ') :
    WaitsAt p body f c k t d es' σ ρ' :=
  ⟨h.code, h.term, h.dst, h.target, h.ty, h.slot, h.tracks.grow hT hR⟩

theorem Nested.same : ∀ {calls : List Alone} {cs : List FrameState}
    {f f' : FrameState}, Nested p a es ρ calls f cs g ds → SameRet f f' →
      Nested p a es ρ calls f' cs g ds
  | [], _, _, _, h, hS => ⟨h.1.trans hS, h.2⟩
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, _, _, h, hS => ⟨⟨h.1.1.same hS, h.1.2⟩, h.2⟩

theorem Nested.grow (hT : Grows (tysOf es) (tysOf es')) (hR : Grows ρ ρ') :
    ∀ {calls : List Alone} {cs : List FrameState} {f : FrameState},
      Nested p a es ρ calls f cs g ds → Nested p a es' ρ' calls f cs g ds
  | [], _, _, h => h
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _, h => ⟨⟨h.1.1.grow hT hR, h.1.2⟩, h.2.grow hT hR⟩

theorem Nested.leaves (hD : ∀ c, c ∈ ds → LeavesOnPanic p c) :
    ∀ {calls : List Alone} {cs : List FrameState} {f : FrameState},
      Nested p a es ρ calls f cs g ds → ∀ c, c ∈ cs → LeavesOnPanic p c
  | [], _, _, h, c, hc => hD c (h.2 ▸ hc)
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, f' :: cs, _, h, c, hc => by
    cases hc with
    | head => exact h.1.2.1
    | tail _ hc => exact Nested.leaves hD h.2 c hc

theorem Side.Ok.grow (h : s.Ok p a es ρ f cs g ds)
    (hT : Grows (tysOf es) (tysOf es')) (hR : Grows ρ ρ') :
    s.Ok p a es' ρ' f cs g ds :=
  ⟨h.cur.grow hT hR, h.nest.grow hT hR, h.noVt⟩

/-- The innermost body goes on. -/
theorem Side.Ok.goes (h : s.Ok p a es ρ f cs g ds) {c : Cur}
    (hc : c.Ok p (running a s.calls) es' ρ' f') (hS : SameRet f f')
    (hT : Grows (tysOf es) (tysOf es')) (hR : Grows ρ ρ') :
    (s.to c).Ok p a es' ρ' f' cs g ds :=
  ⟨hc, (h.nest.same hS).grow hT hR, h.noVt⟩

theorem Side.Ok.known (hT : TableOk [] m es ρ) (h : s.Ok p a es ρ f cs g ds) :
    (s.known es).Ok p a es ρ f cs g ds := by
  exact match s, h with
  | ⟨_, .enter _ _⟩, h =>
    ⟨⟨h.cur.1, h.cur.2.1, h.cur.2.2.1, h.cur.2.2.2.known hT⟩, h.nest, h.noVt⟩
  | ⟨_, .run _ _ _⟩, h => ⟨⟨h.cur.1, h.cur.2.known hT⟩, h.nest, h.noVt⟩

theorem prepCall_inv {tys : List MirTy} {σ σ' : List Loc}
    {ops as : List Operand} {dst : Place} {d : MirTy}
    (h : prepCall tys es σ ops dst = some (as, d, σ')) :
    dst = ⟨dst.localId, []⟩ ∧
      ∃ js, rnArgs (renOf es σ) ops = some (as, js) := by
  exact match dst, h with
  | ⟨_, _ :: _⟩, h => nomatch h
  | ⟨k, []⟩, h => by
    refine ⟨rfl, ?_⟩
    unfold prepCall at h
    dsimp only at h
    cases h1 : nth tys k with
    | none => rw [h1] at h; injection h
    | some d' =>
      cases h2 : rnArgs (renOf es σ) ops with
      | none => rw [h1, h2] at h; injection h
      | some q =>
        exact match q, h2 with
        | (as', js), h2 => by
          rw [h1, h2] at h
          dsimp only at h
          cases h3 : nth (takeOut js σ) k with
          | none => rw [h3] at h; injection h
          | some l =>
            rw [h3] at h
            dsimp only at h
            cases h4 : isOpen es l with
            | false => rw [h4] at h; injection h
            | true =>
              rw [h4] at h
              injection h with h
              injection h with h _
              subst h
              exact ⟨js, rfl⟩

/-- The step into a call. -/
theorem enter_ok {calls : List Alone} {bb : BasicBlock} {σ σ' τ : List Loc}
    {fn : DefId} {ops as : List Operand} {dst : Place} {t : BasicBlockId}
    {uw : UnwindAction} {cb : Body} {d : MirTy}
    (ht : bb.terminator = .call fn ops dst (some t) uw)
    (huw : AutoV2.unwindOk p.panicStrategy uw = true)
    (hcb : Trusted.MirSemantics.getElem? p.bodies fn = some cb)
    (hP : prepCall (running a calls).locals es σ ops dst = some (as, d, σ'))
    (hVt : cb.vtables = []) (hE : enterAlone es cb as = some (es', τ))
    (hT : TableOk [] m es ρ)
    (h : (Side.mk calls (.run bb [] σ)).Ok p a es ρ f cs g ds)
    (hN : NoFault p ⟨f :: cs, cm, m⟩) :
    ∃ ρ' f' cs', evalStepV2 p ⟨f :: cs, cm, m⟩ =
        .step ⟨f' :: cs', cm, m⟩ ∧
      TableOk [] m es' ρ' ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' ∧
      (Side.mk (⟨cb, d, dst.localId, t, σ'⟩ :: calls) (.enter 0 τ)).Ok p a es'
        ρ' f' cs' g ds := by
  have hA := h.cur.1.term
  have hTr := h.cur.2
  have hInv := prepCall_inv hP
  rw [hInv.1] at ht hP
  exact match call_inv hA ht hN with
  | ⟨cb', args, ls1, m1, d', hC⟩ => by
    have h1 := hC.code
    rw [hcb] at h1
    injection h1 with h1
    subst h1
    exact match prepCall_ok hT hTr hP hC.passed, hInv.2 with
    | ⟨hm, hTy, _, hTr', hO⟩, ⟨js, hRn⟩ => by
      subst hm
      have hReads := args_reads (fun h1 h2 => hTr.sees hT h1 h2) hRn hC.passed
      have hD := hC.dst
      rw [hTy] at hD
      injection hD with hD
      subst hD
      exact match enterAlone_ok hE hT hReads hC.typed hC.check with
      | ⟨ρ', hNx⟩ => by
        refine ⟨ρ', _, _, hC.step, hNx.ok, hNx.tys, hNx.slots,
          ⟨hC.code, rfl, rfl, hNx.tracks⟩,
          ⟨⟨⟨hA.code, ⟨bb, _, _, _, hA.block, ht⟩, rfl, rfl, hTy, hO,
              hTr'.grow hNx.tys hNx.slots⟩,
            ⟨_, bb, _, _, _, _, uw, hA.code, hA.block, ht, huw⟩, h.noVt,
            hC.ret⟩, ?_⟩, hVt⟩
        exact (h.nest.same (f' := { f with locals := ls1 }) ⟨rfl, rfl⟩).grow
          hNx.tys hNx.slots

/-- What `leaveAlone` says about the returned value is true. -/
theorem leaveAlone_ok {vt : List VTableDesc} {tys : List MirTy}
    {ls : List LocalSlot} {σ : List Loc} {n : Nat} (hT : TableOk vt m es ρ)
    (hTr : Tracks tys ls σ (tysOf es) ρ) (h : leaveAlone es σ = some n) :
    memSlots ls = [] ∧ ∃ t v, Trusted.MirSemantics.getElem? tys 0 = some t ∧
      Trusted.MirSemantics.getElem? (tysOf es) n = some t ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some v)) ∧
      Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) := by
  unfold leaveAlone at h
  cases he : entryOf es σ 0 with
  | none => rw [he] at h; injection h
  | some q =>
    cases hm : inMem es σ with
    | none => rw [he, hm] at h; injection h
    | some ns =>
      cases ns with
      | cons n' ns => rw [he, hm] at h; injection h
      | nil =>
        exact match q, he with
        | (n', e), he => by
          rw [he, hm] at h
          dsimp only at h
          cases hM : e.mem with
          | true => rw [hM] at h; injection h
          | false =>
            rw [hM] at h
            injection h with h
            subst h
            refine ⟨map_some_inj (inMem_ok hT hTr.len
              (fun hk => slotFits hTr hk) hm), ?_⟩
            exact match hTr.entry hT he with
            | ⟨s, h1, h2, h3, h4⟩ => by
              unfold Entry.Ok at h4
              rw [hM] at h4
              exact match h4 with
              | ⟨v, h5, _⟩ => by
                subst h5
                exact ⟨e.ty, v, h1, tysOf_get (entryOf_inv he).2, h2, h3⟩

/-- The step out of a call. -/
theorem leave_ok {c : Alone} {calls : List Alone} {bb : BasicBlock}
    {σ : List Loc} {n : Nat} (ht : bb.terminator = .return_)
    (hL : leaveAlone es σ = some n) (hT : TableOk [] m es ρ)
    (h : (Side.mk (c :: calls) (.run bb [] σ)).Ok p a es ρ f cs g ds)
    (hN : NoFault p ⟨f :: cs, cm, m⟩) :
    ∃ f' cs', evalStepV2 p ⟨f :: cs, cm, m⟩ = .step ⟨f' :: cs', cm, m⟩ ∧
      (Side.mk calls (.enter c.t (putAt c.k (.at n) c.σ))).Ok p a es ρ f' cs' g
        ds := by
  have hA := h.cur.1.term
  have hTr := h.cur.2
  exact match cs, h.nest, hN with
  | [], hNest, _ => hNest.elim
  | f₁ :: cs, hNest, hN => by
    have hW := hNest.1.1
    exact match hW.term, hW.slot, leaveAlone_ok hT hTr hL with
    | ⟨bb', g', as, uw, hb, hbt⟩, ⟨o, ho⟩, ⟨hMem, t, v, h1, h2, h3, h4⟩ => by
      exact match return_caller_inv hA ht hN hW.code hb hbt hW.dst hW.target
          hW.ty with
      | ⟨ty, v', m1, ls2, m2, h5, h6, h7, h8, h9⟩ => by
        rw [free_memSlots, hMem] at h7
        injection h7 with h7
        subst h7
        have hw := write_open ho h8
        have hm := hw.1
        subst hm
        unfold returned at h6
        rw [h3] at h6
        injection h6 with h6
        subst h6
        have hD : t = c.d := by
          have h10 := hNest.1.2.2.2
          rw [show Trusted.MirSemantics.getElem? c.callee.locals 0 = some t
            from h1] at h10
          injection h10
        subst hD
        exact ⟨_, _, h9, ⟨hW.code, rfl, rfl, hW.tracks.put hw.2.2
          ⟨c.d, _, hW.ty, h2, (AutoV2.setElem?_some hw.2.2).1, h4⟩⟩,
          hNest.2.same ⟨rfl, rfl⟩, hNest.1.2.2.1⟩

/-- What `cross` says is true. -/
theorem cross_ok {branches : Bool} {s' : Side}
    (hq : cross p.panicStrategy p.bodies branches a es s = some (es', s'))
    (hT : TableOk [] m es ρ) (h : s.Ok p a es ρ f cs g ds)
    (hN : NoFault p ⟨f :: cs, cm, m⟩) :
    ∃ ρ' f' cs', evalStepV2 p ⟨f :: cs, cm, m⟩ =
        .step ⟨f' :: cs', cm, m⟩ ∧
      TableOk [] m es' ρ' ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' ∧
      s'.Ok p a es' ρ' f' cs' g ds := by
  exact match s, hq, h with
  | ⟨_, .enter _ _⟩, hq, _ => nomatch hq
  | ⟨_, .run _ (_ :: _) _⟩, hq, _ => nomatch hq
  | ⟨calls, .run bb [] σ⟩, hq, h => by
    unfold cross at hq
    dsimp only at hq
    cases ht : bb.terminator with
    | call fn ops dst to uw =>
      cases to with
      | none => rw [ht] at hq; injection hq
      | some t =>
        rw [ht] at hq
        dsimp only at hq
        cases h1 : AutoV2.unwindOk p.panicStrategy uw &&
            short p.bodies branches 4 fn with
        | false => rw [h1] at hq; injection hq
        | true =>
          cases h2 : Trusted.MirSemantics.getElem? p.bodies fn with
          | none => rw [h1, nth_eq, h2] at hq; injection hq
          | some cb =>
            cases h3 : prepCall (running a calls).locals es σ ops dst with
            | none => rw [h1, nth_eq, h2, h3] at hq; injection hq
            | some q =>
              exact match q, h3 with
              | (as, d, σ'), h3 => by
                rw [h1, nth_eq, h2, h3] at hq
                dsimp only at hq
                cases h4 : cb.vtables with
                | cons _ _ => rw [h4] at hq; injection hq
                | nil =>
                  cases h5 : enterAlone es cb as with
                  | none => rw [h4, h5] at hq; injection hq
                  | some q =>
                    exact match q, h5 with
                    | (es₁, τ), h5 => by
                      rw [h4, h5] at hq
                      injection hq with hq
                      injection hq with h6 h7
                      subst h6
                      subst h7
                      exact enter_ok ht (bool_and_left h1) h2 h3 h4 h5 hT h hN
    | return_ =>
      rw [ht] at hq
      dsimp only at hq
      cases calls with
      | nil => injection hq
      | cons c calls =>
        cases h1 : leaveAlone es σ with
        | none => rw [h1] at hq; injection hq
        | some n =>
          rw [h1] at hq
          injection hq with hq
          injection hq with h2 h3
          subst h2
          subst h3
          exact match leave_ok ht h1 hT h hN with
          | ⟨f', cs', h4, h5⟩ =>
            ⟨ρ, f', cs', h4, hT, Grows.refl _, Grows.refl _, h5⟩
    | _ => rw [ht] at hq; injection hq

end

end Anneal.EquivV2
