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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Lost
public import Anneal.EquivV2.Direct.Body
public import Anneal.EquivV2.Direct.Leave

public section

/-!
# States of which one has no references to locals
(`Anneal.EquivV2.Direct.Twins`)

The original and the other program have frames at the same positions. The slots
of these frames are related by `Slots`.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

theorem all_get {α : Type} {f : α → Bool} : ∀ {xs : List α} {k : Nat} {x : α},
    xs.all f = true → Trusted.MirSemantics.getElem? xs k = some x → f x = true
  | [], _, _, _, h => by injection h
  | _ :: _, 0, _, hA, h => by
    injection h with h
    subst h
    exact bool_and_left hA
  | _ :: xs, k + 1, _, hA, h =>
    all_get (xs := xs) (k := k) (bool_and_right hA) h

section
variable {p : Program} {T : List Part} {i : Nat} {q : Part} {b : Body}
  {bb : BasicBlock} {rest : List StatementKind} {f f' : FrameState}

theorem genBodies_get {bodies : List Body} : ∀ {k : Nat} {qs : List Part}
    {i : Nat}, qs.all (fun q => match nth bodies q.id with
      | some b => okBody p T q.cs b
      | none => false) = true →
    Trusted.MirSemantics.getElem? qs i = some q → ∃ b,
      Trusted.MirSemantics.getElem? bodies q.id = some b ∧
      okBody p T q.cs b = true ∧
      Trusted.MirSemantics.getElem? (genBodies T bodies k qs) i =
        some (genBody T (k + i) q.cs b)
  | _, [], _, _, h => by injection h
  | k, x :: qs, i, hA, h => by
    have h0 := bool_and_left (b := qs.all _) hA
    dsimp only at h0
    rw [nth_eq] at h0
    rw [show genBodies T bodies k (x :: qs) = match nth bodies x.id with
      | some b => genBody T k x.cs b :: genBodies T bodies (k + 1) qs
      | none => [] from rfl, nth_eq]
    cases hb : Trusted.MirSemantics.getElem? bodies x.id with
    | none => rw [hb] at h0; injection h0
    | some b =>
      rw [hb] at h0
      cases i with
      | zero =>
        injection h with h
        subst h
        exact ⟨b, hb, h0, rfl⟩
      | succ i =>
        have ih := genBodies_get (k := k + 1) (qs := qs) (i := i)
          (bool_and_right (a := match nth bodies x.id with
            | some b => okBody p T x.cs b
            | none => false) hA) h
        rw [show k + 1 + i = k + (i + 1) from by
          rw [Nat.add_assoc, Nat.add_comm 1 i]] at ih
        exact ih

/-- Part `i` is about a body of the original, and it is body `i` of the other
program. -/
theorem part_body (hP : okProg p T = true)
    (h : Trusted.MirSemantics.getElem? T i = some q) : ∃ b,
      Trusted.MirSemantics.getElem? p.bodies q.id = some b ∧
      okBody p T q.cs b = true ∧
      Trusted.MirSemantics.getElem? (genProg p T).bodies i =
        some (genBody T i q.cs b) := by
  have hG := genBodies_get (k := 0) (i := i) (qs := T) (bodies := p.bodies) hP h
  rw [Nat.zero_add] at hG
  exact hG

/-- The parts of `okBody`. -/
theorem okBody_inv {cs : List Cls} (h : okBody p T cs b = true) :
    Classed cs b ∧ b.vtables = [] ∧ isLive b 0 = true ∧
      ∀ {k : Nat} {bb : BasicBlock},
        Trusted.MirSemantics.getElem? b.basicBlocks k = some bb →
        bb.cleanup = false →
          bb.statements.all (okStmt cs b.locals (genLocals cs b)) = true ∧
            okTerm p T cs b bb.terminator = true := by
  have h1 := bool_and_left (bool_and_left h)
  have h2 := bool_and_right (bool_and_left h)
  have h3 := okClasses_get h1
  refine ⟨⟨h3.1, fun {k c t} hc ht => ?_⟩, ?_, bool_and_right h2,
    fun {k bb} hb hL => ?_⟩
  · have hO := h3.2 hc ht
    rw [Nat.zero_add] at hO
    exact hO
  · have hV := bool_and_left h2
    cases hv : b.vtables with
    | nil => rfl
    | cons x xs => rw [hv] at hV; injection hV
  · have hO := all_get (bool_and_right h) hb
    rw [hL] at hO
    exact ⟨bool_and_left hO, bool_and_right hO⟩

/-- Frame `f` of body `b` and frame `f'` of part `i` are both about to run the
statements `rest` of block `bb`, and then its terminator. -/
structure Here (p : Program) (T : List Part) (i : Nat) (q : Part) (b : Body)
    (bb : BasicBlock) (rest : List StatementKind) (f f' : FrameState) :
    Prop where
  ok : okBody p T q.cs b = true
  live : bb.cleanup = false
  left : At p f b bb rest
  right : At (genProg p T) f' (genBody T i q.cs b)
    (genBlock T q.cs b.basicBlocks.length f.blockIdx bb)
    (rest.map (genStmt q.cs))
  dst : f'.retDst? = f.retDst?
  target : f'.retTarget? = f.retTarget?

/-- Two frames at the start of a block. -/
theorem here_start {t : BasicBlockId} (hO : okBody p T q.cs b = true)
    (hl : activeFrameBody p f = some b)
    (hr : activeFrameBody (genProg p T) f' = some (genBody T i q.cs b))
    (ht : isLive b t = true) (h1 : f.blockIdx = t) (h2 : f.stmtIdx = 0)
    (h1' : f'.blockIdx = t) (h2' : f'.stmtIdx = 0)
    (hD : f'.retDst? = f.retDst?) (hT : f'.retTarget? = f.retTarget?) :
    ∃ bb, Here p T i q b bb bb.statements f f' := by
  unfold isLive at ht
  rw [nth_eq] at ht
  cases hb : Trusted.MirSemantics.getElem? b.basicBlocks t with
  | none => rw [hb] at ht; injection ht
  | some bb =>
    rw [hb] at ht
    refine ⟨bb, hO, bool_not_true_eq_false ht, ⟨hl, ?_, ?_, ?_⟩,
      ⟨hr, ?_, ?_, ?_⟩, hD, hT⟩
    · rw [h1]; exact hb
    · rw [h2]; rfl
    · rw [h2]; exact Nat.zero_le _
    · rw [h1', h1]; exact genBody_block hb
    · rw [h2']; rfl
    · rw [h2']; exact Nat.zero_le _

/-- Both frames jump to block `t`. -/
theorem Here.enter (h : Here p T i q b bb rest f f') {t : BasicBlockId}
    (ht : isLive b t = true) (ls ls' : List LocalSlot) :
    ∃ bb', Here p T i q b bb' bb'.statements
      { f with locals := ls, blockIdx := t, stmtIdx := 0 }
      { f' with locals := ls', blockIdx := t, stmtIdx := 0 } :=
  here_start h.ok h.left.code h.right.code ht rfl rfl rfl rfl h.dst h.target

/-- Both frames go on after a statement. -/
theorem Here.next {stmt : StatementKind}
    (h : Here p T i q b bb (stmt :: rest) f f') (ls ls' : List LocalSlot) :
    Here p T i q b bb rest
      { f with stmtIdx := f.stmtIdx + 1, locals := ls }
      { f' with stmtIdx := f'.stmtIdx + 1, locals := ls' } :=
  ⟨h.ok, h.live, h.left.next ls, h.right.next ls', h.dst, h.target⟩

/-- What `okBody` says about the next statement. -/
theorem Here.stmt {stmt : StatementKind}
    (h : Here p T i q b bb (stmt :: rest) f f') :
    okStmt q.cs b.locals (genLocals q.cs b) stmt = true :=
  all_get ((okBody_inv h.ok).2.2.2 h.left.block h.live).1
    (drop_cons h.left.rest).1

/-- What `okBody` says about the terminator. -/
theorem Here.term (h : Here p T i q b bb rest f f') :
    okTerm p T q.cs b bb.terminator = true :=
  ((okBody_inv h.ok).2.2.2 h.left.block h.live).2

theorem Here.classed (h : Here p T i q b bb rest f f') : Classed q.cs b :=
  (okBody_inv h.ok).1

/-! ## Waiting frames -/

/-- The memory of the locals of the frames `cs`. -/
@[expose] def RestOf : List FrameState → AllocId → Prop
  | [], _ => False
  | c :: cs, a => InMem c.locals a ∨ RestOf cs a

/-- The frames `c` and `c'` wait for a frame that returns to `dst` and then goes
to block `tgt`. The frames `cs` wait for `c`. -/
structure Waiting (p : Program) (T : List Part) (m m' : MemoryState)
    (dst : Option Place) (tgt : Option BasicBlockId) (c c' : FrameState)
    (cs : List FrameState) (i : Nat) (q : Part) (b : Body) (bb : BasicBlock)
    (g : DefId) (ops : List Operand) (k : LocalId) (t : BasicBlockId)
    (uw : UnwindAction) : Prop where
  here : Here p T i q b bb [] c c'
  call : bb.terminator = .call g ops ⟨k, []⟩ (some t) uw
  dst : dst = some ⟨k, []⟩
  target : tgt = some t
  slots : Slots (RestOf cs) m m' q.cs b.locals (genLocals q.cs b) c.locals
    c'.locals

/-- The frames `cs` and `cs'` wait in pairs. -/
@[expose] def Waits (p : Program) (T : List Part) (m m' : MemoryState) :
    Option Place → Option BasicBlockId → List FrameState →
      List FrameState → Prop
  | _, _, [], [] => True
  | dst, tgt, c :: cs, c' :: cs' =>
    (∃ i q b bb g ops k t uw,
      Waiting p T m m' dst tgt c c' cs i q b bb g ops k t uw) ∧
      Waits p T m m' c.retDst? c.retTarget? cs cs'
  | _, _, [], _ :: _ | _, _, _ :: _, [] => False

/-- Memory changes, but not that of the frames that wait. -/
theorem Waits.keep {m m' m₁ m₁' : MemoryState}
    (hN : m₁'.nextAllocId = m'.nextAllocId) :
    ∀ {cs cs' : List FrameState} {dst : Option Place}
      {tgt : Option BasicBlockId}, Waits p T m m' dst tgt cs cs' →
      (∀ {a : AllocId} {al : Allocation}, look m a = some al →
        m'.nextAllocId ≤ a →
          (RestOf cs a ∨ al.live = false ∨ al.mutability = .shared) →
            look m₁ a = some al) →
        Waits p T m₁ m₁' dst tgt cs cs'
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _ => h
  | _ :: _, [], _, _, h, _ => h
  | _ :: _, _ :: _, _, _, h, hK =>
    ⟨match h.1 with
      | ⟨i, q, b, bb, g, ops, k, t, uw, hW⟩ =>
        ⟨i, q, b, bb, g, ops, k, t, uw, hW.here, hW.call, hW.dst, hW.target,
          hW.slots.keep hN fun hA hL hO => hK hA hL (match hO with
            | .inl hO => .inl (.inl hO)
            | .inr (.inl hO) => .inl (.inr hO)
            | .inr (.inr hO) => .inr hO)⟩,
      Waits.keep hN h.2 fun hA hL hO => hK hA hL (match hO with
        | .inl hO => .inl (.inr hO)
        | .inr hO => .inr hO)⟩

/-- Memory of the callers, memory that was freed and constants stay while the
active frame runs. -/
theorem Rel.kept {Rest : AllocId → Prop} {m m' m₁ : MemoryState}
    {cs : List Cls} {tys tys' : List MirTy} {ls ls' : List LocalSlot}
    (hR : Rel Rest cs tys tys' ls ls' m m') (hS : Stays ls m m' m₁)
    {a : AllocId} {al : Allocation} (hA : look m a = some al)
    (hL : m'.nextAllocId ≤ a)
    (hO : Rest a ∨ al.live = false ∨ al.mutability = .shared) :
    look m₁ a = some al := by
  refine hS hA hL fun hI => ?_
  exact match hI with
  | ⟨k, p, hk, hE⟩ => by
    subst hE
    induction hO with
    | inl hO => exact hR.slots.apart hk hO
    | inr hO =>
      exact match hR.slots.slot (hR.slots.own_of hk) with
      | ⟨_, _, _, _, _, _, j3, _, j5⟩ => by
        have hE' := getElem_inj j3 hk
        subst hE'
        exact match j5.2 with
        | .inl ⟨_, j6, _⟩ => absurd rfl (j6 p)
        | .inr ⟨a, _, j6, _, _, _, j7⟩ => by
          injection j6 with j6
          subst j6
          exact match j7 with
          | ⟨al', _, i1, i2, _⟩ => by
            have hE := i1.symm.trans hA
            injection hE with hE
            subst hE
            exact match hO with
            | .inl hO => by have i2 := i2.1; rw [hO] at i2; injection i2
            | .inr hO => by have i2 := i2.2; rw [hO] at i2; injection i2

/-- What `okTerm` says about a call. -/
theorem okCall_inv {cls : List Cls} {g : DefId} {ops : List Operand}
    {dst : Place} {t : BasicBlockId} {uw : UnwindAction}
    (h : okTerm p T cls b (.call g ops dst (some t) uw) = true) :
    ∃ j q' cb, findPart cls g ops T 0 = some j ∧
      Trusted.MirSemantics.getElem? T j = some q' ∧
      Trusted.MirSemantics.getElem? p.bodies g = some cb ∧ q'.id = g ∧
      okArgs cls b.locals ops ((q'.cs.drop 1).take cb.argumentCount) = true ∧
      tyListHasDynV2 (paramTys cb) = false ∧ okDst cls dst = true ∧
      unwindOk p.panicStrategy uw = true ∧ isLive b t = true := by
  have h : (match findPart cls g ops T 0, nth p.bodies g with
    | some i, some cb =>
      match nth T i with
      | some q' =>
        (Nat.beq q'.id g && okArgs cls b.locals ops
          ((q'.cs.drop 1).take cb.argumentCount)) &&
          (!tyListHasDynV2 (paramTys cb) && (okDst cls dst &&
            (unwindOk p.panicStrategy uw && isLive b t)))
      | none => false
    | some _, none | none, _ => false) = true := h
  cases hF : findPart cls g ops T 0 with
  | none => rw [hF] at h; injection h
  | some j =>
    rw [hF, nth_eq] at h
    cases hB : Trusted.MirSemantics.getElem? p.bodies g with
    | none => rw [hB] at h; injection h
    | some cb =>
      rw [hB] at h
      dsimp only at h
      rw [nth_eq] at h
      cases hq : Trusted.MirSemantics.getElem? T j with
      | none => rw [hq] at h; injection h
      | some q' =>
        rw [hq] at h
        have h1 := bool_and_left h
        have h2 := bool_and_right h
        have h3 := bool_and_right h2
        have h4 := bool_and_right h3
        exact ⟨j, q', cb, rfl, hq, rfl, nat_eq_of_beq (bool_and_left h1),
          bool_and_right h1, bool_not_true_eq_false (bool_and_left h2),
          bool_and_left h3, bool_and_left h4, bool_and_right h4⟩

/-- The calls at which the frames wait cannot catch a panic. -/
theorem Waits.leaves {m m' : MemoryState} : ∀ {cs cs' : List FrameState}
    {dst : Option Place} {tgt : Option BasicBlockId},
    Waits p T m m' dst tgt cs cs' →
      (∀ c, c ∈ cs → LeavesOnPanic p c) ∧
        ∀ c, c ∈ cs' → LeavesOnPanic (genProg p T) c
  | [], [], _, _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | c :: cs, c' :: cs', _, _, h => by
    have ih := Waits.leaves h.2
    exact match h.1 with
    | ⟨i, q, b, bb, g, ops, k, t, uw, hW⟩ => by
      have hO := hW.here.term
      rw [hW.call] at hO
      exact match okCall_inv hO with
      | ⟨j, _, _, hF, _, _, _, _, _, _, hU, _⟩ => by
        have hG : (genBlock T q.cs b.basicBlocks.length c.blockIdx
            bb).terminator = .call j (ops.map (genArg q.cs)) ⟨k, []⟩ (some t)
              uw := by
          change genTerm T q.cs _ _ bb.terminator = _
          rw [hW.call]
          unfold genTerm
          dsimp only [siteOf]
          rw [hF]
        have h1 : LeavesOnPanic p c :=
          ⟨b, bb, g, ops, _, _, uw, hW.here.left.code, hW.here.left.block,
            hW.call, hU⟩
        have h2 : LeavesOnPanic (genProg p T) c' :=
          ⟨_, _, _, _, _, _, uw, hW.here.right.code, hW.here.right.block, hG,
            hU⟩
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · cases hx with
          | head => exact h1
          | tail _ hx => exact ih.1 x hx
        · cases hx with
          | head => exact h2
          | tail _ hx => exact ih.2 x hx

/-! ## States -/

/-- Two states of which only the first one has references to locals. -/
structure Twins (p : Program) (T : List Part) (i : Nat) (q : Part) (b : Body)
    (bb : BasicBlock) (rest : List StatementKind) (f f' : FrameState)
    (cs cs' : List FrameState) (cm : CallerMemory) (m m' : MemoryState) :
    Prop where
  here : Here p T i q b bb rest f f'
  rel : Rel (RestOf cs) q.cs b.locals (genLocals q.cs b) f.locals f'.locals m m'
  waits : Waits p T m m' f.retDst? f.retTarget? cs cs'
  low : ∀ a, a ∈ cm.allocations → a.allocId < m'.nextAllocId

/-- States of the original and of the other program at the same position. -/
@[expose] def Paired (p : Program) (T : List Part) (s s' : State) : Prop :=
  ∃ i q b bb rest f f' cs cs' cm m m', s = ⟨f :: cs, cm, m⟩ ∧
    s' = ⟨f' :: cs', cm, m'⟩ ∧ Twins p T i q b bb rest f f' cs cs' cm m m'

section
variable {cs cs' : List FrameState} {cm : CallerMemory}
  {m m' m₁ m₁' : MemoryState} {ls ls' : List LocalSlot}

/-- The active frames jump to block `t`. -/
theorem Twins.jump (h : Twins p T i q b bb rest f f' cs cs' cm m m')
    {t : BasicBlockId} (ht : isLive b t = true)
    (hR : Rel (RestOf cs) q.cs b.locals (genLocals q.cs b) ls ls' m₁ m₁')
    (hS : Stays f.locals m m' m₁) (hN : m₁'.nextAllocId = m'.nextAllocId) :
    Paired p T (jumpState f cs ls m₁ cm t) (jumpState f' cs' ls' m₁' cm t) :=
  match h.here.enter ht ls ls' with
  | ⟨bb', hH⟩ => ⟨i, q, b, bb', _, _, _, cs, cs', cm, m₁, m₁', rfl, rfl, hH, hR,
      h.waits.keep hN (h.rel.kept hS), fun a ha => hN ▸ h.low a ha⟩

/-- The active frames go on after a statement. -/
theorem Twins.next {stmt : StatementKind}
    (h : Twins p T i q b bb (stmt :: rest) f f' cs cs' cm m m')
    (hR : Rel (RestOf cs) q.cs b.locals (genLocals q.cs b) ls ls' m₁ m₁')
    (hS : Stays f.locals m m' m₁) (hN : m₁'.nextAllocId = m'.nextAllocId) :
    Paired p T
      ⟨{ f with stmtIdx := f.stmtIdx + 1, locals := ls } :: cs, cm, m₁⟩
      ⟨{ f' with stmtIdx := f'.stmtIdx + 1, locals := ls' } :: cs', cm,
        m₁'⟩ :=
  ⟨i, q, b, bb, rest, _, _, cs, cs', cm, m₁, m₁', rfl, rfl,
    h.here.next ls ls', hR, h.waits.keep hN (h.rel.kept hS),
    fun a ha => hN ▸ h.low a ha⟩

end

end

end Anneal.EquivV2.Direct
