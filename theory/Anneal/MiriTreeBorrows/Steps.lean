-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Memory
public import Anneal.MiriTreeBorrows.Script
public import Anneal.MirWp.V2ReturnMem

public section

/-! Steps of an execution that follow a script. -/

namespace Anneal.MiriTreeBorrows.Steps

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Script

@[expose] def kindOf : Mutability → MiriRefKind
  | .mut => .mutable
  | .shared => .shared

/-- `v` is a reference to `size` bytes at `off` of allocation `aid`. -/
@[expose] noncomputable def Points (pt : MirTy) (v : Val) (s : Span) : Prop :=
  ∃ p : PtrVal, p.allocId = some s.aid ∧ p.offsetBytes.toNat = s.off ∧
    ((v = .ptr p ∧ tbPointeeSize pt none none = some s.size) ∨
      ∃ len, v = .slicePtr p len ∧
        tbPointeeSize pt (some len.toNat) none = some s.size)

/-- The allocation of a range is live, and can be written if `req` is `mut` and
the range is not empty. -/
@[expose] noncomputable def Live (m : MemoryState) (req : Mutability)
    (s : Span) : Prop :=
  ∃ a, findAllocation s.aid m.allocations = some a ∧ a.live = true ∧
    (req = .mut → 0 < s.size → a.mutability = .mut)

private theorem miri_find (aid : AllocId) : ∀ allocs : List Allocation,
    miriFindAllocation aid allocs = findAllocation aid allocs
  | [] => rfl
  | _ :: allocs => by
    unfold miriFindAllocation findAllocation
    rw [miri_find aid allocs]

theorem find_replaced {new : Allocation} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation new.allocId allocs = some a →
      findAllocation new.allocId (replaceAllocation new allocs) = some new
  | [], _, h => nomatch h
  | b :: allocs, a, h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases he : Nat.beq b.allocId new.allocId with
    | true =>
      rw [ite_true_of rfl]
      unfold findAllocation
      rw [nat_beq_refl]
      rfl
    | false =>
      rw [he] at h
      rw [ite_false_of (fun h => nomatch h)]
      unfold findAllocation
      rw [he]
      exact find_replaced h

theorem find_other {aid : AllocId} {new : Allocation}
    (hne : Nat.beq new.allocId aid = false) : ∀ allocs : List Allocation,
      findAllocation aid (replaceAllocation new allocs) =
        findAllocation aid allocs
  | [] => rfl
  | b :: allocs => by
    unfold replaceAllocation
    cases he : Nat.beq b.allocId new.allocId with
    | true =>
      rw [ite_true_of rfl]
      unfold findAllocation
      rw [nat_eq_of_beq he, hne]
      rfl
    | false =>
      rw [ite_false_of (fun h => nomatch h)]
      unfold findAllocation
      rw [find_other hne allocs]

/-- A write to an allocation leaves every allocation live. -/
theorem Live.overwrite {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : Nat} {bytes : List AllocByte} {s : Span}
    (hfind : findAllocation aid m.allocations = some a) (hlive : a.live = true)
    (h : Live m .shared s) :
    Live (spliced m a off bytes) .shared s := by
  let ⟨b, hb, hl, _⟩ := h
  let new : Allocation := { a with
    bytes := a.bytes.take off ++ bytes ++ a.bytes.drop (off + bytes.length) }
  have hnew : (spliced m a off bytes).allocations =
    replaceAllocation new m.allocations := rfl
  unfold Live
  rw [hnew]
  cases he : Nat.beq new.allocId s.aid with
  | true =>
    refine ⟨new, ?_, hlive, fun h => nomatch h⟩
    rw [← nat_eq_of_beq he]
    have hid : a.allocId = aid := findAllocation_allocId_eq hfind
    refine find_replaced (a := a) ?_
    dsimp only [new]
    rw [hid]
    exact hfind
  | false =>
    exact ⟨b, (find_other he _).trans hb, hl, fun h => nomatch h⟩

section

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {F : List MiriFrameProtectors} {ops : List Op} {st : StateTb}

/-- A reborrow of a reference is one of the bytes that it points to. -/
theorem reborrow_ref {parent : Nat} {req : Mutability} {prot : Option Nat}
    {implicit : Bool} {pt : MirTy} {v : Val} {s : Span} {tb : MiriTbState}
    {vtables : List VTableDesc} {sff : List ((Nat × Nat) × MiriTypeFacts)}
    (hv : Points pt v s)
    (hst : miriReborrowTagRanged st.mem st.tbState prot s.aid st.nextTag parent
      (kindOf req) false (modeOf prot) implicit { isFreeze := true } s.off
      s.size = .ok (tb, st.nextTag)) :
    tbReborrowVal st prot (modeOf prot) implicit (.ref req pt) v
        (.ptrTag (some parent)) { isFreeze := true } none vtables sff =
      .ok ({ st with tbState := tb, nextTag := st.nextTag + 1 },
        .ptrTag (some st.nextTag)) := by
  let ⟨p, hp, hoff, hsize⟩ := hv
  have hone : tbReborrowOnePtr st prot (modeOf prot) implicit
      (if Mutability.beq req .mut then .mutable else .shared) false p
      (.ptrTag (some parent)) { isFreeze := true } s.size =
        .ok ({ st with tbState := tb, nextTag := st.nextTag + 1 },
          .ptrTag (some st.nextTag)) := by
    have hk : (if Mutability.beq req .mut then MiriRefKind.mutable
      else .shared) = kindOf req := by cases req <;> rfl
    unfold tbReborrowOnePtr
    rw [hk, hp]
    dsimp only [tbExtractPtrTag?]
    rw [hoff, hst]
    dsimp only
    rw [nat_beq_refl]
    rfl
  -- This states the case that applies. For `unfold`, Lean would first prove an
  -- equation with all cases of the function.
  have hcore : ∀ (len : Option Nat), tbPointeeSize pt len none = some s.size →
      (match tbPointeeSize pt len none with
      | none => (.error .unsupported : Except FaultKind (StateTb × TbTagVal))
      | some size => tbReborrowOnePtr st prot (modeOf prot) implicit
          (if Mutability.beq req .mut then .mutable else .shared) false p
          (.ptrTag (some parent)) { isFreeze := true } size) =
        .ok ({ st with tbState := tb, nextTag := st.nextTag + 1 },
          .ptrTag (some st.nextTag)) := by
    intro len hs
    rw [hs]
    exact hone
  cases hsize with
  | inl h =>
    let ⟨hv, hs⟩ := h
    rw [hv]
    exact hcore none hs
  | inr h =>
    let ⟨len, hv, hs⟩ := h
    rw [hv]
    exact hcore (some len.toNat) hs

/-- The next reborrow of the script gives a reference a new tag. -/
theorem reborrow {i parent new : Nat} {req : Mutability} {prot : Option Nat}
    {implicit : Bool} {pt : MirTy} {v : Val} {vtables : List VTableDesc}
    {sff : List ((Nat × Nat) × MiriTypeFacts)}
    (h : Runs spans root tags st.tbState F
      (.reborrow i parent new (kindOf req) prot implicit :: ops))
    (hi : Nat.blt i spans.length = true)
    (hfid : miriCheckFrameOpt prot F = .ok ())
    (hv : Points pt v (spanAt spans i)) (hm : Live st.mem req (spanAt spans i))
    (hnew : tagsFrom (root (spanAt spans i).aid) tags new = st.nextTag) :
    ∃ tb, tbReborrowVal st prot (modeOf prot) implicit (.ref req pt) v
        (.ptrTag (some (tagsFrom (root (spanAt spans i).aid) tags parent)))
        { isFreeze := true } none vtables sff =
          .ok ({ st with tbState := tb, nextTag := st.nextTag + 1 },
            .ptrTag (some st.nextTag)) ∧
      Runs spans root tags tb (Op.frames F
        (.reborrow i parent new (kindOf req) prot implicit)) ops := by
  let ⟨a, ha, hlive, hmut⟩ := hm
  let ⟨tb, hst, hrun⟩ := h.reborrow hi hfid ((miri_find _ _).trans ha) hlive
    (fun hk => hmut (match req, hk with
      | .mut, _ => rfl
      | .shared, hk => nomatch hk))
  rw [hnew] at hst
  exact ⟨tb, reborrow_ref hv hst, hrun⟩

private theorem of_all {α : Type} {p : α → Bool} {a : α} :
    ∀ {l : List α}, l.all p = true → a ∈ l → p a = true
  | _ :: _, h, .head _ => bool_and_left h
  | _ :: _, h, .tail _ ha => of_all (bool_and_right h) ha

/-- The next end of a frame in the script succeeds if the ranges that the frame
protects are live. -/
theorem exit_protected {fid : Nat} {f : MiriFrameProtectors} {m : MemoryState}
    {tb : MiriTbState} (h : Runs spans root tags tb F (.exit fid :: ops))
    (hfid : miriFindFrame? fid F = some f)
    (hin : f.protectedTags.all (fun p => Nat.blt p.1 spans.length) = true)
    (hlive : ∀ p, p ∈ f.protectedTags → Live m .shared (spanAt spans p.1)) :
    ∃ tb', miriExitCallFrame m tb fid = .ok tb' ∧
      Runs spans root tags tb' (Op.frames F (.exit fid)) ops :=
  h.exit hfid hin fun p hp =>
    let ⟨a, ha, hl, _⟩ := hlive p hp
    ⟨a, (miri_find _ _).trans ha, hl⟩

theorem exit {fid : Nat} {f : MiriFrameProtectors} {m : MemoryState}
    {tb : MiriTbState} (h : Runs spans root tags tb F (.exit fid :: ops))
    (hfid : miriFindFrame? fid F = some f)
    (hin : f.protectedTags.all (fun p => Nat.blt p.1 spans.length) = true)
    (hall : ∀ s, s ∈ spans → Live m .shared s) :
    ∃ tb', miriExitCallFrame m tb fid = .ok tb' ∧
      Runs spans root tags tb' (Op.frames F (.exit fid)) ops :=
  exit_protected h hfid hin fun q hq =>
    hall _ (spanAt_mem spans q.1 (of_all
      (p := fun p : Nat × Nat => Nat.blt p.1 spans.length) hin hq))

/-- `F` is again the list of frames after a call that protects one tag. -/
@[expose] def Nests (F : List MiriFrameProtectors) (fid i new : Nat) : Prop :=
  let F' :=
    (miriRegisterProtectorOpt ⟨⟨fid, []⟩ :: F, []⟩ (some fid) i new).frames
  miriFindFrame? fid F = none ∧
    miriCheckFrameOpt (some fid) (⟨fid, []⟩ :: F) = .ok () ∧
    miriFindFrame? fid F' = some ⟨fid, [(i, new)]⟩ ∧
    (miriEndCall ⟨F', []⟩ fid).frames = F

/-- `<[T]>::as_ptr` or `<[T]>::as_mut_ptr`, which reborrows the slice for the
time of the call. -/
@[expose] def asPtrOps (req : Mutability) (implicit : Bool)
    (fid i parent new : Nat) (ops : List Op) : List Op :=
  .enter fid ::
    .reborrow i parent new (kindOf req) (some fid)
      (match req with | .shared => implicit | .mut => false) ::
    .exit fid :: ops

@[expose] def asPtrOp (req : Mutability) (elem : MirTy) : CoreCallOp :=
  match req with
  | .shared => .sliceAsPtr elem
  | .mut => .sliceAsMutPtr elem

/-- The start of a call that reborrows its first argument for its duration. -/
theorem begin_call {tmeta : TbTypeMeta} {inTy : MirTy} {inVal : Val}
    {inTag newTag : TbTagVal} {vtables : List VTableDesc} {tb : MiriTbState}
    {st' : StateTb} (h : miriBeginFrame st.tbState st.nextFrameId = .ok tb)
    (h' : tbReborrowVal
      { st with nextFrameId := st.nextFrameId + 1, tbState := tb }
      (some st.nextFrameId) .fnEntry tmeta.implicitWrites inTy inVal inTag
      { isFreeze := true } none vtables = .ok (st', newTag)) :
    tbBeginTransientSliceCall tmeta { isFreeze := true } st inTy inVal inTag
        vtables = .ok (st.nextFrameId, st', newTag) := by
  unfold tbBeginTransientSliceCall
  dsimp only
  rw [h]
  dsimp only
  rw [h']

/-- The end of such a call. -/
theorem end_call {fid : Nat} {v : Val} {m : MemoryState}
    {tag : TbTagVal} {tb : MiriTbState}
    (h : miriExitCallFrame m st.tbState fid = .ok tb) :
    tbEndTransientSliceCall fid (.ok v m, tag, st) =
      (.ok v m, tag, { st with tbState := tb }) := by
  unfold tbEndTransientSliceCall
  dsimp only
  rw [h]

theorem as_ptr {i parent new : Nat} {req : Mutability} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {tmeta : TbTypeMeta} {d : LocalId}
    {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F
      (asPtrOps req tmeta.implicitWrites st.nextFrameId i parent new ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hv : Points (.slice elem) (.slicePtr p len) (spanAt spans i))
    (hm : Live st.mem req (spanAt spans i))
    (hall : ∀ s, s ∈ spans → Live st.mem .shared s)
    (hnew : tagsFrom (root (spanAt spans i).aid) tags new = st.nextTag)
    (hvalid : refValidInMem st.mem req (.slice elem) (.slicePtr p len) = .ok ())
    (hwidth : p.width = .isize) (helem : isUnsizedTy elem = false)
    (hpt : isSupportedV2PointeeTy elem = true) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st (asPtrOp req elem)
        [(.ref req (.slice elem), .slicePtr p len)]
        [.ptrTag (some (tagsFrom (root (spanAt spans i).aid) tags parent))]
        (.rawPtr req elem) vtables =
          (.ok (.ptr p) st.mem, .ptrTag (some st.nextTag),
            { st with
              nextFrameId := st.nextFrameId + 1
              nextTag := st.nextTag + 1
              tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨hF1, hF2, hF3, hF4⟩ := hF
  let ⟨tb1, h1, hr1⟩ := h.enter hF1
  have hin : ([(i, new)] : List (Nat × Nat)).all
      (fun p => Nat.blt p.1 spans.length) = true := by
    dsimp only [List.all]
    rw [hi]
    rfl
  have hcall : execCoreCallOp st.mem (asPtrOp req elem)
      [(.ref req (.slice elem), .slicePtr p len)] (.rawPtr req elem) =
        .ok (.ptr p) := by
    have hw : IntWidth.beq p.width .isize = true := by rw [hwidth]; rfl
    cases req <;> dsimp only [asPtrOp, execCoreCallOp] <;>
      rw [mirTy_beq_refl, mirTy_beq_refl, helem, hpt, hw, hvalid] <;> rfl
  cases req with
  | shared =>
    let ⟨tb2, h2, hr2⟩ := reborrow (req := .shared) (pt := .slice elem)
      (st := { st with nextFrameId := st.nextFrameId + 1, tbState := tb1 })
      (vtables := vtables) (sff := []) hr1 hi hF2 hv hm hnew
    let ⟨tb3, h3, hr3⟩ := exit hr2 hF3 hin hall
    refine ⟨tb3, ?_, ?_⟩
    · dsimp only [asPtrOp, execCoreCallTb] at hcall
      dsimp only [asPtrOp, execCoreCallTb]
      rw [mirTy_beq_refl, begin_call h1 h2]
      dsimp only
      rw [hcall]
      exact end_call h3
    · have hr3 : Runs spans root tags tb3 (miriEndCall
        ⟨(miriRegisterProtectorOpt ⟨⟨st.nextFrameId, []⟩ :: F, []⟩
          (some st.nextFrameId) i new).frames, []⟩ st.nextFrameId).frames ops :=
            hr3
      rw [hF4] at hr3
      exact hr3
  | «mut» =>
    let ⟨tb2, h2, hr2⟩ := reborrow (req := .mut) (pt := .slice elem)
      (st := { st with nextFrameId := st.nextFrameId + 1, tbState := tb1 })
      (vtables := []) (sff := []) hr1 hi hF2 hv hm hnew
    let ⟨tb3, h3, hr3⟩ := exit hr2 hF3 hin hall
    refine ⟨tb3, ?_, ?_⟩
    · dsimp only [asPtrOp, execCoreCallTb] at hcall
      dsimp only [asPtrOp, execCoreCallTb]
      rw [mirTy_beq_refl,
        begin_call (tmeta := { tmeta with implicitWrites := false }) h1 h2]
      dsimp only
      rw [hcall]
      exact end_call h3
    · have hr3 : Runs spans root tags tb3 (miriEndCall
        ⟨(miriRegisterProtectorOpt ⟨⟨st.nextFrameId, []⟩ :: F, []⟩
          (some st.nextFrameId) i new).frames, []⟩ st.nextFrameId).frames ops :=
            hr3
      rw [hF4] at hr3
      exact hr3

/-- The operations `mid` of a call that borrows its first argument. -/
@[expose] def callOps (req : Mutability) (implicit : Bool)
    (fid i parent new : Nat) (mid ops : List Op) : List Op :=
  .enter fid :: .reborrow i parent new (kindOf req) (some fid) implicit ::
    (mid ++ .exit fid :: ops)

/-- Such a call starts, and ends after `mid`. -/
theorem in_call {i parent new : Nat} {req : Mutability} {pt : MirTy} {v : Val}
    {mid : List Op} {tmeta : TbTypeMeta} {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F (callOps req tmeta.implicitWrites
      st.nextFrameId i parent new mid ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hv : Points pt v (spanAt spans i)) (hm : Live st.mem req (spanAt spans i))
    (hnew : tagsFrom (root (spanAt spans i).aid) tags new = st.nextTag) :
    ∃ tb F', tbBeginTransientSliceCall tmeta { isFreeze := true } st
          (.ref req pt) v
          (.ptrTag (some (tagsFrom (root (spanAt spans i).aid) tags parent)))
          vtables =
        .ok (st.nextFrameId, { st with
          nextFrameId := st.nextFrameId + 1
          nextTag := st.nextTag + 1
          tbState := tb }, .ptrTag (some st.nextTag)) ∧
      Runs spans root tags tb F' (mid ++ .exit st.nextFrameId :: ops) ∧
      ∀ {m : MemoryState} {tb : MiriTbState},
        Runs spans root tags tb F' (.exit st.nextFrameId :: ops) →
        Live m .shared (spanAt spans i) →
        ∃ tb', miriExitCallFrame m tb st.nextFrameId = .ok tb' ∧
          Runs spans root tags tb' F ops := by
  let ⟨hF1, hF2, hF3, hF4⟩ := hF
  let ⟨tb1, h1, hr1⟩ := h.enter hF1
  let ⟨tb2, h2, hr2⟩ := reborrow (req := req) (pt := pt) (v := v)
    (st := { st with nextFrameId := st.nextFrameId + 1, tbState := tb1 })
    (vtables := vtables) (sff := []) hr1 hi hF2 hv hm hnew
  refine ⟨tb2, _, begin_call h1 h2, hr2, fun h hlive => ?_⟩
  let ⟨tb', h3, hr3⟩ := exit_protected h hF3 (by
    dsimp only [List.all]
    rw [hi]
    rfl) fun
      | _, .head _ => hlive
  refine ⟨tb', h3, ?_⟩
  have hr3 : Runs spans root tags tb' (miriEndCall
    ⟨(miriRegisterProtectorOpt ⟨⟨st.nextFrameId, []⟩ :: F, []⟩
      (some st.nextFrameId) i new).frames, []⟩ st.nextFrameId).frames ops := hr3
  rw [hF4] at hr3
  exact hr3

/-- `<[T]>::len` for integers, which borrows the slice for the time of the
call. -/
theorem slice_len {i parent new : Nat} {from_ : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {len : UInt64} {v : Val} {tmeta : TbTypeMeta}
    {d : LocalId} {dstTy : MirTy} {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F (callOps .shared tmeta.implicitWrites
      st.nextFrameId i parent new [] ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hv : Points (.slice (.int w s)) (.slicePtr p len) (spanAt spans i))
    (hm : Live st.mem .shared (spanAt spans i))
    (hnew : tagsFrom (root (spanAt spans i).aid) tags new = st.nextTag)
    (hcall : execCoreCallOp st.mem .sliceLen
      [(.ref from_ (.slice (.int w s)), .slicePtr p len)] dstTy = .ok v) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st .sliceLen
        [(.ref from_ (.slice (.int w s)), .slicePtr p len)]
        [.ptrTag (some (tagsFrom (root (spanAt spans i).aid) tags parent))]
        dstTy vtables =
          (.ok v st.mem, .none, { st with
            nextFrameId := st.nextFrameId + 1
            nextTag := st.nextTag + 1
            tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb1, F', h1, hr1, hend⟩ :=
    in_call (vtables := vtables) h hi hF hv hm hnew
  let ⟨tb2, h2, hr2⟩ := hend hr1 hm
  refine ⟨tb2, ?_, hr2⟩
  dsimp only [execCoreCallTb]
  rw [h1]
  dsimp only
  rw [hcall]
  exact end_call h2

/-- The next access of the script is a load or store through a raw pointer. -/
theorem raw_access {i tag : Nat} {kind : MiriAccessKind} {op : CoreCallOp}
    {args : List (MirTy × Val)} {argTags : List TbTagVal} {dstTy : MirTy}
    {v : Val} {m : MemoryState} {tmeta : TbTypeMeta} {d : LocalId}
    {recv : MiriTypeFacts} {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F (.access i tag kind :: ops))
    (hop : execCoreCallTb tmeta d recv st op args argTags dstTy vtables =
      execRawAccessTb st op args argTags dstTy)
    (hi : Nat.blt i spans.length = true)
    (hacc : tbRawAccesses? op args argTags = some (kind,
      some (tagsFrom (root (spanAt spans i).aid) tags tag),
      (spanAt spans i).size, [⟨(spanAt spans i).aid, (spanAt spans i).off⟩]))
    (hcall : execCoreCallOpWithMemOutcome st.mem op args dstTy = .ok v m)
    (htags : st.memTags = []) :
    ∃ tb, execCoreCallTb tmeta d recv st op args argTags dstTy vtables =
        (.ok v m, .none, { st with tbState := tb, mem := m }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb, h1, hr⟩ := h.access hi
  refine ⟨tb, ?_, hr⟩
  rw [hop]
  unfold execRawAccessTb
  rw [hacc]
  dsimp only
  rw [hcall]
  dsimp only [tbAccessPlaces, tbAccessMem]
  rw [h1]
  cases kind with
  | read => rfl
  | write =>
    dsimp only
    rw [htags]
    rfl

end

/-! ## Statements and calls -/

section

variable {tmeta : TbTypeMeta} {tys : List MirTy} {ls : List LocalSlot}
  {ts : List TbTagVal} {st st' : StateTb} {vtables : List VTableDesc}

/-- A call that accesses no memory. -/
theorem pure_call {d : LocalId} {recv : MiriTypeFacts} {op : CoreCallOp}
    {args : List (MirTy × Val)} {argTags : List TbTagVal} {dstTy : MirTy}
    {v : Val}
    (hop : execCoreCallTb tmeta d recv st op args argTags dstTy vtables =
      match execCoreCallOpWithVTablesOutcome vtables st.mem op args dstTy with
      | .fault k => (.fault k, .none, st)
      | .panicked => (.panicked, .none, st)
      | .ok v m => (.ok v m, .none, { st with mem := m }))
    (hcall : execCoreCallOpWithVTablesOutcome vtables st.mem op args dstTy =
      .ok v st.mem) :
    execCoreCallTb tmeta d recv st op args argTags dstTy vtables =
      (.ok v st.mem, .none, st) := by
  rw [hop, hcall]

/-- `&*src` of a reference or a raw pointer in a local. -/
theorem ref_deref {d src : LocalId} {from_ req : Mutability} {pt : MirTy}
    {v : Val} {tag tag' : TbTagVal}
    (hty : Trusted.MirSemantics.getElem? tys src = some (.ref from_ pt))
    (hslot : Trusted.MirSemantics.getElem? ls src =
      some (.immediate (some v)))
    (htag : (Trusted.MirSemantics.getElem? ts src).getD .none = tag)
    (hmut : (Mutability.beq from_ .shared && Mutability.beq req .mut) = false)
    (hvalid : refValidInMemTb st.mem req pt v
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok ())
    (hre : tbReborrowVal st none .default_ false (.ref req pt) v tag
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok (st', tag')) :
    evalRvalueTb tmeta (some d) tys ls ts st (.ref req pt)
        (.ref req ⟨src, [.deref]⟩) vtables = .ok (v, tag', ls, ts, st') := by
  subst htag
  dsimp only [evalRvalueTb, evalRefRvalueTb]
  rw [hty, hslot]
  dsimp only [readSlotValTb]
  rw [mirTy_beq_refl]
  cases from_ <;> cases req <;> first
    | (dsimp only
       have hvalid : refValidInMemTb st.mem _ pt v
         (lookupLocalFacts ((some d).getD 0) tmeta.localFacts)
         (lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes) vtables =
           .ok () := hvalid
       rw [hvalid]
       dsimp only
       have hre : tbReborrowVal st none .default_ false (.ref _ pt) v
         ((Trusted.MirSemantics.getElem? ts src).getD .none)
         (lookupLocalFacts ((some d).getD 0) tmeta.localFacts)
         (lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes) vtables =
           .ok (st', tag') := hre
       rw [hre]
       rfl)
    | cases hmut

/-- The cast of a reference to an array to one to a slice. -/
theorem unsize {d : LocalId} {from_ req : Mutability} {elem : MirTy} {n : Nat}
    {p : PtrVal} {opnd : Operand} {tag tag' : TbTagVal}
    {ls' : List LocalSlot} {ts' : List TbTagVal}
    (hop : evalOperandToSlotTb tys ls ts st opnd =
      .ok (.ref from_ (.array elem n), some (.ptr p), tag, ls', ts', st))
    (hlen : Nat.blt n (Nat.pow 2 64) = true)
    (hmut : (Mutability.beq from_ .shared && Mutability.beq req .mut) = false)
    (harray : refValidInMemTb st.mem from_ (.array elem n) (.ptr p)
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) = .ok ())
    (hslice : refValidInMemTb st.mem req (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) = .ok ())
    (hre : tbReborrowVal st none .default_ false (.ref req (.slice elem))
      (.slicePtr p (UInt64.ofNat n)) tag (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) = .ok (st', tag')) :
    evalRvalueTb tmeta (some d) tys ls ts st (.ref req (.slice elem))
        (.cast .unsize opnd (.ref req (.slice elem))) vtables =
      .ok (.slicePtr p (UInt64.ofNat n), tag', ls', ts', st') := by
  have h1 : ¬ ((!true) = true) := fun h => nomatch h
  have h2 : ¬ ((!MirTy.beq elem elem || !Nat.blt n (Nat.pow 2 64)) = true) := by
    rw [mirTy_beq_refl, hlen]
    exact h1
  have h3 : ¬ ((Mutability.beq from_ .shared && Mutability.beq req .mut) =
      true) := by
    rw [hmut]
    exact fun h => nomatch h
  dsimp only [evalRvalueTb]
  rw [mirTy_beq_refl, hop]
  dsimp only
  rw [ite_false_of h1, ite_false_of h2, ite_false_of h3, harray]
  dsimp only
  rw [hslice]
  dsimp only
  rw [hre]

end

section

/-- Execution is in block `bb` of `body`, in the frame `f`. -/
structure Cursor (p : Program) (s : StateTb) (f : FrameTb)
    (rest : List FrameTb) (body : Body) (bb : BasicBlock) : Prop where
  frames : s.frames = f :: rest
  active : activeFrameBody p f.frame = some body
  block : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx =
    some bb

variable {p : Program} {progMeta : TbProgramMeta} {body : Body}
  {bb : BasicBlock} {f : FrameTb} {rest : List FrameTb} {s st1 st2 : StateTb}
  {ls1 ls2 : List LocalSlot} {ts1 ts2 : List TbTagVal}

/-- A step that goes on. The last state of a run does not matter for it. -/
theorem of_continue [RunWatch] {r : StepResult StateTb TerminalOut} {s' : StateTb}
    (h : evalStepTbWithState p progMeta 0 s = tbContinueStep r)
    (hr : r = .step s') : evalStepTbWith p progMeta 0 s = .step s' := by
  unfold evalStepTbWith
  rw [h, hr]
  rfl

/-- The same for a step of a terminator, which gives this state itself. -/
theorem of_state [RunWatch] {s' : StateTb}
    (h : evalStepTbWithState p progMeta 0 s = .step s') :
    evalStepTbWith p progMeta 0 s = .step s' := by
  unfold evalStepTbWith
  rw [h]

/-- Writing to a local that is not in memory. -/
theorem write_local {d : LocalId} {ty : MirTy} {v : Val}
    {old : Option Val} {tag : TbTagVal} {st : StateTb}
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate old))
    (hv : checkValV2 v ty = true)
    (hls : Trusted.MirSemantics.setElem? ls1 d (.immediate (some v)) =
      some ls2)
    (hts : Trusted.MirSemantics.setElem? ts1 d tag = some ts2) :
    writePlaceDestTb ls1 ts1 st ⟨.local d, none⟩ ty v tag =
      .ok (ls2, ts2, st) := by
  have h : writePlaceDestV2 ls1 st.mem (.local d) ty v = .ok (ls2, st.mem) := by
    unfold writePlaceDestV2
    dsimp only
    rw [hv, hslot]
    dsimp only
    rw [hls]
    rfl
  unfold writePlaceDestTb
  dsimp only
  rw [h]
  dsimp only
  rw [hslot]
  dsimp only
  rw [hts]

/-- An assignment to a local. -/
theorem assign [RunWatch] {d : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    {tag : TbTagVal} {old : Option Val} (h : Cursor p s f rest body bb)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨d, []⟩ rv))
    (hty : placeStaticTyV2 body.locals ⟨d, []⟩ = some ty)
    (hrv : evalRvalueTb (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta) (some d) body.locals f.frame.locals f.localTags s
      ty rv body.vtables = .ok (v, tag, ls1, ts1, st1))
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate old))
    (hv : checkValV2 v ty = true)
    (hls : Trusted.MirSemantics.setElem? ls1 d (.immediate (some v)) =
      some ls2)
    (hts : Trusted.MirSemantics.setElem? ts1 d tag = some ts2)
    (hcopy : checkAssignCopyHazardV2 body.locals f.frame.locals s.mem (.local d)
      ty rv = .ok ()) :
    evalStepTbWith p progMeta 0 s = .step { st1 with
      frames := { f with
        frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls2 }
        localTags := ts2 } :: rest } := by
  have hstep : evalStepTbWithState p progMeta 0 s = tbContinueStep
      (evalStatementTb (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta) body f rest s (.assign ⟨d, []⟩ rv)) := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hstmt]
  refine of_continue hstep ?_
  dsimp only [evalStatementTb, resolvePlaceDestTb]
  rw [hty]
  dsimp only [List.isEmpty, Bool.not, Bool.and]
  rw [ite_false_of (fun h => nomatch h), ite_true_of rfl, hrv]
  dsimp only
  rw [write_local hslot hv hls hts]
  dsimp only
  rw [hcopy]

/-- The end of a local, which may be in memory. -/
theorem storage_dead [RunWatch] {d : LocalId} {slot : LocalSlot}
    (h : Cursor p s f rest body bb)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.storageDead d))
    (hd : Nat.beq d 0 = false)
    (hslot : Trusted.MirSemantics.getElem? f.frame.locals d = some slot)
    (hdead : deallocateLocalTb s slot = .ok st1)
    (hls : Trusted.MirSemantics.setElem? f.frame.locals d .dead = some ls1)
    (hts : Trusted.MirSemantics.setElem? f.localTags d .none = some ts1) :
    evalStepTbWith p progMeta 0 s = .step { st1 with
      frames := { f with
        frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls1 }
        localTags := ts1 } :: rest } := by
  have hstep : evalStepTbWithState p progMeta 0 s = tbContinueStep
      (evalStatementTb (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta) body f rest s (.storageDead d)) := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hstmt]
  refine of_continue hstep ?_
  dsimp only [evalStatementTb]
  rw [hd, ite_false_of (fun h => nomatch h), hslot]
  dsimp only
  rw [hls, hts, hdead]

/-- A call of a core operation. -/
theorem core_call [RunWatch] {op : CoreCallOp} {args : List Operand} {d : LocalId}
    {target : BasicBlockId} {unwind : UnwindAction} {ty : MirTy}
    {typed : List (MirTy × Val)} {tags : List TbTagVal} {recv : MiriTypeFacts}
    {old : Option Val} {v : Val} {m : MemoryState} {tag : TbTagVal}
    (h : Cursor p s f rest body bb)
    (hend : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hlen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator =
      .coreCall op args ⟨d, []⟩ (some target) unwind)
    (hadmitted : coreCallOperandsAdmittedV2 f.frame.locals op args ⟨d, []⟩ =
      true)
    (hdisjoint : moveDefinitelyDisjoint args ⟨d, []⟩ = true)
    (hplace : callInPlaceArgsV2 f.frame.locals args = false)
    (hindirect : localIsIndirectV2 f.frame.locals d = false)
    (hty : Trusted.MirSemantics.getElem? body.locals d = some ty)
    (hargs : evalArgOperandsTb body.locals f.frame.locals f.localTags s args =
      .ok (typed, tags, ls1, ts1, st1))
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate old))
    (hrecv : tbCoreRecvFacts (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta) args typed = .ok recv)
    (hcall : execCoreCallTb (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta) d recv st1 op typed tags ty body.vtables =
        (.ok v m, tag, st2))
    (hv : checkValV2 v ty = true)
    (hls : Trusted.MirSemantics.setElem? ls1 d (.immediate (some v)) =
      some ls2)
    (hts : Trusted.MirSemantics.setElem? ts1 d tag = some ts2) :
    evalStepTbWith p progMeta 0 s = .step { st2 with
      mem := m
      frames := { f with
        frame := { f.frame with
          locals := ls2, blockIdx := target, stmtIdx := 0 }
        localTags := ts2 } :: rest } := by
  have hstep : evalStepTbWithState p progMeta 0 s = evalTerminatorTb p
      (lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta) body bb f
      rest s p.panicStrategy p.hasLocalPanicHandler p.overflowChecks := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hend, hlen, hterm]
    rfl
  refine of_state (hstep.trans ?_)
  unfold evalTerminatorTb
  dsimp only
  rw [hterm]
  dsimp only
  rw [hadmitted, hdisjoint, hplace, hindirect, hty]
  dsimp only [List.isEmpty, Bool.not, Bool.or]
  rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h),
    hargs]
  dsimp only
  rw [hslot]
  dsimp only
  rw [hrecv]
  dsimp only
  rw [hcall]
  dsimp only [writePlaceTb, resolvePlaceDestTb]
  rw [write_local hslot hv hls hts]
  rfl

/-- The end of a frame whose protected references are released. -/
theorem exit_frame {fid : Nat} {slots : List LocalSlot} {tb : MiriTbState}
    (hexit : miriExitCallFrame st1.mem st1.tbState fid = .ok tb)
    (hslots : tbRetireSlots { st1 with tbState := tb } slots = .ok st2) :
    tbExitFrameAndClean st1 fid slots = .ok st2 := by
  unfold tbExitFrameAndClean
  rw [hexit]
  exact hslots

/-- The return of the entry function. The last hypothesis says that the caller
can use what the run leaves it. -/
theorem return_ [runs : RunWatch] {ty : MirTy} {v : Val} {tag : TbTagVal}
    {res : StateTb × TbTagVal} (h : Cursor p s f [] body bb)
    (hend : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hlen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .return_) (hcleanup : bb.cleanup = false)
    (hty : Trusted.MirSemantics.getElem? body.locals 0 = some ty)
    (hread : tbReadRetLocal s ty f = .ok (v, tag, st1))
    (hexit : tbExitFrameAndClean st1 f.frameId f.frame.locals = .ok st2)
    (hrodata : hasEscapingRodataPtr st2.callerMem st2.mem ty v = false)
    (hstay : refsStayInCallerMem st2.callerMem ty v = true)
    (hvalid : entryRefsValidTb (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta) st2.mem 0 [ty] [v] body.vtables = true)
    (hdisjoint : spansPairwiseDisjoint (tbEntryValueSpans
      (lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta) st2.mem 0
      [ty] [v] body.vtables) = true)
    (howned : tbReturnOwnedTreeOk body.vtables st2.mem ty v = true)
    (hre : tbReborrowVal st2 none .default_ false ty v
      tag (lookupLocalFacts 0 (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta).localFacts)
      (lookupPointeeSize 0 (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta).pointeeSizes) body.vtables
      (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta).structFieldFacts = .ok res)
    (hsafe : tbCallerSafe p.vtables st2 (some (ty, v, tag))
      (extractReturnMemoryV2 st2.callerMem st2.mem f.frame.locals) = true) :
    evalStepTbWith p progMeta 0 s = .done (.returned
      ⟨v, extractReturnMemoryV2 st2.callerMem st2.mem f.frame.locals⟩) := by
  have hstep : evalStepTbWithState p progMeta 0 s = evalTerminatorTb p
      (lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta) body bb f
      [] s p.panicStrategy p.hasLocalPanicHandler p.overflowChecks := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hend, hlen, hterm]
    rfl
  unfold evalStepTbWith
  rw [hstep]
  unfold evalTerminatorTb
  dsimp only
  rw [hterm]
  dsimp only
  rw [hcleanup, hty]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), hread]
  dsimp only
  rw [hexit]
  dsimp only
  rw [hrodata, hstay, hvalid, hdisjoint, howned]
  dsimp only [Bool.not, Bool.or]
  rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h), hre]
  dsimp only
  unfold tbEndRun
  dsimp only
  rw [hsafe]
  cases runs with
  | mk watched => cases watched <;> rfl

/-- One step of a proof about the outcome. -/
theorem step [RunWatch] {post : TerminalOut → Prop} {fault : FaultKind → Prop} {n : Nat}
    {s' : StateTb} (h : evalStepTbWith p progMeta 0 s = .step s')
    (h' : execOutcomeStateTb p progMeta post fault n s') :
    execOutcomeStateTb p progMeta post fault (n + 1) s := by
  unfold execOutcomeStateTb
  rw [h]
  exact h'

/-- `k` steps of a proof about the outcome. -/
theorem steps [RunWatch] {post : TerminalOut → Prop} {fault : FaultKind → Prop} {n : Nat}
    {s' : StateTb} : ∀ (k : Nat) {s : StateTb},
      runNStepsTb p progMeta k s = some s' →
      execOutcomeStateTb p progMeta post fault n s' →
      execOutcomeStateTb p progMeta post fault (n + k) s
  | 0, _, h, h' => by cases h; exact h'
  | k + 1, s, h, h' => by
    unfold runNStepsTb at h
    cases hs : evalStepTbWith p progMeta 0 s with
    | step s1 => rw [hs] at h; exact step hs (steps k h h')
    | done _ => rw [hs] at h; cases h
    | fault _ => rw [hs] at h; cases h

theorem done [RunWatch] {post : TerminalOut → Prop} {fault : FaultKind → Prop} {n : Nat}
    {out : TerminalOut} (h : evalStepTbWith p progMeta 0 s = .done out)
    (h' : post out) : execOutcomeStateTb p progMeta post fault (n + 1) s := by
  unfold execOutcomeStateTb
  rw [h]
  exact h'

end

end Anneal.MiriTreeBorrows.Steps

end
