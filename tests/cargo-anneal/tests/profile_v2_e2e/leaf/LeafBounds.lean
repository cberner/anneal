-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafArray
public import LeafTags
public import ReadPayload

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Key.beforeTag (b : Key) (s : StateTb) :=
  b.k.atPc s keyEndId 3 4 (b.endHead unset dead ++ [dead,dead,unit,unset,dead,unset,dead,dead,dead] ++
    slotsBeforeRead ++ varRest) b.endTags

abbrev Key.tagSlots (b : Key) (v : LocalSlot) :=
  b.endHead unset dead ++ [dead,dead,unit,v,dead,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest

abbrev Key.mention (b : Key) (s : StateTb) :=
  b.k.atPc s keyEndId 3 3 (b.tagSlots unset) b.endTags

abbrev Key.tagSwitch (b : Key) (s : StateTb) (w : Option Nat) :=
  b.k.atPc s keyEndId 3 5 (b.tagSlots (live (disc w))) b.endTags

abbrev Key.armOf (b : Key) (s : StateTb) (w : Option Nat) :=
  b.k.atPc s keyEndId (if w.isSome then 4 else 9) 0 (b.tagSlots unset) b.endTags

variable {b : Key} {s : StateTb} {n aid : Nat} {off : UInt64} {w : Option Nat} {fmt : Layout}

abbrev Key.endStart (b : Key) (s : StateTb) :=
  b.k.atPc s keyEndId 0 0 (b.endHead dead dead ++
    [dead,dead,dead,unset,dead,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest) b.endTags

theorem end_begin (b : Key) (s : StateTb) : b.boundBegin s true = b.endStart s := rfl

theorem end_prepare (b : Key) (s : StateTb) (fit : Fits b.i) :
    Steps b.prog (b.boundBegin s true) (Getter.count.before b s) := by
  rw [end_begin]
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem end_test (b : Key) (s : StateTb) (fit : Fits n) (bound : b.i < n) :
    Steps b.prog (Getter.count.after b s n) (b.mention s) := by
  have left : Fits b.i := Nat.lt_trans bound fit
  have ge := Fits.ge_false left fit bound
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inr (.inr rfl)) rfl rfl ge) rfl rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem width_mention (h : Width s.mem aid off 0 w) (arg : b.ac = argument aid off) :
    Steps b.prog (b.mention s) (b.beforeTag s) := by
  have read : readPlaceV2 keyEndBody.locals (b.tagSlots unset) s.mem false (widthPlace 1) =
      .ok (widthTy,some (optWidth w),b.tagSlots unset,s.mem) := by
    let ⟨a,base,_,_⟩ := h.backing
    have inside : isInBounds a off.toNat 56 = true := nat_ble_true base.bound
    have load := h.load
    rw [h.offset] at load
    unfold Key.tagSlots Key.endHead
    rw [arg]
    let ls := [unset,live (argument aid off),word b.i,unset,dead] ++
      [dead,dead,unit,unset,dead,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest
    change readField s.mem aid off 0 16 widthTy ls = _
    unfold readField
    rw [base.find]
    dsimp only
    have small : Nat.blt (startByte off 0) (Nat.pow 2 64) = true := nat_blt_true (u64_toNat_lt off)
    rw [base.aligned,base.live,inside,small,load]
    rfl
  refine Steps.one (statement (body := keyEndBody) rfl rfl rfl rfl ?_)
  change (match (match readPlaceV2 keyEndBody.locals (b.tagSlots unset) s.mem false (widthPlace 1) with
      | .error k => Except.error k
      | .ok (ty,_,_,_) => .ok ty) with
    | .error k => (StepResult.fault k : StepResult StateTb TerminalOut)
    | .ok ty => match placeMentionZstDerefV2 (widthPlace 1) ty with
      | true => .fault .unsupported
      | false => .step (b.beforeTag s)) = _
  rw [read]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {b : Key} {s : StateTb} {n aid : Nat} {off : UInt64} {w : Option Nat} {fmt : Layout}

theorem width_discr (h : Width s.mem aid off 0 w) (arg : b.ac = argument aid off)
    (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u, evalRvalueTb {} (some 8) keyEndBody.locals (b.tagSlots unset) b.endTags s (.int .isize true)
      (.discriminant (widthPlace 1)) [] =
        .ok (disc w, .none, b.tagSlots unset, b.endTags, u) ∧ Stable s u := by
  rw [arg] at shared
  let ⟨u,discr,keep⟩ := discr_read h shared
  let ⟨a,base,_,_⟩ := h.backing
  have slots : b.tagSlots unset = [unset,live (argument aid off),word b.i,unset,dead] ++
      [dead,dead,unit,unset,dead,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest := by
    unfold Key.tagSlots Key.endHead
    rw [arg]
  refine ⟨u,?_,keep⟩
  rw [slots]
  let ls' := [unset,live (argument aid off),word b.i,unset,dead] ++
      [dead,dead,unit,unset,dead,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest
  change evalRvalueTb {} (some 8) keyEndBody.locals ls' b.endTags s (.int .isize true)
    (.discriminant (widthPlace 1)) [] = _
  dsimp only [evalRvalueTb,widthPlace]
  rw [show Trusted.MirSemantics.getElem? keyEndBody.locals 1 = some accessor from rfl,
    show Trusted.MirSemantics.getElem? ls' 1 = some (live (argument aid off)) from rfl]
  dsimp only [live, accessor]
  rw [show Trusted.MirSemantics.getElem? b.endTags 1 = some b.t from rfl]
  dsimp only [Option.getD, readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  rw [show layoutOfTyV2 leaf = some ⟨56,3⟩ from rfl]
  dsimp only [argument]
  rw [show projectMemoryPlaceTb s aid (tbExtractPtrTag? b.t) off.toNat leaf []
    [.field 1 widthTy] = .ok (widthTy,off.toNat,s) from rfl]
  dsimp only
  rw [show layoutOfTyV2 widthTy = some ⟨16,3⟩ from rfl]
  have inside : isInBounds a off.toNat 56 = true := nat_ble_true base.bound
  rw [base.find]
  dsimp only
  rw [base.aligned,base.live,inside,nat_blt_true (u64_toNat_lt off),discr]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {b : Key} {s : StateTb} {n aid : Nat} {off : UInt64} {w : Option Nat} {fmt : Layout}

theorem tag_branch_at (other : Nat) (w : Option Nat) :
    evalSwitchBranches .isize (BitVec.ofNat 128 (flagWord w)) other [(BitVec.ofNat 128 1, 4)] =
      .ok (if w.isSome then 4 else other) := by
  have one : Fits 1 := by unfold Fits; decide
  have fit : Fits (flagWord w) := by
    cases w with
    | none => exact Nat.zero_lt_succ _
    | some _ => exact one
  dsimp only [evalSwitchBranches]
  rw [truncateBits_of_toNat_lt fit.encoded,truncateBits_of_toNat_lt one.encoded]
  cases w <;> rfl

theorem tag_branch (w : Option Nat) :
    evalSwitchBranches .isize (BitVec.ofNat 128 (flagWord w)) 9 [(BitVec.ofNat 128 1, 4)] =
      .ok (if w.isSome then 4 else 9) := tag_branch_at 9 w

theorem tag_jump (b : Key) (u : StateTb) (w : Option Nat) :
    Steps b.prog (b.tagSwitch u w) (b.armOf u w) :=
  Steps.one (eval_switch (bits := BitVec.ofNat 128 (flagWord w))
    rfl rfl rfl rfl rfl rfl rfl (tag_branch w))

theorem end_tag (h : Width s.mem aid off 0 w) (arg : b.ac = argument aid off)
    (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u, Steps b.prog (b.beforeTag s) (b.armOf u w) ∧ Stable s u := by
  let st := b.beforeTag s
  have ready : Stable s st := overlay _ _
  let ⟨u, rhs, keep⟩ := width_discr (s := st) (b := b) h arg (shared.keep ready.toPreserve)
  have valid := disc_valid w
  have step : Steps b.prog (b.beforeTag s) (b.tagSwitch u w) :=
    Steps.one (statement (body := keyEndBody) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl rhs (write_local valid rfl rfl rfl) rfl))
  exact ⟨u,Steps.thenDo step (tag_jump b u w),ready.trans keep⟩

theorem end_check (self : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt)
    (bound : b.i < n) :
    ∃ u, Steps b.prog (b.boundBegin s true) (b.armOf u fmt.keyWidth) ∧ Stable s u := by
  let ⟨z, call, keep⟩ := Getter.count.run (b := b) self widths
  let ⟨aid,off,arg,key,_⟩ := widths.keep keep.toPreserve
  let ⟨u, tag, stable⟩ := end_tag (b := b) key arg (self.keep keep).shared
  have fit : Fits n := Nat.lt_of_le_of_lt self.header.fit (by decide)
  exact ⟨u, Steps.thenDo (end_prepare b s (Nat.lt_trans bound fit)) (Steps.thenDo call
    (Steps.thenDo (end_test b z fit bound)
      (Steps.thenDo (width_mention (b := b) key arg) tag))), keep.trans stable⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


abbrev widthPath : List ProjectionElem := [.field 1 widthTy,.downcast 1,.field 0 uint]
abbrev widthPayload : Place := ⟨1,.deref :: widthPath⟩


abbrev payloadLocals (x : Val) (i : Nat) :=
  [unset, live x, word i, unset, dead, dead, dead, unit, unset, unset, unset,
    dead, dead, dead] ++ slotsBeforeRead ++ varRest

variable {s : StateTb} {aid width : Nat} {off : UInt64} {b : Key}

theorem payload_tb (h : Width s.mem aid off 0 (some width))
    (field : Field s.mem aid off 1 8 uint (usize width))
    (shared : Shared s leaf (argument aid off) b.t) :
    let ls := payloadLocals (argument aid off) b.i
    ∃ z, evalOperandToSlotTb keyEndBody.locals ls b.endTags s (.copy widthPayload) =
      .ok (uint, some (usize width), .none, ls, b.endTags, z) ∧ Stable s z := by
  let r : WidthRead := ⟨false,keyEndBody.locals.drop 2,(payloadLocals .unit b.i).drop 2,
    b.endTags.drop 2,b.t⟩
  exact r.copy h field shared

abbrev Key.pendingWidth (b : Key) (s : StateTb) (w : Nat) :=
  b.k.atPc s keyEndId 4 2 ([unset,live b.ac,word b.i,unset,dead,dead,dead,unit,unset,
    word w,unset,dead,dead,dead] ++ slotsBeforeRead ++ varRest) b.endTags

abbrev Key.loadedWidth (b : Key) (s : StateTb) :=
  b.k.atPc s keyEndId 4 1 (payloadLocals b.ac b.i) b.endTags

abbrev Key.scaling (b : Key) (s : StateTb) (w base : Nat) :=
  b.k.atPc s keyEndId 6 2 ([unset,live b.ac,word b.i,unset,dead,dead,dead,unit,unset,
    word w,unset,unset,word base,dead,unset,word w,word (b.i+1),dead,unset,unset,unset] ++ varRest)
    b.endTags

abbrev Key.adding (b : Key) (s : StateTb) (w base : Nat) :=
  b.k.atPc s keyEndId 7 3 ([unset,live b.ac,word b.i,unset,dead,dead,dead,unit,unset,
    word w,unset,unset,word base,dead,word (w*(b.i+1)),dead,dead,dead,unset,unset,unset] ++ varRest)
    b.endTags

abbrev Key.fixedDone (b : Key) (s : StateTb) (x : Nat) :=
  b.boundDone s true x
    ([live b.ac,word b.i,dead,dead,dead,dead,dead,unset,dead,unset,dead,dead,dead] ++
      slotsBeforeRead ++ varRest) ([b.t] ++ List.replicate 47 .none)

variable {s : StateTb} {b : Key} {n w base : Nat} {fmt : Layout}

theorem fetch_width (self : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt)
    (eq : fmt.keyWidth = some w) :
    ∃ u, Steps b.prog (b.armOf s (some w)) ((Getter.fixed w).before b u) ∧ Stable s u := by
  let st := b.loadedWidth s
  have ready : Stable s st := overlay _ _
  let ⟨aid,off,arg,h,_,payload⟩ := widths.keep ready.toPreserve
  rw [eq] at h
  have live := self.shared.keep ready.toPreserve
  rw [arg] at live
  let ⟨fit,field⟩ := payload w eq
  let ⟨u,op,keep⟩ := payload_tb (b := b) h field live
  rw [← arg] at op
  have rhs : evalRvalueTb {} (some 9) keyEndBody.locals (payloadLocals b.ac b.i) b.endTags
      st uint (.use (.copy widthPayload)) [] =
        .ok (usize w,.none,payloadLocals b.ac b.i,b.endTags,u) := by
    dsimp only [evalRvalueTb]
    rw [op]
    rfl
  have copy : Steps b.prog st (b.pendingWidth u w) := Steps.one
    (statement (body := keyEndBody) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl rhs (write_local fit.valid rfl rfl rfl) rfl))
  refine ⟨u, Steps.thenDo (Steps.one (t := st) rfl) (Steps.thenDo copy ?_), ready.trans keep⟩
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

private abbrev copiedWidth (b : Key) (s : StateTb) (w base : Nat) :=
  b.k.atPc s keyEndId 5 4 ([unset,live b.ac,word b.i,unset,dead,dead,dead,unit,unset,
    word w,unset,unset,word base,dead,unset,word w,dead,dead,unset,unset,unset] ++ varRest)
    b.endTags

private theorem copy_width (b : Key) (s : StateTb) (base : Nat) (width : Fits w) :
    Steps b.prog ((Getter.fixed w).after b s base) (copiedWidth b s w base) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl width.valid rfl rfl rfl rfl)

theorem fixed_plus_one (b : Key) (s : StateTb) (base : Nat) (fit : Fits (b.i+1))
    (width : Fits w) :
    Steps b.prog ((Getter.fixed w).after b s base) (b.scaling s w base) := by
  have left : Fits b.i := Nat.lt_trans (Nat.lt_succ_self _) fit
  have one : Fits 1 := by unfold Fits; decide
  refine Steps.thenDo (copy_width b s base width) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl left.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add left one fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

theorem fixed_mul (b : Key) (s : StateTb) (base : Nat) (fit : Fits (b.i+1))
    (width : Fits w) (prod : Fits (w*(b.i+1))) :
    Steps b.prog (b.scaling s w base) (b.adding s w base) := by
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl (Fits.mul width fit prod)) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

private abbrev computed (b : Key) (s : StateTb) (w x : Nat) :=
  b.k.atPc s keyEndId 8 3 ([unset,live b.ac,word b.i,unset,dead,dead,dead,unit,unset,
    word w,unset,word x,dead,dead,dead,dead,dead,dead,unset,unset,unset] ++ varRest)
    b.endTags

private theorem fixed_sum (b : Key) (s : StateTb) (start : Fits base)
    (prod : Fits (w*(b.i+1))) (fit : Fits (base + w*(b.i+1))) :
    Steps b.prog (b.adding s w base) (computed b s w (base + w*(b.i+1))) := by
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add start prod fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem fixed_add (b : Key) (s : StateTb) (start : Fits base)
    (prod : Fits (w*(b.i+1))) (fit : Fits (base + w*(b.i+1))) :
    Steps b.prog (b.adding s w base) (b.fixedDone s (base + w*(b.i+1))) := by
  refine Steps.thenDo (fixed_sum b s start prod fit) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (fit.someResult rfl) fit.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {s : StateTb} {b : Key} {n w x : Nat} {fmt : Layout} {raw : Bytes}

theorem fixed_end (self : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt)
    (bound : b.i < n) (eq : fmt.keyWidth = some w)
    (pos : keyPositions fmt raw n (b.i + 1) = some x) (fits : Fits x) :
    BoundRun b s true x := by
  have actual : x = keyBase fmt n + w * (b.i + 1) := by
    change boundary raw fmt.keyWidth 4 (keyBase fmt n) (b.i + 1) = some x at pos
    rw [eq] at pos
    exact (Option.some.inj pos).symm
  subst x
  let base := keyBase fmt n
  have prod : Fits (w * (b.i + 1)) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
  have fit : Fits (b.i+1) := Nat.lt_of_le_of_lt (Nat.le_trans bound self.header.fit) (by decide)
  have start := base_fits self.header.fit fmt
  let ⟨_,_,_,_,_,payload⟩ := widths
  have width := (payload w eq).1
  let ⟨v,test,check⟩ := end_check (b := b) self widths bound
  rw [eq] at test
  let ⟨z,fetch,keep⟩ := fetch_width (b := b) (self.keep check) (widths.keep check.toPreserve) eq
  have before := check.trans keep
  let ⟨u,call,after⟩ := (Getter.fixed w).run (b := b) (self.keep before)
    (widths.keep before.toPreserve)
  have steps := Steps.thenDo test (Steps.thenDo fetch (Steps.thenDo call
    (Steps.thenDo (fixed_plus_one b u base fit width) (Steps.thenDo
      (fixed_mul b u base fit width prod) (fixed_add b u start prod fits)))))
  exact ⟨u,_,_,steps,before.trans after,fun _ => rfl⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {fmt : Layout} {raw : Bytes} {b : Key} {s : StateTb} {n i x : Nat}

theorem offset_at (var : fmt.keyWidth = none)
    (pos : keyPositions fmt raw n (i+1) = some x) : OffsetAt raw i x := by
  unfold keyPositions at pos
  rw [var] at pos
  change readWord raw (tableAt i) 4 = some x at pos
  unfold readWord at pos
  cases Nat.lt_or_ge raw.length (tableAt i + 4) with
  | inl outside => rw [ite_eq_right (Nat.not_le_of_lt outside)] at pos; cases pos
  | inr inside =>
    rw [ite_eq_left inside] at pos
    exact ⟨inside,Option.some.inj pos⟩

abbrev Key.varLocals (b : Key) (rest : List LocalSlot) :=
  b.endHead unset dead ++ [dead,dead,dead,unset,dead,unset,dead,dead,dead] ++
    slotsBeforeRead ++ rest

abbrev lastTemps := List.replicate 14 dead ++ [unset,unset,dead,unset,dead,dead,dead,unset]

abbrev Key.varStep (b : Key) (s : StateTb) (block pc : Nat) (row : List LocalSlot) :=
  b.k.atPc s keyEndId block pc (b.varLocals (row ++ lastTemps)) b.endTags

abbrev Key.varCount (b : Key) (s : StateTb) :=
  b.varStep s 10 2 [unset,unset,word 4,word b.i,unset,unset]

abbrev Key.varScale (b : Key) (s : StateTb) :=
  b.varStep s 11 3 [unset,word (4*b.i),dead,dead,unset,unset]

abbrev Key.varAt (b : Key) (s : StateTb) :=
  b.varStep s 12 2 [word (tableAt b.i),dead,dead,dead,unset,unset]

private abbrev size_ready (b : Key) (s : StateTb) :=
  b.varStep s 9 5 [unset,unset,unset,dead,unset,unset]

private theorem size_slot (b : Key) (s : StateTb) :
    Steps b.prog (b.armOf s none) (size_ready b s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem size_position (b : Key) (s : StateTb) (fit : Fits b.i) :
    Steps b.prog (b.armOf s none) (b.varCount s) := by
  refine Steps.thenDo (size_slot b s) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl)

theorem scale_position (b : Key) (s : StateTb) (fit : Fits b.i) (prod : Fits (4*b.i)) :
    Steps b.prog (b.varCount s) (b.varScale s) := by
  have four : Fits 4 := by unfold Fits; decide
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl (Fits.mul four fit prod)) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem find_position (b : Key) (s : StateTb) (fit : Fits b.i) (limit : Fits (tableAt b.i)) :
    Steps b.prog (b.armOf s none) (b.varAt s) := by
  have four : Fits 4 := by unfold Fits; decide
  have prod : Fits (4*b.i) := Nat.lt_of_le_of_lt (Nat.le_add_left _ 4) limit
  apply Steps.thenDo (size_position b s fit)
  apply Steps.thenDo (scale_position b s fit prod)
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add four prod limit)) limit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl limit.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Search
