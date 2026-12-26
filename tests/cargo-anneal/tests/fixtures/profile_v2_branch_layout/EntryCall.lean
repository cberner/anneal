-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReturn
import SharedPair
import EntrySlices

namespace EntryNew
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open SharedGet SharedPair EntryReturn

variable {d : Data} {s : StateTb} {x : Loans} {t u k0 k1 v0 v1 : Nat}

abbrev values (k0 k1 v0 v1 : Nat) := [slice k0 k1, slice v0 v1]
abbrev actual (k0 k1 v0 v1 : Nat) :=
  [(refBytes, slice k0 k1), (refBytes, slice v0 v1)]

noncomputable abbrev api := entryProgForBody program 5

-- Both slices borrow the same page. Register their protectors on one
-- frame in argument order, including when one or both lengths are zero.
theorem retag (valid : Valid s.mem x) (found : Found s.mem 1 d.page.length)
    (key : x.known 1 t) (value : x.known 1 u)
    (keys : (UInt64.ofNat k0).toNat + (UInt64.ofNat (k1 - k0)).toNat * 1 ≤
      d.page.length)
    (vals : (UInt64.ofNat v0).toNat + (UInt64.ofNat (v1 - v0)).toNat * 1 ≤
      d.page.length) :
    ∃ tree y, Valid s.mem y ∧ Paired x y 1 ∧
      miriBeginFrame x.tree x.frame = .ok tree ∧
      tbRetagParamsLoop {} { x.apply s with
          nextFrameId := x.frame + 1, tbState := tree } (some x.frame) 1
        [refBytes, refBytes] (values k0 k1 v0 v1) [tag t, tag u] [] =
        .ok (y.apply s, [tag x.next, tag (x.next + 1)]) := by
  let ⟨tree, mid, y, openFrame, left, right, frame, tags, ok, active⟩ :=
    SharedPair.beginCall valid found key value keys vals
  let opened := { x.apply s with
    nextFrameId := x.frame + 1, tbState := tree }
  let middle := { opened with nextTag := x.next + 1, tbState := mid }
  have first : tbReborrowVal opened (some x.frame) .fnEntry true
      refBytes (slice k0 k1) (tag t) {} none [] [] =
      .ok (middle, tag x.next) := by
    change tbReborrowOnePtr opened (some x.frame) .fnEntry true
      .shared false ⟨some 1, UInt64.ofNat k0, .isize⟩ (tag t) {}
      ((UInt64.ofNat (k1 - k0)).toNat * 1) = _
    simp only [tbReborrowOnePtr, middle, opened, Loans.apply, tag,
      tbExtractPtrTag?, left, Nat.beq_refl, ite_true]
  have second : tbReborrowVal middle (some x.frame) .fnEntry true
      refBytes (slice v0 v1) (tag u) {} none [] [] =
      .ok (y.apply s, tag (x.next + 1)) := by
    change tbReborrowOnePtr middle (some x.frame) .fnEntry true
      .shared false ⟨some 1, UInt64.ofNat v0, .isize⟩ (tag u) {}
      ((UInt64.ofNat (v1 - v0)).toNat * 1) = _
    simp only [tbReborrowOnePtr, middle, opened, Loans.apply, tag,
      tbExtractPtrTag?, right, Nat.beq_refl, ite_true, frame, tags]
  refine ⟨tree, y, ok, active, openFrame, ?_⟩
  dsimp only [values]
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [first]
  dsimp only
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [second]
  rfl

-- The aggregate itself validates and reborrows each field. Use the
-- returned tags for the return instruction's separate reborrow.
theorem pack {st out : StateTb} {a b : Nat} {ls ls' : Slots}
    {ts ts' : TbTrace.Tags} {args : List Operand}
    (valid : refsValidInMemTb st.mem ty_25 (pair k0 k1 v0 v1)
      {} none [] [] = .ok ())
    (borrow : tbReborrowVal st none .default_ false ty_25 (pair k0 k1 v0 v1)
      (.seq [tag t, tag u]) {} none [] [] = .ok (out, .seq [tag a, tag b]))
    (operands : evalArgOperandsTb body_10.locals ls ts st args =
      .ok (actual k0 k1 v0 v1, [tag t, tag u], ls', ts', st)) :
    evalRvalueTb {} (some 0) body_10.locals ls ts st ty_25
      (.aggregateStruct ty_25 args) [] =
      .ok (pair k0 k1 v0 v1, .seq [tag a, tag b], ls', ts', out) := by
  have step : tbValidateAndRetagAggregate st ty_25 (argValues
      (actual k0 k1 v0 v1) |> Val.tuple) (.seq [tag t, tag u]) {} none [] [] =
      .ok (.seq [tag a, tag b], out) := by
    change tbValidateAndRetagAggregate st ty_25 (pair k0 k1 v0 v1)
      _ {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [valid, borrow]
    rfl
  simp only [evalRvalueTb, operands, lookupLocalFacts, lookupPointeeSize, step]
  rfl

theorem run {stack : Stack} {post : TerminalOut → Prop}
    (h : Ready d s) (valid : Valid s.mem x)
    (key : x.known 1 t) (value : x.known 1 u)
    (ko : k0 ≤ k1) (kb : k1 ≤ d.page.length)
    (vo : v0 ≤ v1) (vb : v1 ≤ d.page.length)
    (next : ∀ y a b, Valid s.mem y → Extends x y →
      y.known 1 a → y.known 1 b →
      Resume api tbProgramMeta post s stack y 10 body_10
        (pair k0 k1 v0 v1) (.seq [tag a, tag b])) :
    Runs api tbProgramMeta post
      (first s stack x 10 body_10 (values k0 k1 v0 v1) [tag t, tag u]) := by
  have page := ReaderSlices.page h
  have room {l r : Nat} (order : l ≤ r) (endAt : r ≤ d.page.length) :
      l + (r - l) ≤ d.page.length := by
    rw [Nat.add_sub_of_le order]
    exact endAt
  refine steps 1 rfl ?_
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared valid page key h.small
      (room ko kb) rfl rfl rfl) rfl rfl rfl ?_
  intro y ok g fresh
  refine steps 1 rfl ?_
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok page (g.keep _ _ value)
      h.small (room vo vb) rfl rfl rfl) rfl rfl rfl ?_
  intro z vz yz added
  let ls := [LocalSlot.immediate none, slot (slice k0 k1), slot (slice v0 v1),
    slot (slice k0 k1), slot (slice v0 v1)]
  let ts := [TbTagVal.none, tag t, tag u, tag x.next, tag y.next]
  let st := { s with frames := stack.frame 10 0 4 ls ts :: stack.rest }
  change Runs api tbProgramMeta post (z.apply st)
  let ⟨r, a, b, step, vr, zr, ka, vb'⟩ := pairReborrow (st := st) h rfl vz
    (yz.keep _ _ fresh) added ko kb vo vb
  have good : refsValidInMemTb (z.apply st).mem ty_25 (pair k0 k1 v0 v1)
      {} none [] [] = .ok () := pairValid (s := s) h ko kb vo vb
  refine TbTrace.assign rfl rfl rfl rfl rfl (pack good step rfl)
    rfl rfl rfl ?_
  refine steps 2 rfl ?_
  exact next r a b vr ((g.trans yz).trans zr) ka vb'
    r vr (.refl _) 0 7 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end EntryNew

namespace EntryCall
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open SharedGet EntryNew EntryReturn ReaderBounds

variable {d : Data} {s : StateTb} {x : Loans}
  {i t u v k a w b k0 k1 v0 v1 : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

private theorem wrap {st out : StateTb} {ls ls' : Slots}
    {ts ts' : TbTrace.Tags} {ops : List Operand}
    (valid : refsValidInMemTb st.mem ty_28 (someEntry k0 k1 v0 v1)
      {} none [] [] = .ok ())
    (borrow : tbReborrowVal st none .default_ false ty_28
      (someEntry k0 k1 v0 v1) (.some (.seq [.seq [tag t, tag u]]))
      {} none [] [] = .ok (out, .some (.seq [.seq [tag a, tag b]])))
    (read : evalArgOperandsTb body_5.locals ls ts st ops =
      .ok ([(ty_25, pair k0 k1 v0 v1)], [.seq [tag t, tag u]], ls', ts', st)) :
    evalRvalueTb {} (some 0) body_5.locals ls ts st ty_28
      (.aggregateAdtEnum ty_28 1 ops) [] =
      .ok (someEntry k0 k1 v0 v1, .some (.seq [.seq [tag a, tag b]]),
        ls', ts', out) := by
  have typed : checkValV2List (argValues [(ty_25, pair k0 k1 v0 v1)])
      [ty_25] = true := rfl
  have step : tbValidateAndRetagAggregate st ty_28
      (.adtVal 1 (.tuple (argValues [(ty_25, pair k0 k1 v0 v1)])))
      (.some (.seq [.seq [tag t, tag u]])) {} none [] [] =
      .ok (.some (.seq [.seq [tag a, tag b]]), out) := by
    change tbValidateAndRetagAggregate st ty_28 (someEntry k0 k1 v0 v1)
      _ {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [valid, borrow]
    rfl
  simp only [evalRvalueTb,
    show layoutOfTyV2 ty_28 = some ⟨32, 3⟩ from rfl,
    show adtVariantsV2 ty_28 = some [ty_26, ty_27] from rfl,
    show Trusted.MirSemantics.getElem? [ty_26, ty_27] 1 = some ty_27 from rfl,
    read, typed, lookupLocalFacts, lookupPointeeSize, step]
  rfl

private abbrev result (d : Data) (i : Nat) :=
  pair (key d i) (key d (i + 1)) (value d i) (value d (i + 1))

private abbrev slots (d : Data) (i : Nat) :=
  (((EntrySlices.slots d i).set 51 (slot (result d i))).set 52 .dead).set
    53 .dead

private abbrev tags (t u v k a w b : Nat) :=
  (((EntrySlices.tags t u v k a w b).set 51 (.seq [tag u, tag v])).set
    52 .none).set 53 .none

private theorem finish (h : Ready d s)
    (ko : key d i ≤ key d (i + 1)) (kb : key d (i + 1) ≤ d.page.length)
    (vo : value d i ≤ value d (i + 1)) (vb : value d (i + 1) ≤ d.page.length)
    (valid : Valid s.mem x) (left : x.known 1 u) (right : x.known 1 v)
    (next : ∀ y j l, Valid s.mem y → Extends x y →
      y.known 1 j → y.known 1 l →
      Resume api tbProgramMeta post s stack y 5 body_5
        (someEntry (key d i) (key d (i + 1)) (value d i) (value d (i + 1)))
        (.some (.seq [.seq [tag j, tag l]]))) :
    Runs api tbProgramMeta post
      (atFrame s stack x 5 24 2 (slots d i) (tags t u v k a w b)) := by
  let f := stack.frame 5 24 2 (slots d i) (tags t u v k a w b)
  let st := { s with frames := f :: stack.rest }
  change Runs api tbProgramMeta post (x.apply st)
  let ⟨y, j, l, step, ok, grows, kj, vl⟩ :=
    pairReborrow (st := st) h rfl valid left right ko kb vo vb
  refine TbTrace.assign rfl rfl rfl rfl rfl (wrap (someValid (s := s) h ko kb vo vb)
    (someReborrow step) rfl) rfl rfl rfl ?_
  refine steps 6 rfl ?_
  exact next y j l ok grows kj vl y ok (.refl _) 28 0 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

-- The constructor takes a shared reference to each slice, returns them
-- together and then the caller wraps the pair in Some.
theorem invoke (h : Ready d s)
    (ko : key d i ≤ key d (i + 1)) (kb : key d (i + 1) ≤ d.page.length)
    (vo : value d i ≤ value d (i + 1)) (vb : value d (i + 1) ≤ d.page.length)
    (valid : Valid s.mem x) (left : x.known 1 u) (right : x.known 1 v)
    (next : ∀ y j l, Valid s.mem y → Extends x y →
      y.known 1 j → y.known 1 l →
      Resume api tbProgramMeta post s stack y 5 body_5
        (someEntry (key d i) (key d (i + 1)) (value d i) (value d (i + 1)))
        (.some (.seq [.seq [tag j, tag l]]))) :
    Runs api tbProgramMeta post (atFrame s stack x 5 23 10
      (EntrySlices.slots d i) (EntrySlices.tags t u v k a w b)) := by
  let f := stack.frame 5 23 10 (EntrySlices.slots d i)
    (EntrySlices.tags t u v k a w b)
  let st := x.apply {s with frames := f :: stack.rest}
  let k0 := key d i
  let k1 := key d (i + 1)
  let v0 := value d i
  let v1 := value d (i + 1)
  have good {l r : Nat} (order : l ≤ r) (bound : r ≤ d.page.length) :
      refsValidInMemTb s.mem refBytes (slice l r) {} none [] [] =
        .ok () := (pageSlice h order bound).1
  have refs : entryRefsValidTb {} s.mem 1 [refBytes, refBytes]
      (EntryNew.values k0 k1 v0 v1) [] = true := by
    simp only [entryRefsValidTb, tbRefsValidList, lookupLocalFacts,
      lookupPointeeSize, EntryNew.values, k0, k1, v0, v1,
      good ko kb, good vo vb]
    rfl
  let ⟨tree, y, ok, active, start, retagged⟩ :=
    EntryNew.retag (s := st) (d := d) valid h.found left right
      (pageSlice h ko kb).2 (pageSlice h vo vb).2
  have step := SharedCall.dispatch (s := st) (prog := api) (mi := tbProgramMeta)
    (x := x) (y := y) (f := f) (callee := body_10) (callerBody := body_5)
    (actuals := EntryNew.actual k0 k1 v0 v1) (before := [tag u, tag v])
    (after := [tag x.next, tag (x.next + 1)])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl refs rfl rfl start retagged
  refine .step step ?_
  refine EntryNew.run (s := s) h ok active.left active.right ko kb vo vb ?_
  intro z j l validZ yz kj vl
  refine SharedReturn.deliver (x := x) (callerBody := body_5) rfl rfl
    rfl rfl rfl (pairRefs (s := s) h ko kb vo vb) rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro p validP zp
  let ⟨q, exit, frame, fresh, okQ, xq, keep⟩ :=
    SharedPair.exitCall valid validP h.found (active.extend (yz.trans zp))
  refine ⟨q, exit, frame, fresh, ?_⟩
  intro here same
  let ⟨r, j', l', borrow, vr, qr, t1, t2⟩ :=
    pairReborrow h same okQ (keep _ _ (zp.keep _ _ kj))
      (keep _ _ (zp.keep _ _ vl)) ko kb vo vb
  refine ⟨r, _, _, _, borrow, rfl, ?_⟩
  refine steps 2 rfl ?_
  refine finish (s := s) (stack := stack) (x := r) (u := j') (v := l')
    (t := t) (k := k) (a := a) (w := w) (b := b)
    h ko kb vo vb vr t1 t2 ?_
  intro z i j vz rz
  exact next z i j vz ((xq.trans qr).trans rz)

end EntryCall
