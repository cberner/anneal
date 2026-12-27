-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountLoad
import CountReceiver
import CountSteps
import EditFlow
import WriterFrame

namespace EditCount
open Trusted.MirAst Trusted.MirSemantics TbTrace
open EditContext EditMir WriterHeap SharedCall
open SharedHeap (Found)
open SharedUse (usize)
open Spec (word)
open PageInput (view width)

variable {d : Data} {s u : StateTb} {x : Heap} {i : EditFlow.Spill}
  {t root n : Nat}

-- Entry validates the whole accessor, including the page slice, even
-- though the method only loads the cached count.
private theorem refs (h : Backing d s)
    (found : findAllocation i.id s.mem.allocations = some i.slot)
    (fields : CountReceiver.Fields d.page d.kw d.vw n i.bytes) :
    entryRefsValidTb {} s.mem 1 [.ref .shared ty_4] [.ptr (pointer i.id)] [] = true ∧
      ownedTreeOkWithVTablesV2 [] s.mem [.ref .shared ty_4] [.ptr (pointer i.id)] = true ∧
      spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
        [.ref .shared ty_4] [.ptr (pointer i.id)] []) = true := by
  let v := Val.tuple [view d.page, width d.kw, width d.vw, word n]
  have room : checkRefAllocTb s.mem i.id 0 56 (some 3) .shared =
      .ok i.slot := by
    have size : isInBounds i.slot 0 56 = true :=
      Nat.ble_eq_true_of_le (Nat.le_of_eq fields.length.symm)
    simp only [checkRefAllocTb, found, size]
    rfl
  have whole : decodeValV2 profileV2TargetEndian ty_4
      ((i.slot.bytes.drop 0).take 56) = .ok (some v) := by
    change decodeValV2 profileV2TargetEndian ty_4 (i.bytes.take 56) = _
    rw [List.take_of_length_le (Nat.le_of_eq fields.length)]
    exact fields.decoded
  have outer : refsValidInMemTb s.mem (.ref .shared ty_4)
      (.ptr (pointer i.id)) (lookupLocalFacts 1 []) (lookupPointeeSize 1 [])
      [] [] = .ok () := by
    change (match checkRefAllocTb s.mem i.id 0 56 (some 3) .shared with
      | .error k => Except.error k
      | .ok a => tbDecodeOwnedValid s.mem false [i.id] ty_4
          ((a.bytes.drop 0).take 56)) = .ok ()
    rw [room]
    dsimp only [tbDecodeOwnedValid]
    rw [whole]
    unfold v
    cases d.kw <;> cases d.vw <;> rfl
  have load : tbLoadRefPointee s.mem ty_4 (.ptr (pointer i.id)) =
      .ok (some v) := by
    unfold tbLoadRefPointee
    rw [show layoutOfTyV2 ty_4 = some ⟨56, 3⟩ from rfl]
    dsimp only [pointer]
    rw [found]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, whole]
  have slice : refValidInMemTb s.mem .shared (.slice (.int .i8 false))
      (view d.page) {} none = .ok () :=
    WriterBytes.sliceRef (req := .shared) h.page (fun _ => rfl)
      (Nat.le_of_eq (Nat.zero_add _)) h.stored.small
  have nested : tbEntryNestedRefsValid s.mem (.ref .shared ty_4)
      (.ptr (pointer i.id)) = .ok () := by
    change (match tbLoadRefPointee s.mem ty_4 (.ptr (pointer i.id)) with
      | .error e => Except.error e
      | .ok none => .ok ()
      | .ok (some dv) => tbNestedRefsValidAt s.mem 2 ty_4 dv) = _
    rw [load]
    dsimp only [v, tbNestedRefsValidAt, tbNestedRefsWalk, tbNestedRefsWalkList]
    rw [tbNestedRefsWalk, slice]
    cases d.kw <;> cases d.vw <;> rfl
  -- The spill points at the page. Account for both shared loans
  -- when checking the value's roots and the call's access spans.
  let arg := MirTy.ref .shared ty_4
  let ptr := pointer i.id
  let spans := [(false, 1, 0, (UInt64.ofNat d.page.length).toNat)]
  have loans : tbOwnerBorrowSpans s.mem arg (.ptr ptr) = .ok spans := by
    have shape : spans = [(false, 1, 0, (UInt64.ofNat d.page.length).toNat * 1)] := by
      rw [Nat.mul_one]
    unfold tbOwnerBorrowSpans
    rw [load, shape]
    unfold v
    cases d.kw <;> cases d.vw <;> rfl
  have stored : loadNonemptySlotV2 s.mem ty_4 ⟨i.id, 0⟩ = .ok (some v) := by
    change (match readBytes s.mem ⟨i.id, 0⟩ 56 3 with
      | .error k => Except.error k
      | .ok data => decodeValV2 profileV2TargetEndian ty_4 data) = _
    have size : isInBounds i.slot 0 56 = true :=
      Nat.ble_eq_true_of_le (Nat.le_of_eq fields.length.symm)
    simp only [readBytes, found, size]
    exact whole
  have viewSpan : addByteViewSpanV2 s.mem (arg, .ptr ptr) [] = spans := by
    change (match loadNonemptySlotV2 s.mem ty_4 ⟨i.id, 0⟩ with
      | .ok (some w) =>
        match byteViewSliceV2 ty_4 w with
        | some (_, q, z) =>
          match q.allocId with
          | some id => [(false, id, q.offsetBytes.toNat, z.toNat)]
          | none => []
        | none => []
      | _ => []) = _
    rw [stored]
    rfl
  have owned : ownedRootsWithVTablesV2 [] s.mem arg (.ptr ptr) =
      some [(false, some i.id, []), (false, some 1, [])] := by
    change some ((false, some i.id, []) :: embeddedRootsV2
      (addByteViewSpanV2 s.mem (arg, .ptr ptr) [])) = _
    rw [viewSpan]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [outer, nested, tbOwnerBorrowSpanList, loans, ownedRootsListWithVTablesV2, owned]
    rfl
  · rw [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, owned]
    rfl
  · unfold tbEntryValueSpans
    rw [loans]
    rfl

private theorem readCount {m : MemoryState} {ls : Slots} {ts : TbTrace.Tags}
    (found : findAllocation i.id m.allocations = some i.slot)
    (fields : CountReceiver.Fields d.page d.kw d.vw n i.bytes)
    (clean : tbBytesHaveNoProv ((i.bytes.drop 48).take 8) = true)
    (alloc : Found m i.id 56) (valid : Valid m x)
    (known : (x.path i.id).reader t)
    (val : Trusted.MirSemantics.getElem? ls 1 =
      some (slot (.ptr (pointer i.id))))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    WriterSteps.Reads x m {} 0 body_3.locals ls ts usize
      (.use (.copy ⟨1, [.deref, .field 3 usize]⟩))
      (word n) .none (fun _ => True) := by
  intro st mem
  subst m
  -- The field copy needs the concrete Tree Borrows step. Keep its
  -- resulting tree to prove that the caller can still use its tags.
  let ⟨tree, step, tracks, frames, same⟩ := rules.ranged i.id 56 _ _
    (valid.tracks _ _ alloc) (valid.protected _) t .read
    .visitChildrenOfAccessed 48 8 ⟨.inl (.inr known), fun e => nomatch e⟩
    (by decide)
  let y := {x with tree}
  have room : isInBounds i.slot 0 56 = true :=
    Nat.ble_eq_true_of_le (Nat.le_of_eq fields.length.symm)
  have get := CountLoad.projectedRead (tys := body_3.locals)
    (p := pointer i.id) rfl val rfl found rfl room rfl
    (show 48 < Nat.pow 2 64 by decide) fields.count
  have prov : tbCheckMemProvOk st.mem i.id 48 8 usize (word n) = true := by
    rw [tbCheckMemProvOk, found]
    exact clean
  have read := CountSteps.read_field (st := x.apply st) (p := pointer i.id)
    (tys := body_3.locals) rfl val tv rfl get prov step
  let ⟨ok, kept⟩ := valid.preserve (y := y) alloc tracks same frames rfl rfl rfl
  refine ⟨y, ?_, ok, kept, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  rfl

/-- Run `LeafAccessor::num_pairs` on the spilled accessor. The caller
receives an untagged count and keeps its loans after the protector ends. -/
theorem invoke {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
    {parent : Body} {bb : BasicBlock} {dst target : Nat}
    {args : List Operand} {aa : UnwindAction} {old : Option Val}
    {xs ys : Slots} {ts us : TbTrace.Tags}
    (h : Backing d s)
    (found : findAllocation i.id s.mem.allocations = some i.slot)
    (fields : CountReceiver.Fields d.page d.kw d.vw n i.bytes)
    (clean : tbBytesHaveNoProv ((i.bytes.drop 48).take 8) = true)
    (bound : n < 65536) (valid : Valid s.mem x)
    (known : (x.path i.id).reader t)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (api root) f.frame = some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call 3 args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some usize)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (typedArgs i.id ty_4 none, argTags t none, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts (word n) .none = some (ys, us))
    (next : ∀ z, Valid s.mem z → Preserves x z →
      Runs (api root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (api root) tbProgramMeta post u := by
  let st := x.apply {s with frames := f :: rest}
  have shape : st = u := by rw [head] at same; exact same
  rw [← shape] at operands ⊢

  have alloc : Found s.mem i.id 56 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans found, rfl, fields.length⟩
  let ⟨y, step, ok, active⟩ := protect (s := st) (p := pointer i.id)
    (len := 56) valid alloc (.inr known) rfl (Nat.le_refl 56) true
  have retagged : tbRetagParamsLoop {} ((beginHeap x).apply st)
      (some x.frame) 1 [.ref .shared ty_4] [.ptr (pointer i.id)] [tag t] [] =
      .ok (y.apply st, [tag x.next]) := by
    have tagged : tbReborrowVal ((beginHeap x).apply st) (some x.frame)
        .fnEntry true (.ref .shared ty_4) (.ptr (pointer i.id)) (tag t)
        {} none [] [] = .ok (y.apply st, tag x.next) := step
    rw [tbRetagParamsLoop]
    dsimp only [lookupLocalFacts, lookupPointeeSize]
    rw [tagged]
    rfl

  have m : SharedMethod.Method program ty_4 3 body_3 none usize := by
    constructor <;> rfl
  have tm : lookupBodyTbMeta 3 body_3.tbMeta tbProgramMeta.bodyMeta = {} := rfl
  let ⟨entryRefs, owned, spans⟩ := refs (s := s) h found fields
  have entered := dispatch (s := st) (prog := api root) (mi := tbProgramMeta)
    (x := loans x) (y := loans y) rfl rfl body block last term unwind place
    dest m.body m.admitted m.raw m.heap rfl m.empty m.ret m.same operands out tm
    m.args rfl rfl entryRefs owned spans
    (beginFrame valid).1 retagged
  refine .step entered ?_

  have plain := SharedReturn.Plain.word (Nat.lt_trans bound (by decide))
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (readCount found fields clean alloc ok active.tagged rfl rfl)
    plain.typed rfl rfl ?_
  intro w validW grows _

  let ⟨tree, exit, validZ, kept⟩ :=
    releaseCall valid validW (active.extend grows)
  let z := {w with tree}
  let caller := { f with
    frame := { f.frame with locals := xs }, localTags := ts }
  have body' : activeFrameBody (api root) caller.frame = some parent := body
  refine SharedReturn.transfer (prog := api root) (s := s) (rest := rest)
    (x := loans x) (w := loans w)
    (caller := caller) (tv := .none) rfl m.body m.ret tm
    plain.typed (plain.valid _) (plain.spans _) (plain.owned _)
    body' block last term pending dest ?_
    0 1 [slot (word n), slot (.ptr (pointer i.id))] [.none, tag x.next]
    _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  exact ⟨loans z, exit, rfl, rfl, fun _ _ =>
    ⟨loans z, .none, ys, us, plain.reborrow _ _, saved, next z validZ kept⟩⟩

end EditCount
