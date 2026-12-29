-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall
import ReaderBounds
import SharedWord

namespace ReaderRanges
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

private abbrev empty := LocalSlot.immediate none
private abbrev args (i : Nat) : Slots :=
  [empty, slot (.ptr addr), slot (word i)]
private abbrev entryTags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 46 .none
private abbrev wordTags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 22 .none

-- Each endpoint uses ten locals. The discriminant and the temporary of
-- type `!` have no storage markers and start live.
private abbrev unused : Slots :=
  [.dead, .dead, .dead, .dead, .dead, empty, .dead, empty, .dead, .dead]

private abbrev loaded (n : Nat) : Slots :=
  [slot (word n), slot (.adtVal 0 (.tuple [word n])), .dead, .dead, .dead,
    empty, .dead, empty, .dead, .dead]

private abbrev pairSlots : Slots := [.dead, .dead, .dead]
private abbrev valueLocals : Slots :=
  [.dead] ++ unused ++ unused ++ pairSlots

private abbrev span (a b : Nat) : Val :=
  .range (UInt64.ofNat a) (UInt64.ofNat b)

private abbrev withKeys (i a b : Nat) : Slots :=
  args i ++ [slot (span a b)] ++ unused ++ unused

variable {s : StateTb} {x : Loans} {d : Data} {t i root a b c e : Nat}
  {stack : Stack} {post : TerminalOut → Prop}

private noncomputable abbrev api (root : Nat) := entryProgForBody program root

-- The two range methods make six calls to endpoint readers in total. Each site
-- determines the callee and the caller's frame before and after the read.
-- The arguments record the endpoints that earlier calls have returned.
private inductive Site where
  | keyStart
  | keyEnd (start : Nat)
  | valueStart (a b : Nat)
  | valueEnd (a b start : Nat)
  | wordStart
  | wordEnd (start : Nat)

private def Site.callee : Site → Nat × Body
  | .keyStart => (9, body_9)
  | .keyEnd _ => (1, body_1)
  | .valueStart .. | .wordStart => (8, body_8)
  | .valueEnd .. | .wordEnd _ => (2, body_2)

private def Site.liveSteps : Site → Nat
  | .keyStart | .valueStart .. | .wordStart => 5
  | .keyEnd _ | .valueEnd .. | .wordEnd _ => 4

private noncomputable def before (s : StateTb) (stack : Stack) (x : Loans)
    (i t : Nat) : Site → StateTb
  | .keyStart =>
    first s stack x 6 body_6 [.ptr addr, word i] [tag t, .none]
  | .keyEnd a => atFrame s stack x 6 4 4
    (args i ++ [empty] ++ loaded a ++ unused ++ valueLocals) (entryTags t)
  | .valueStart a b => atFrame s stack x 6 9 9
    (withKeys i a b ++ valueLocals) (entryTags t)
  | .valueEnd a b c => atFrame s stack x 6 14 4
    (withKeys i a b ++ [empty] ++ loaded c ++ unused ++ pairSlots)
    (entryTags t)
  | .wordStart =>
    first s stack x 4 body_4 [.ptr addr, word i] [tag t, .none]
  | .wordEnd a => atFrame s stack x 4 4 4
    (args i ++ [empty] ++ loaded a ++ unused) (wordTags t)

private noncomputable def after (s : StateTb) (stack : Stack) (x : Loans)
    (i t n : Nat) : Site → StateTb
  | .keyStart => before s stack x i t (.keyEnd n)
  | .keyEnd a => atFrame s stack x 6 9 4
    (args i ++ [empty] ++ loaded a ++ loaded n ++ valueLocals) (entryTags t)
  | .valueStart a b => before s stack x i t (.valueEnd a b n)
  | .valueEnd a b c => atFrame s stack x 6 19 4
    (withKeys i a b ++ [empty] ++ loaded c ++ loaded n ++ pairSlots)
    (entryTags t)
  | .wordStart => before s stack x i t (.wordEnd n)
  | .wordEnd a => atFrame s stack x 4 9 4
    (args i ++ [empty] ++ loaded a ++ loaded n) (wordTags t)

-- Both readers reborrow the receiver, copy the row index and branch on
-- the returned option. The continuation keeps all earlier loans, including
-- those for the receiver and the page.
private theorem endpoint {n : Nat} (site : Site) (h : Ready d s)
    (live : Live s x t) (small : n < 18446744073709551616)
    (cert : Call s site.callee.1 site.callee.2 (some i) opt
      (.optionVal (some (word n))) (.some .none))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (api root) tbProgramMeta post (after s stack z i t n site)) :
    Runs (api root) tbProgramMeta post (before s stack x i t site) := by
  have indexOk := word_ok (cert.small i rfl)
  have okWord := word_ok small
  let count := site.liveSteps
  cases site <;> (
    refine steps count rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
    intro y ok grows fresh
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl indexOk rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine invoke h (live.extend ok grows) fresh cert
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z valid more
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      SharedWord.tryBranchOption rfl (SharedWord.branch_ok small) rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 5 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl okWord rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl okWord rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    exact next z valid (grows.trans more)
  )

private theorem returnRanges (valid : Valid s.mem x)
    (hc : c < 18446744073709551616) (he : e < 18446744073709551616)
    (next : Resume (api root) tbProgramMeta post s stack x 6 body_6
      (.adtVal 1 (.tuple [.tuple [span a b, span c e]]))
      (.some (.seq [.seq [.none, .none]]))) :
    Runs (api root) tbProgramMeta post
      (after s stack x i t e (.valueEnd a b c)) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange hc he rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  change Runs (api root) tbProgramMeta post (atFrame s stack x 6 19 9
    (withKeys i a b ++ [slot (span c e)] ++ unused ++ unused ++ pairSlots)
    (entryTags t))
  refine steps 6 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 7 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next x valid (.refl _) 25 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

private theorem startBound {page data : Bytes} {m n : Nat}
    (field : Fields.Slice page m n data) (small : n < 18446744073709551616) :
    m < 18446744073709551616 := by
  rw [field.size] at small
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small

-- Check the actual layout of the range pair and the enclosing Option.
-- Return validation walks the fields and checks their offsets and layout
-- identities even though these fields do not contain any references.
private theorem someRanges (a b c d : UInt64) :
    Plain ty_32 (.adtVal 1 (.tuple [.tuple [.range a b, .range c d]])) := by
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

open ReaderBounds

theorem entryRanges (h : Ready d s) {i : Nat} (hi : i < d.rows.length)
    (ks : Call s 9 body_9 (some i) opt (.optionVal (some (word (key d i))))
      (.some .none))
    (ke : Call s 1 body_1 (some i) opt
      (.optionVal (some (word (key d (i + 1))))) (.some .none))
    (vs : Call s 8 body_8 (some i) opt (.optionVal (some (word (value d i))))
      (.some .none))
    (ve : Call s 2 body_2 (some i) opt
      (.optionVal (some (word (value d (i + 1))))) (.some .none)) :
    Call s 6 body_6 (some i) ty_32
      (.adtVal 1 (.tuple [.tuple [
        .range (UInt64.ofNat (key d i)) (UInt64.ofNat (key d (i + 1))),
        .range (UInt64.ofNat (value d i)) (UInt64.ofNat (value d (i + 1)))]]))
      (.some (.seq [.seq [.none, .none]])) := by
  have keBound := endBound h.fields.keys h.small (keys hi)
  have ksBound := startBound (h.fields.keys.field i (keys hi)) keBound
  have veBound := endBound h.fields.values h.small (values hi)
  have vsBound := startBound (h.fields.values.field i (values hi)) veBound
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fits (h.index hi),
    someRanges _ _ _ _, ?_⟩
  intro root x t live stack post next
  refine endpoint .keyStart h live ksBound ks ?_
  intro y vy g
  refine endpoint (.keyEnd _) h (live.extend vy g) keBound ke ?_
  intro z vz j
  have gz := g.trans j
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange ksBound keBound rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  change Runs (api root) tbProgramMeta post
    (before s stack z i t (.valueStart (key d i) (key d (i + 1))))
  refine endpoint (.valueStart _ _) h (live.extend vz gz) vsBound vs ?_
  intro w vw k
  have gw := gz.trans k
  refine endpoint (.valueEnd _ _ _) h (live.extend vw gw) veBound ve ?_
  intro u vu l
  refine returnRanges vu vsBound veBound ?_
  exact fun r vr m => next r vr ((gw.trans l).trans m)

-- The value range returns a pair of words. Both the inner struct and
-- the enclosing variant check that each endpoint fits in a usize.
private theorem wordsOk (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    checkValV2 (.tuple [word a, word b]) ty_21 = true := by
  change (checkValV2 (word a) usize && (checkValV2 (word b) usize && true)) =
    true
  rw [word_ok ha, word_ok hb]
  rfl

private theorem someWords
    (ok : checkValV2 (.tuple [word a, word b]) ty_21 = true) :
    Plain ty_24 (.adtVal 1 (.tuple [.tuple [word a, word b]])) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  change (checkValV2 (.tuple [word a, word b]) ty_21 && true) = true
  rw [ok]
  rfl

variable {tys : List MirTy} {ls ys : Slots} {ts us : TbTrace.Tags}
  {ops : List Operand} {dst : Nat}

private theorem pairWords
    (ok : checkValV2 (.tuple [word a, word b]) ty_21 = true)
    (read : evalArgOperandsTb tys ls ts s ops =
      .ok ([(usize, word a), (usize, word b)], [.none, .none], ys, us, s)) :
    evalRvalueTb {} (some dst) tys ls ts s ty_21 (.aggregateStruct ty_21 ops)
      [] = .ok (.tuple [word a, word b], .seq [.none, .none], ys, us, s) := by
  have valid : checkValV2List (argValues [(usize, word a), (usize, word b)])
      [usize, usize] = true := ok
  simp only [evalRvalueTb, read, valid]
  rfl

private theorem wrapWords
    (plain : Plain ty_24 (.adtVal 1 (.tuple [.tuple [word a, word b]])))
    (read : evalArgOperandsTb tys ls ts s ops =
      .ok ([(ty_21, .tuple [word a, word b])], [.seq [.none, .none]],
        ys, us, s)) :
    evalRvalueTb {} (some dst) tys ls ts s ty_24
      (.aggregateAdtEnum ty_24 1 ops) [] =
      .ok (.adtVal 1 (.tuple [.tuple [word a, word b]]),
        .some (.seq [.seq [.none, .none]]), ys, us, s) := by
  have valid : checkValV2List (argValues [(ty_21, .tuple [word a, word b])])
      [ty_21] = true := plain.typed
  -- Resolve the enum variant first so the rewrite of the argument list
  -- applies directly to the selected payload.
  simp only [evalRvalueTb,
    show layoutOfTyV2 ty_24 = some ⟨24, 3⟩ from rfl,
    show adtVariantsV2 ty_24 = some [ty_22, ty_23] from rfl,
    show Trusted.MirSemantics.getElem? [ty_22, ty_23] 1 = some ty_23 from rfl,
    read, valid]
  rfl

private theorem returnWords (valid : Valid s.mem x)
    (ok : checkValV2 (.tuple [word a, word b]) ty_21 = true)
    (next : Resume (api root) tbProgramMeta post s stack x 4 body_4
      (.adtVal 1 (.tuple [.tuple [word a, word b]]))
      (.some (.seq [.seq [.none, .none]]))) :
    Runs (api root) tbProgramMeta post
      (after s stack x i t b (.wordEnd a)) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (pairWords ok rfl) ok rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have plain := someWords ok
  refine TbTrace.assign rfl rfl rfl rfl rfl (wrapWords plain rfl)
    plain.typed rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next x valid (.refl _) 13 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

theorem valueRange (h : Ready d s) {i : Nat} (hi : i < d.rows.length)
    (vs : Call s 8 body_8 (some i) opt (.optionVal (some (word (value d i))))
      (.some .none))
    (ve : Call s 2 body_2 (some i) opt
      (.optionVal (some (word (value d (i + 1))))) (.some .none)) :
    Call s 4 body_4 (some i) ty_24
      (.adtVal 1 (.tuple [.tuple [word (value d i), word (value d (i + 1))]]))
      (.some (.seq [.seq [.none, .none]])) := by
  have veBound := endBound h.fields.values h.small (values hi)
  have vsBound := startBound (h.fields.values.field i (values hi)) veBound
  have ok := wordsOk vsBound veBound
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fits (h.index hi),
    someWords ok, ?_⟩
  intro root x t live stack post next
  refine endpoint .wordStart h live vsBound vs ?_
  intro y vy g
  refine endpoint (.wordEnd _) h (live.extend vy g) veBound ve ?_
  intro z vz j
  refine returnWords vz ok ?_
  exact fun r vr m => next r vr ((g.trans j).trans m)

end ReaderRanges
