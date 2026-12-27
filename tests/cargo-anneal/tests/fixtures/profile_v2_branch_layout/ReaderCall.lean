-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderSpec
import ReadRecord
import SharedEntry
import SharedGet
import KeySection

namespace ReaderEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec
open SharedHeap SharedFrame SharedUse CountRoots ReadMir TbTrace

abbrev actual := SharedMethod.actual 2
abbrev params := SharedMethod.params ty_2
abbrev tags := SharedCall.argTags

variable {page : Bytes} {bs : List AllocByte} {index : Option Nat} {fn : Nat}
  {b : Body}

noncomputable abbrev memory (page : Bytes) (bs : List AllocByte) :=
  entryMemoryWithCaller (Count.receiver page bs).callerMem

theorem typed (small : PageInput.fits index) :
    checkArgsMatchV2 (actual index) (params index) = true :=
  SharedMethod.typed rfl small

theorem refs (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (index : Option Nat) :
    entryRefsValidTb {} (memory page bs) 1 (params index) (actual index)
      [] = true := by
  have h : entryRefsValidTb {} (memory page bs) 1 (params none) (actual none)
      [] = true := valid.2.2.1
  cases index <;> exact h

-- A scalar index carries neither an ownership root nor an access
-- span. Reuse the full receiver check, including the backing slice.
theorem owns (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (index : Option Nat) :
    ownedTreeOkWithVTablesV2 [] (memory page bs) (params index)
      (actual index) = true := by
  have ok : ownedTreeOkV2 (memory page bs) (params none) (actual none) = true :=
    valid.2.2.2.2
  cases index <;> exact ok

theorem spans (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (index : Option Nat) :
    spansPairwiseDisjoint (tbEntryValueSpans {} (memory page bs) 1
      (params index) (actual index) []) = true := by
  have ok : spansPairwiseDisjoint (tbEntryValueSpans {} (memory page bs) 1
      (params none) (actual none) []) = true := valid.2.2.2.1 rfl
  cases index <;> exact ok

theorem accepted (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (small : PageInput.fits index)
    (args : (b.locals.drop 1).take b.argumentCount = params index)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) :
    ValidEntryArgsTb b (Reader.query page bs index) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  rw [args, tm, vt]
  cases index with
  | none => exact valid
  | some i =>
    exact ⟨valid.1, typed small, refs valid (some i),
      fun _ => spans valid (some i), owns valid (some i)⟩

noncomputable def seed (page : Bytes) (bs : List AllocByte)
    (index : Option Nat) : StateTb :=
  SharedEntry.seed (Count.receiver page bs).callerMem (params index)
    (actual index)

-- The two method signatures have the same allocation roots, even when
-- the index is supplied as a second argument.
noncomputable abbrev initial (page : Bytes) (bs : List AllocByte) :=
  SharedRoots.initial (Count.receiver page bs).callerMem

abbrev Supported := SharedEntry.Supported

-- The root return can deliver a plain value or reborrow the slices in
-- a borrowed result. Both paths begin with the same protected receiver.
theorem run {v : Val} {name : String}
    (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (found : Found (memory page bs) 2 56)
    (small : PageInput.fits index)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (identity : b.identity = name)
    (static : BodyStaticAdmittedTb program b = true)
    (args : (b.locals.drop 1).take b.argumentCount = params index)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) (support : Supported b)
    (exec : ∀ x, Valid (memory page bs) (initial page bs) →
      Valid (memory page bs) x → Active (initial page bs) x 2 →
      Runs (entryProgForBody program fn) tbProgramMeta
        (fun o => o = .returned ⟨v, (Count.receiver page bs).callerMem⟩)
        (first (seed page bs index) {id := 1} x fn b (actual index)
          (tags 3 index))) :
    Reader.Result fn name (Reader.query page bs index) v := by
  refine SharedEntry.run (obj := ty_2) (id := 2) (index := index)
    (cm := (Count.receiver page bs).callerMem)
    ?_ (accepted valid small args tm vt) body identity static rfl rfl
    args tm vt support rfl rfl ?_ (owns valid index) (spans valid index)
    ?_ rfl found rfl exec
  all_goals cases index <;> rfl

end ReaderEntry

namespace ReaderContext
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir
open SharedHeap SharedFrame SharedUse SharedSteps ReadRecord ReaderEntry TbTrace

-- Group the page and the receiver for the duration of a call chain.
-- Every read takes place in this memory. Only the frame stack and the
-- borrow trees change as the interpreter runs.
structure Data where
  c : Config
  rows : List Entry
  page : Bytes
  bs : List AllocByte

structure Ready (d : Data) (s : StateTb) : Prop where
  fields : Fields.LeafFields d.c d.page d.rows
  small : d.page.length < 9223372036854775808
  stored : CountReceiver.Fields d.page d.c.keyWidth d.c.valueWidth
    d.rows.length d.bs
  entry : ValidEntryArgsTb body_3 (Count.receiver d.page d.bs)
  mem : s.mem = memory d.page d.bs
  tags : s.memTags = [⟨2, 32, 2⟩]
  read : Conditions s.mem d.c d.rows.length
  found : Found s.mem 1 d.page.length

structure Live (s : StateTb) (x : Loans) (t : Nat) : Prop where
  valid : Valid s.mem x
  self : x.known 2 t
  page : x.known 1 2

variable {s : StateTb} {d : Data} {x y : Loans} {t : Nat}

theorem Live.extend (h : Live s x t) (ok : Valid s.mem y)
    (more : Extends x y) : Live s y t :=
  ⟨ok, more.keep _ _ h.self, more.keep _ _ h.page⟩

theorem Ready.len (h : Ready d s) : d.rows.length < 65536 :=
  h.read.count

theorem Ready.index (h : Ready d s) {i : Nat} (hi : i < d.rows.length) :
    i < 18446744073709551616 := Nat.lt_trans hi h.read.small

theorem Ready.ref (h : Ready d s) :
    refValidInMemTb s.mem .shared ty_2 (.ptr addr) {} none [] = .ok () := by
  rw [h.mem]
  have ref := ReaderEntry.refs h.entry none
  change entryRefsValidTb {} (memory d.page d.bs) 1 [.ref .shared ty_2]
    [.ptr addr] [] = true at ref
  let m := memory d.page d.bs
  unfold entryRefsValidTb tbRefsValidList at ref
  dsimp only at ref
  cases hv : refsValidInMemTb m (.ref .shared ty_2) (.ptr addr)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] with
  | error e =>
    dsimp only [m] at hv
    rw [hv] at ref
    cases ref
  | ok v => exact hv

-- Reborrowing the receiver for a nested method keeps the source tag.
theorem reborrow {k : Nat} {tys : List MirTy} {ls : Slots}
    {ts : TbTrace.Tags} (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr addr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} k tys ls ts (.ref .shared ty_2)
      (.ref .shared ⟨1, [.deref]⟩) (.ptr addr) (tag x.next)
      (fun y => y.known 2 x.next) := by
  intro st he
  have valid : Valid st.mem x := he.symm ▸ live.valid
  have found : Found st.mem 2 56 := he.symm ▸ h.read.key.found
  let ⟨y, step, ok, more, fresh⟩ :=
    borrow (p := addr) (len := 56) SharedRules.shared valid found live.self
      rfl (by decide)
  refine ⟨y, ?_, he ▸ ok, more, fresh⟩
  change evalRefRvalueTb {} k tys ls ts (x.apply st) (.ref .shared ty_2)
    .shared ⟨1, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb]
  rw [ty, val, tv]
  dsimp only [readSlotValTb, slot]
  have good : refValidInMemTb (x.apply st).mem .shared ty_2 (.ptr addr)
      (lookupLocalFacts k []) (lookupPointeeSize k []) [] = .ok () := by
    change refValidInMemTb st.mem .shared ty_2 (.ptr addr) {} none [] = _
    rw [he]
    exact h.ref
  rw [good]
  exact (show (match tbReborrowOnePtr (x.apply st) none .default_ false
          .shared false addr (tag t) {} 56 with
        | .error e => Except.error e
        | .ok (z, t') => .ok (Val.ptr addr, t', ls, ts, z)) = _
    from by rw [step])

end ReaderContext

namespace ReaderCall
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open SharedHeap SharedFrame SharedUse ReadRecord ReaderEntry ReaderContext
open SharedCall SharedRules SharedReturn

abbrev Method := SharedMethod.Method program ty_2
noncomputable abbrev Call :=
  SharedMethod.Call program tbProgramMeta 2 ty_2 Live

variable {d : Data} {s u : StateTb} {x : Loans} {t tagId root fn : Nat}
  {b : Body} {index : Option Nat} {ty : MirTy} {v : Val} {tv : TbTagVal}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs ys : Slots} {ts us : TbTrace.Tags}

theorem invoke (h : Ready d s) (live : Live s x t) (known : x.known 2 tagId)
    (cert : Call s fn b index ty v tv)
    (head : u.frames = f :: rest) (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call fn args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (typedArgs 2 ty_2 index, argTags tagId index, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  refine SharedMethod.invoke live.valid known h.read.key.found rfl rfl rfl
    ?_ ?_ rfl ?_ ?_ ?_ cert head same body block last term unwind place
    dest pending operands out saved next
  · rw [h.mem]
    exact ReaderEntry.refs h.entry index
  · cases index <;> rfl
  · rw [h.mem]; exact ReaderEntry.owns h.entry index
  · rw [h.mem]; exact ReaderEntry.spans h.entry index
  · intro y ok active
    exact ⟨ok, active.tagged, active.keep _ _ live.page⟩

end ReaderCall
