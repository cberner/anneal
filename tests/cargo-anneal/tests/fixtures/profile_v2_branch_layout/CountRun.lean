-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountRoots
import CountLoad
import ReadTypes
import SharedRules
import SharedRoots
import CountSteps
import TbTrace

namespace CountInit
open ReadMir Trusted.MirAst Trusted.MirSemantics CountRoots

abbrev params : List MirTy := [.ref .shared ty_2]
noncomputable abbrev caller := entryProgForBody program 3

noncomputable def beginFrame (cm : CallerMemory) (p : PtrVal)
    (st : MiriTbState) : StateTb :=
  let reg := regs cm
  let tags := tbSeedEntryMemTags reg.allocRootTags (entryMemoryWithCaller cm)
    params [.ptr p] [] []
  { reg with nextFrameId := 2, tbState := st, memTags := tags }

noncomputable def rootFrame (p : PtrVal) (tags : List TbTagVal) : FrameTb :=
  let vals := initLocalsLoop body_3 [.ptr p] 0 body_3.locals
  let locals := tbInitCallLocalTags 1 tags 0 body_3.locals
  FrameTb.mk 1 {defId := 3, blockIdx := 0, stmtIdx := 0, locals := vals}
    locals

noncomputable def enter (cm : CallerMemory) (p : PtrVal)
    (st : MiriTbState) : Except FaultKind StateTb :=
  let fr := beginFrame cm p st
  let raw := [Val.ptr p].map (tbStampValFromRoots fr.allocRootTags)
  match tbRetagParamsLoop {} fr (some 1) 1 params [.ptr p] raw [] with
  | .error k => .error k
  | .ok (retagged, tags) => .ok { retagged with frames := [rootFrame p tags] }

noncomputable def begun (cm : CallerMemory) : MiriTbState :=
  ⟨[⟨1, []⟩], (regs cm).tbState.allocTrees⟩

theorem start {q : Query} {p : PtrVal}
    (valid : ValidEntryArgsTb body_3 q) (args : q.args = [.ptr p]) :
    initStateTbWith caller tbProgramMeta q =
      enter q.callerMem p (begun q.callerMem) := by
  have hc := valid.1
  have typed : checkArgsMatchV2 q.args params = true := valid.2.1
  have ref : entryRefsValidTb {} (entryMemoryWithCaller q.callerMem) 1
      params q.args [] = true := valid.2.2.1
  have owns : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller q.callerMem)
      params q.args = true := by
    have ok : ownedTreeOkV2 (entryMemoryWithCaller q.callerMem)
        params q.args = true := valid.2.2.2.2
    rw [args] at ok ⊢
    exact ok
  have spans : spansPairwiseDisjoint
      (tbEntryValueSpans {} (entryMemoryWithCaller q.callerMem) 1 params q.args
        []) = true := valid.2.2.2.1 rfl
  unfold initStateTbWith
  rw [hc]
  change (if !checkArgsMatchV2 q.args params then Except.error FaultKind.unsupported
    else if !entryRefsValidTb {} (entryMemoryWithCaller q.callerMem) 1
      params q.args [] || !ownedTreeOkWithVTablesV2 []
        (entryMemoryWithCaller q.callerMem) params q.args then .error .undefined
    else if true && !spansPairwiseDisjoint
      (tbEntryValueSpans {} (entryMemoryWithCaller q.callerMem) 1 params q.args [])
      then .error .undefined
    else _) = _
  rw [typed, ref, owns, spans, args]
  change (match miriBeginFrame (regs q.callerMem).tbState 1 with
    | .err _ _ => Except.error FaultKind.undefined
    | .ok tb => enter q.callerMem p tb) = _
  rw [regs_begin_frame]
  rfl

noncomputable def entered (cm : CallerMemory) (p : PtrVal)
    (tb : MiriTbState) : StateTb :=
  let tag := (regs cm).nextTag
  { beginFrame cm p (begun cm) with
    tbState := tb
    nextTag := tag + 1
    frames := [rootFrame p [.ptrTag (some tag)]] }

theorem init_ok {q : Query} {p : PtrVal} {id root : Nat} {tb : MiriTbState}
    (valid : ValidEntryArgsTb body_3 q) (args : q.args = [.ptr p])
    (hp : p.allocId = some id)
    (hr : tbLookupRootTag id (regs q.callerMem).allocRootTags = some root)
    (borrow : miriReborrowTagRanged (entryMemoryWithCaller q.callerMem)
      (begun q.callerMem) (some 1) id (regs q.callerMem).nextTag root
      .shared false .fnEntry true {} p.offsetBytes.toNat 56 =
        .ok (tb, (regs q.callerMem).nextTag)) :
    initStateTbWith caller tbProgramMeta q =
      .ok (entered q.callerMem p tb) := by
  let cm := q.callerMem
  let fr := beginFrame cm p (begun cm)
  let tag := (regs cm).nextTag
  have mem : fr.mem = entryMemoryWithCaller cm := (regs_preserves cm).2.1
  have one : tbReborrowOnePtr fr (some 1) .fnEntry true .shared false p
      (.ptrTag (some root)) {} 56 =
      .ok ({fr with tbState := tb, nextTag := tag + 1}, .ptrTag (some tag)) := by
    unfold tbReborrowOnePtr
    rw [hp]
    dsimp only [tbExtractPtrTag?]
    rw [mem]
    change miriReborrowTagRanged (entryMemoryWithCaller cm) fr.tbState
      (some 1) id fr.nextTag root .shared false .fnEntry true {}
      p.offsetBytes.toNat 56 = .ok (tb, fr.nextTag) at borrow
    rw [borrow]
    dsimp only
    rw [Nat.beq_refl]
    rfl
  have retag := retag_single_shared (ty := ty_2) (st := fr) (size := 56)
    hp hr rfl one
  rw [start valid args]
  unfold enter
  dsimp only [params]
  rw [retag]
  rfl

end CountInit

namespace Count
open ReadMir Trusted.MirAst Trusted.MirSemantics CountRoots CountInit
open SharedHeap SharedRules

theorem run : CountLaw program tbProgramMeta := by
  intro b q p hb valid args clean
  have body : body_3 = b := Option.some.inj hb
  subst b
  let ⟨id, a, count, hp, ha, live, bound, cached, small, prov, read⟩ :=
    CountLoad.readCount q p valid args clean
  let cm := q.callerMem
  let m := entryMemoryWithCaller cm
  let ⟨root, _, hr, _⟩ := regs_root ha
  have found : Found m id a.bytes.length :=
    ⟨a, (miriFindAllocation_eq _ _).trans ha, live, rfl⟩
  let x := SharedRoots.initial cm
  have vx := SharedRoots.valid cm
  have tagged : x.known id root := ⟨_, found, hr⟩
  let ⟨tree, y, first, borrow, _, _, vy, active⟩ :=
    shared.beginCall m x vx id _ found root _ 56 true tagged bound
  have eq : begun cm = tree := MiriTbResult.ok.inj
    ((regs_begin_frame cm).symm.trans first)
  subst tree
  let ⟨z, access, _, _, vz, grows⟩ :=
    shared.read m y vy id _ found x.next (p.offsetBytes.toNat + 48) 8
      active.tagged bound
  let ⟨_, exit, _⟩ :=
    shared.exitCall m x z vx vz id _ found (active.extend grows)
  have hi := init_ok valid args hp hr borrow
  let st := entered cm p y.tree
  have mem : st.mem = m := (regs_preserves cm).2.1
  have hc : st.callerMem = cm := (regs_preserves cm).2.2
  rw [args] at read
  have mem' : st.mem = entryMemoryWithCaller q.callerMem := mem
  rw [← mem'] at read prov
  rw [← mem] at exit
  have steps := CountSteps.steps (st := st) (tag := x.next) rfl
    (by rw [hc]; exact valid.1) (by rw [hc, mem]) hp small read prov
    access exit
  rw [hc] at steps
  let ⟨_, start, done⟩ := steps
  exact ⟨count, cached, small,
    TbTrace.outcome hi (.step start (.done done rfl))⟩

theorem accessor : Accessor := ⟨rfl, rfl, ReadTypes.count, run⟩

theorem cached_unique {cm : CallerMemory} {p : PtrVal} {m n : Nat}
    (x : Cached cm p m) (y : Cached cm p n) : m = n := by
  let ⟨id, a, xs, hi, ha, hx, _, hm⟩ := x
  let ⟨j, b, ys, hj, hb, hy, _, hn⟩ := y
  have hid := Option.some.inj (hi.symm.trans hj)
  subst j
  have eq := Option.some.inj (ha.symm.trans hb)
  subst b
  have bytes := Option.some.inj (hx.symm.trans hy)
  subst ys
  exact hm.trans hn.symm

end Count
