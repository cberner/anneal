-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Memory
import Anneal.Framework
import Anneal.MiriTreeBorrows.Vectors

/-! Blocks 0 to 3 of the kernel: it reads the matrix for the scalar from the
table and copies it to each lane of a vector. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Fields
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

/-! ## The table of matrices -/

noncomputable abbrev word : MirTy := .int .i64 false

/-- The bytes of `AFFINE_MUL_TABLE`, which the third statement of the kernel
copies to a local. -/
noncomputable def tableBytes : List RodataByte :=
  match Captured.body_0.basicBlocks with
  | ⟨_ :: _ :: .assign _ (.use (.constant ⟨_, .rodataBytes bytes⟩)) :: _, _,
      _⟩ :: _ => bytes
  | _ => []

/-- The table as the machine decodes it. -/
noncomputable def decoded : Except FaultKind (Option Val) :=
  decodeValV2 profileV2TargetEndian (.array word 256)
    (tableBytes.map rodataByteToAllocByte)

noncomputable def table : List Val :=
  match decoded with
  | .ok (some (.array vs)) => vs
  | _ => []

/-- Whether these are 256 numbers. -/
noncomputable def isTable : Except FaultKind (Option Val) → Bool
  | .ok (some (.array vs)) =>
    Nat.beq vs.length 256 && vs.all fun v => checkValV2 v word
  | _ => false

theorem table_check : isTable decoded = true := by
  decide +kernel

theorem table_decodes : decoded = .ok (some (.array table)) := by
  have h := table_check
  unfold table
  generalize decoded = r at h ⊢
  match r, h with
  | .ok (some (.array _)), _ => rfl

theorem of_isTable {vs : List Val}
    (h : isTable (.ok (some (.array vs))) = true) :
    vs.length = 256 ∧ vs.all (fun v => checkValV2 v word) = true :=
  ⟨nat_eq_of_beq (bool_and_left h), bool_and_right h⟩

theorem table_facts : table.length = 256 ∧
    table.all (fun v => checkValV2 v word) = true :=
  of_isTable (vs := table) (table_decodes ▸ table_check)

theorem table_at {i : Nat} (hi : i < 256) :
    ∃ v, Trusted.MirSemantics.getElem? table i = some v ∧
      checkValV2 v word = true := by
  have h : ∀ (vs : List Val) (i : Nat), i < vs.length →
      vs.all (fun v => checkValV2 v word) = true →
      ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
        checkValV2 v word = true := by
    intro vs
    induction vs with
    | nil => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | cons v vs ih =>
      intro i hi ha
      cases i with
      | zero => exact ⟨v, rfl, bool_and_left ha⟩
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi) (bool_and_right ha)
  exact h table i (by rw [table_facts.1]; exact hi) table_facts.2

/-- `AFFINE_MUL_TABLE[i]`, for a table `vs`. -/
theorem read_table {ls : List LocalSlot} {ts : List TbTagVal} {st : StateTb}
    {i : Nat} {v : Val} {vs : List Val} (hlen : vs.length = 256) (hi : i < 256)
    (hv : Trusted.MirSemantics.getElem? vs i = some v)
    (hslot : Trusted.MirSemantics.getElem? ls 4 =
      some (.immediate (some (.array vs))))
    (htag : (Trusted.MirSemantics.getElem? ts 4).getD .none = .none)
    (hidx : Trusted.MirSemantics.getElem? ls 5 =
      some (.immediate (some (usize i)))) :
    evalOperandToSlotTb Captured.body_0.locals ls ts st
        (.copy ⟨4, [.index 5]⟩) = .ok (word, some v, .none, ls, ts, st) := by
  have hbits : (BitVec.ofNat 128 i).toNat = i :=
    usize_bits (Nat.lt_trans hi (by decide))
  have hidx' : readIndexLocalV2 Captured.body_0.locals ls st.mem 5 = .ok i := by
    unfold readIndexLocalV2
    rw [hidx]
    exact congrArg Except.ok hbits
  have hres : resolveIndexProjsV2 Captured.body_0.locals ls st.mem [.index 5] =
      .ok [.constantIndex i (i + 1) false] := by
    unfold resolveIndexProjsV2
    rw [hidx']
    rfl
  have hoff : constantIndexOffset 256 i (i + 1) false = .ok i := by
    unfold constantIndexOffset
    rw [(nat_ble_iff (i + 1) 256).mpr hi, nat_blt_true hi]
    rfl
  have hproj : projectValFieldV2 (.array word 256) (.array vs)
      [.constantIndex i (i + 1) false] = .ok (word, v) := by
    unfold projectValFieldV2 projectOneElemV2
    dsimp only
    rw [hlen, hoff]
    dsimp only
    rw [hv]
    rfl
  have hread : readPlaceV2 Captured.body_0.locals ls st.mem false
      ⟨4, [.index 5]⟩ = .ok (word, some v, ls, st.mem) := by
    unfold readPlaceV2
    rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 4 =
      some (.array word 256) from rfl, hslot]
    dsimp only
    rw [hres]
    dsimp only
    rw [hproj]
    rfl
  dsimp only [evalOperandToSlotTb]
  unfold readPlaceTb
  rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 4 =
    some (.array word 256) from rfl, hslot, htag]
  dsimp only
  have htouch : tbTouchIndexProjs Captured.body_0.locals ls st [.index 5] =
      .ok st := by
    unfold tbTouchIndexProjs
    rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 5 =
      some (.int .isize false) from rfl, hidx]
    rfl
  rw [ite_eq_right (fun h => nomatch h)]
  dsimp only
  rw [htouch, hres]
  dsimp only
  rw [hread]
  dsimp only
  rw [hslot]
  refine (congrArg (fun t => (Except.ok (word, some v,
    tbProjectValField (.array word 256) (.array vs) t
      [.constantIndex i (i + 1) false], ls, ts, st) : Except FaultKind _))
    htag).trans ?_
  have hone : projectOneElemV2 (.array word 256) (.array vs)
      (.constantIndex i (i + 1) false) = .ok (word, v) := by
    unfold projectOneElemV2
    dsimp only
    rw [hlen, hoff]
    dsimp only
    rw [hv]
    rfl
  unfold tbProjectValField
  rw [hone]
  rfl

/-- The constant with the table. -/
theorem table_const {tys : List MirTy} {ls : List LocalSlot}
    {ts : List TbTagVal} {st : StateTb} {vs : List Val}
    (h : decoded = .ok (some (.array vs))) :
    evalOperandToSlotTb tys ls ts st
        (.constant ⟨.array word 256, .rodataBytes tableBytes⟩) =
      .ok (.array word 256, some (.array vs), .none, ls, ts, st) := by
  have hdecoded : decodeValV2 profileV2TargetEndian (.array word 256)
      (tableBytes.map rodataByteToAllocByte) =
        .ok (some (.array vs)) := h
  have hread : evalOperandToSlotV2 tys ls st.mem
      (.constant ⟨.array word 256, .rodataBytes tableBytes⟩) =
        .ok (.array word 256, some (.array vs), ls, st.mem) := by
    unfold evalOperandToSlotV2
    dsimp only
    rw [show isSupportedV2DataTy (.array word 256) = true from rfl, hdecoded]
    rfl
  dsimp only [evalOperandToSlotTb]
  rw [hread]

/-! ## Runs -/

/-- From the state `s`, the kernel ends with an outcome that `post` permits.
This is a structure, so that Lean does not run the kernel to compare two
states. -/
structure Run (has : X86Feature → Bool) (post : TerminalOut → Prop)
    (s : StateTb) : Prop where
  run : ∃ fuel, execOutcomeStateTb (prog has) {} post (fun _ => False) fuel s

namespace Run

variable {has : X86Feature → Bool} {post : TerminalOut → Prop} {s s' : StateTb}

theorem step (h : evalStepTbWith (prog has) {} 0 s = .step s')
    (h' : Run has post s') : Run has post s :=
  let ⟨_, h'⟩ := h'.run
  ⟨_, Steps.step h h'⟩

theorem steps (k : Nat) (h : runNStepsTb (prog has) {} k s = some s')
    (h' : Run has post s') : Run has post s :=
  let ⟨_, h'⟩ := h'.run
  ⟨_, Steps.steps k h h'⟩

theorem done {out : TerminalOut}
    (h : evalStepTbWith (prog has) {} 0 s = .done out) (h' : post out) :
    Run has post s :=
  ⟨1, Steps.done (n := 0) h h'⟩

/-- `k` steps, and then the assignment of a `usize` to a local. -/
theorem set_int {k d x : Nat} {s1 s2 : StateTb} {body : Body} {bb : BasicBlock}
    {f : FrameTb} {rv : Rvalue} {old : Option Val} {ls1 ls2 : List LocalSlot}
    {ts1 ts2 : List TbTagVal} (hx : x < 2 ^ 64)
    (h1 : runNStepsTb (prog has) {} k s = some s1)
    (hc : Cursor (prog has) s1 f [] body bb)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨d, []⟩ rv))
    (hty : placeStaticTyV2 body.locals ⟨d, []⟩ = some (.int .isize false))
    (hrv : evalRvalueTb (lookupBodyTbMeta f.frame.defId body.tbMeta []) (some d)
      body.locals f.frame.locals f.localTags s1 (.int .isize false) rv
        body.vtables = .ok (usize x, .none, ls1, ts1, s1))
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate old))
    (hls : Trusted.MirSemantics.setElem? ls1 d (.immediate (some (usize x))) =
      some ls2)
    (hts : Trusted.MirSemantics.setElem? ts1 d .none = some ts2)
    (hcopy : checkAssignCopyHazardV2 body.locals f.frame.locals s1.mem
      (.local d) (.int .isize false) rv = .ok ())
    (hs2 : { s1 with frames := [{ f with
        frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls2 }
        localTags := ts2 }] } = s2)
    (h : Run has post s2) : Run has post s :=
  steps k h1 (step (Eq.trans (assign hc hstmt hty hrv hslot (usize_valid hx) hls
    hts hcopy) (congrArg _ hs2)) h)

end Run

noncomputable abbrev u8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

theorem u8_bits {n : Nat} (h : n < 256) : (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem u8_valid {n : Nat} (h : n < 256) : checkValV2 (u8 n) byte = true :=
  checkVal_scalar_of_toNat_lt (w := .i8) (s := false) (x := BitVec.ofNat 128 n)
    (by rw [u8_bits h]; exact h)

/-- `tbAccessMem` of a pointer with a tag. -/
theorem access_mem {st : StateTb} {aid : AllocId} {tag off off' size : Nat}
    {kind : MiriAccessKind} {tb : MiriTbState} (hoff : off' = off)
    (h : miriPerformRangedAccess st.tbState aid tag off size kind
      .visitChildrenOfAccessed = .ok tb) :
    tbAccessMem st (some aid) (some tag) off' size kind =
      .ok { st with tbState := tb } := by
  subst hoff
  unfold tbAccessMem
  dsimp only
  rw [h]

/-- The scalar is the byte `b` in the allocation `a`. -/
structure Scalar (e : Env) (m : MemoryState) (a : Allocation) (b : Nat) :
    Prop where
  lt : b < 256
  held : Held m e.aid₂ a e.off₂.toNat ⟨1, 0⟩ octet (.tuple [u8 b])
  field : Held m e.aid₂ a (e.off₂.toNat + 0) ⟨1, 0⟩ byte (u8 b)
  valid : refValidInMem m .shared octet e.scalar = .ok ()
  plain : tbValBytesProvOk ((a.bytes.drop (e.off₂.toNat + 0)).take 1) (u8 b)
    byte = true

section

variable {e : Env} {m : MemoryState} {x : Trees} {spans : List Span}
  {root : AllocId → Nat} {tags : Nat → Nat} {F : List MiriFrameProtectors}
  {ops : List Op} {post : TerminalOut → Prop}

/-- What `scalar.byte()` does to the borrow trees. -/
abbrev byteOps (fid i p : Nat) (ops : List Op) : List Op :=
  .reborrow i p (p + 1) .shared none false ::
    callOps .shared true fid i (p + 1) (p + 2) [.access i (p + 2) .read] ops

/-- `Octet::byte` at statement `i`, called at the end of block 0. -/
noncomputable def _root_.Kernel.Env.inByte (e : Env) (m : MemoryState)
    (x : Trees) (fid i : Nat) (vs : List Val) (ret : Slot) (tag : TbTagVal) :
    StateTb :=
  let caller := e.at_ m x 0 7 [3, 5, 6, 7] [val 0 .unit, val 4 (.array vs)]
  { caller with frames := {
      frameId := fid
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := i
        locals := [ret.1, .immediate (some e.scalar)]
        retDst? := some ⟨6, []⟩, retTarget? := some 1 }
      localTags := [ret.2, tag] } :: caller.frames }

/-- `AFFINE_MUL_TABLE[scalar.byte() as usize]`, up to the end of the call. -/
theorem scalar_byte {a : Allocation} {b i p : Nat} {vs : List Val}
    (hvs : decoded = .ok (some (.array vs)))
    (hvalid : checkValV2 (.array vs) (.array word 256) = true)
    (hs : Scalar e m a b)
    (h : Runs spans root tags x.tb F (byteOps x.fid i p ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨e.aid₂, e.off₂.toNat, 1⟩)
    (hF : Nests F x.fid i (p + 2))
    (htag : e.tag₂ = .ptrTag (some (tagsFrom (root e.aid₂) tags p)))
    (hnew₁ : tagsFrom (root e.aid₂) tags (p + 1) = x.nt)
    (hnew₂ : tagsFrom (root e.aid₂) tags (p + 2) = x.nt + 1)
    (hk : ∀ tb, Runs spans root tags tb F ops → Run e.has post
      (e.at_ m ⟨tb, x.fid + 1, x.nt + 2, x.roots⟩ 1 0 [3, 5, 7]
        [val 0 .unit, val 4 (.array vs), val 6 (u8 b)])) :
    Run e.has post (e.at_ m x 0 0 [] [val 0 .unit]) := by
  let l := [val 0 .unit, val 4 (.array vs)]
  have hlive : Live m .shared ⟨e.aid₂, e.off₂.toNat, 1⟩ :=
    ⟨a, hs.held.find, hs.held.live, fun h => nomatch h⟩
  have hpoints : Points octet e.scalar ⟨e.aid₂, e.off₂.toNat, 1⟩ :=
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  refine .steps (s' := e.at_ m x 0 2 [3, 4] [val 0 .unit]) 2 rfl ?_
  refine .step (s' := e.at_ m x 0 3 [3] l) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use (table_const hvs) rfl) rfl hvalid rfl
      rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 0 6 [3, 5, 6, 7] l) 3 rfl ?_
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ m x 0 6 [3, 5, 6, 7] l)
    (req := .shared) (pt := octet) (v := e.scalar) (vtables := []) (sff := [])
    h hi rfl (by rw [hspan]; exact hpoints) (by rw [hspan]; exact hlive)
    (by rw [hspan]; exact hnew₁)
  rw [hspan] at h1
  let x1 : Trees := ⟨tb1, x.fid, x.nt + 1, x.roots⟩
  let t1 : TbTagVal := .ptrTag (some x.nt)
  refine .step (s' := e.at_ m x1 0 7 [3, 5, 6] (l ++ [val 7 e.scalar t1]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl htag rfl
      hs.valid h1) rfl rfl rfl rfl rfl) rfl) ?_
  let l7 := l ++ [val 7 e.scalar t1]
  let ⟨hF1, hF2, hF3, hF4⟩ := hF
  let ⟨tb2, h2, hr2⟩ := hr1.enter hF1
  let x2 : Trees := ⟨tb2, x.fid + 1, x.nt + 1, x.roots⟩
  let ⟨tb3, h3, hr3⟩ := reborrow (st := e.at_ m x2 0 7 [3, 5, 6] l7)
    (req := .shared) (pt := octet) (v := e.scalar) (vtables := []) (sff := [])
    hr2 hi hF2 (by rw [hspan]; exact hpoints) (by rw [hspan]; exact hlive)
    (by rw [hspan]; exact hnew₂)
  rw [hspan] at h3
  dsimp only at h3
  rw [hnew₁] at h3
  let x3 : Trees := ⟨tb3, x.fid + 1, x.nt + 2, x.roots⟩
  let t2 : TbTagVal := .ptrTag (some (x.nt + 1))
  refine .step (s' := e.inByte m x3 x.fid 0 vs (.immediate none, .none) t2)
    (Calls.call ⟨rfl, rfl, rfl⟩ rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
      (refs_of_list (Calls.refs_valid hs.valid rfl rfl rfl) rfl) rfl rfl h2
        (retag h3 rfl) rfl) ?_
  let ⟨tb4, h4, hr4⟩ := hr3.access hi
  rw [hspan] at h4
  dsimp only at h4
  rw [hnew₂] at h4
  let x4 : Trees := ⟨tb4, x.fid + 1, x.nt + 2, x.roots⟩
  refine .step (s' := e.inByte m x4 x.fid 1 vs (.immediate (some (u8 b)), .none)
      t2)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use (load_field rfl rfl rfl rfl
      rfl hs.held hs.field (u64_toNat_lt _) hs.plain (access_mem rfl h4) rfl)
      rfl) rfl (u8_valid hs.lt) rfl rfl rfl) rfl) ?_
  let ⟨tb5, h5, hr5⟩ := exit_protected (m := m) hr4 hF3 (by
    dsimp only [List.all]
    rw [hi]
    rfl) (fun q hq => by
      cases hq with
      | head => rw [hspan]; exact hlive
      | tail _ h => cases h)
  have hr5 : Runs spans root tags tb5 F ops := Eq.mp
    (congrArg (fun F => Runs spans root tags tb5 F ops) hF4) hr5
  exact .step (s' := e.at_ m ⟨tb5, x.fid + 1, x.nt + 2, x.roots⟩ 1 0 [3, 5, 7]
      [val 0 .unit, val 4 (.array vs), val 6 (u8 b)])
    (Eq.trans (Calls.return_to ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
      (exit_frame h5 rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (u8_valid hs.lt) rfl rfl) rfl)
    (hk tb5 hr5)

end

/-! ## Casts -/

theorem cast_int {tmeta : TbTypeMeta} {d : Option LocalId} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {st st' : StateTb}
    {opnd : Operand} {v v' : Val} {tag : TbTagVal} {srcTy ty : MirTy}
    {vtables : List VTableDesc}
    (h : evalOperandToSlotTb tys ls ts st opnd =
      .ok (srcTy, some v, tag, ls', ts', st'))
    (hsrc : isIntLikeTy srcTy = true) (hv : evalIntToIntCast v ty = .ok v') :
    evalRvalueTb tmeta d tys ls ts st ty (.cast .intToInt opnd ty) vtables =
      .ok (v', .none, ls', ts', st') := by
  dsimp only [evalRvalueTb]
  rw [h]
  dsimp only
  rw [hsrc, mirTy_beq_refl]
  dsimp only [Bool.not, Bool.or]
  rw [ite_false_of (fun h => nomatch h), hv]

/-- `b as usize` for a byte. -/
theorem cast_byte {b : Nat} (h : b < 256) :
    evalIntToIntCast (u8 b) (.int .isize false) = .ok (usize b) := by
  have hb : b < Nat.pow 2 64 := Nat.lt_trans h (by decide)
  have hbits : (truncateBits .i8 (BitVec.ofNat 128 b)).toNat = b := by
    rw [toNat_truncateBits, u8_bits h]
    exact Nat.mod_eq_of_lt h
  have hcast : evalIntToIntCast (u8 b) (.int .isize false) =
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128
        (truncateBits .i8 (BitVec.ofNat 128 b)).toNat)⟩) := rfl
  rw [hcast, hbits]
  refine congrArg (fun b => Except.ok (Val.scalar ⟨.isize, false, b⟩)) ?_
  refine bitVec_eq_of_toNat_eq ?_
  rw [toNat_truncateBits, usize_bits hb]
  exact Nat.mod_eq_of_lt hb

/-- `w as i64` for a `u64`. -/
theorem cast_word {v : Val} (h : checkValV2 v word = true) :
    ∃ v', evalIntToIntCast v (.int .i64 true) = .ok v' ∧
      checkValV2 v' (.int .i64 true) = true := by
  let ⟨x, hv, _⟩ := checkValV2_int_iff.mp h
  subst hv
  let y := truncateBits .i64 (BitVec.ofNat 128 (truncateBits .i64 x).toNat)
  refine ⟨.scalar ⟨.i64, true, y⟩, rfl, checkValV2_int_iff.mpr ⟨y, rfl, ?_⟩⟩
  refine bitVec_eq_of_toNat_eq ?_
  rw [toNat_truncateBits]
  refine Nat.mod_eq_of_lt ?_
  rw [toNat_truncateBits]
  exact Nat.mod_lt _ (by decide)

/-- `v` is a lane of `__m512i`. -/
theorem lane_valid {v : Val} (h : checkValV2 v (.int .i64 true) = true) :
    checkSimdLaneVal (.int .i64 true) v = true := by
  let ⟨x, hv, _⟩ := checkValV2_int_iff.mp h
  subst hv
  exact h

theorem splat_valid {v : Val} (h : checkValV2 v (.int .i64 true) = true) :
    checkValV2 (.array (List.replicate 8 v)) vec = true := by
  have h : ∀ n, checkValUniformV2 (checkSimdLaneVal (.int .i64 true))
      (List.replicate n v) = true := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (checkSimdLaneVal (.int .i64 true) v && _) = true
      rw [lane_valid h, ih]
      rfl
  exact h 8

/-! ## Blocks 1 to 3 -/

section

variable {e : Env} {m : MemoryState} {x : Trees} {post : TerminalOut → Prop}

/-- The matrix, in each lane of `_9`. -/
theorem matrix {b : Nat} {vs : List Val}
    (hlen : vs.length = 256) (hlt : b < 256)
    (hvs : ∃ v, Trusted.MirSemantics.getElem? vs b = some v ∧
      checkValV2 v word = true)
    (hk : ∀ w a, checkValV2 a vec = true → Run e.has post
      (e.at_ m x 3 3 [12, 13] [val 0 .unit, val 3 w, val 9 a])) :
    Run e.has post (e.at_ m x 1 0 [3, 5, 7]
      [val 0 .unit, val 4 (.array vs), val 6 (u8 b)]) := by
  let ⟨w, hget, hw⟩ := hvs
  have hb : b < Nat.pow 2 64 := Nat.lt_trans hlt (by decide)
  let l := [val 0 .unit, val 4 (.array vs)]
  refine .steps (s' := e.at_ m x 1 1 [3, 5] (l ++ [val 6 (u8 b)])) 1 rfl ?_
  refine .step (s' := e.at_ m x 1 2 [3, 6] (l ++ [int 5 b])) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (cast_int rfl rfl (cast_byte hlt))
      rfl (usize_valid hb) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 1 3 [3] (l ++ [int 5 b])) 1 rfl ?_
  refine .step (s' := e.at_ m x 1 4 [3] (l ++ [int 5 b, val 8 (.bool true)]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl
        ((usize_lt hb (b := 256) (by decide)).trans
          (by rw [decide_eq_true hlt])))
      rfl rfl rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 2 0 [3] (l ++ [int 5 b])) 1 rfl ?_
  refine .step (s' := e.at_ m x 2 1 [] (l ++ [int 5 b, val 3 w]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (use (read_table hlen hlt hget rfl rfl rfl) rfl) rfl hw rfl rfl rfl)
      rfl) ?_
  refine .steps (s' := e.at_ m x 2 6 [9, 10, 11] [val 0 .unit, val 3 w])
    5 rfl ?_
  refine .step (s' := e.at_ m x 2 7 [9, 10]
    [val 0 .unit, val 3 w, val 11 w]) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl hw rfl rfl rfl)
      rfl) ?_
  let ⟨w', hcast, hw'⟩ := cast_word hw
  refine .step (s' := e.at_ m x 2 8 [9, 11]
    [val 0 .unit, val 3 w, val 10 w']) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (cast_int rfl rfl hcast) rfl hw' rfl rfl
        rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 2 9 [9]
    [val 0 .unit, val 3 w, val 10 w']) 1 rfl ?_
  have hsplat : execCoreCallOpWithVTablesOutcome [] m (.simdSplat vec)
      [(.int .i64 true, w')] vec = .ok (.array (List.replicate 8 w')) m := by
    have h : execCoreCallOpWithVTablesOutcome [] m (.simdSplat vec)
        [(.int .i64 true, w')] vec =
      match execCoreCallOp m (.simdSplat vec) [(.int .i64 true, w')] vec with
      | .ok v => .ok v m
      | .error k => .fault k := rfl
    have h' : execCoreCallOp m (.simdSplat vec) [(.int .i64 true, w')] vec =
        .ok (.array (List.replicate 8 w')) := by
      unfold execCoreCallOp
      dsimp only
      rw [lane_valid hw']
      rfl
    rw [h, h']
  refine .step (s' := e.at_ m x 3 0 [10]
    [val 0 .unit, val 3 w, val 9 (.array (List.replicate 8 w'))]) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (pure_call rfl hsplat) (splat_valid hw') rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 3 3 [12, 13]
    [val 0 .unit, val 3 w, val 9 (.array (List.replicate 8 w'))]) 3 rfl ?_
  exact hk w _ (splat_valid hw')

end

end Kernel
