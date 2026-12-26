-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadMethods
public import ReadDecode
public import Advance
public import Anneal.MirSymExec.V2.Program.Borrow
public import Anneal.MirSymExec.V2.MemLawsCodec

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec

abbrev layout : LayoutData := ⟨8,3⟩
noncomputable abbrev encoding (xs : Bytes) := stored ty (num xs)
noncomputable abbrev save (s : StateTb) (xs : Bytes) :=
  Promotion.packed s layout ty (num xs) .none (encoding xs)

variable {m : MemoryState} {s : StateTb} {xs : Bytes}

theorem readable (size : xs.length = 8) : Readable ty (num xs) layout := by
  refine ⟨⟨rfl,rfl,?_⟩,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  exact Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int (valid size)

theorem fresh_free (h : Fresh m) : findAllocation m.nextAllocId m.allocations = none := by
  cases find : findAllocation m.nextAllocId m.allocations with
  | none => rfl
  | some a =>
    have lt := h a (findAllocation_mem find)
    rw [findAllocation_allocId_eq find] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

theorem promoted (fresh : Fresh s.mem) (size : xs.length = 8)
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {i : Nat}
    (typ : Anneal.MirWp.Borrowed.get wordCmpBody.locals i = some ty)
    (live : Anneal.MirWp.Borrowed.get ls i = some (live (num xs)))
    (tag : Anneal.MirWp.Borrowed.get ts i = some .none)
    (slots : set ls i (resident s.mem.nextAllocId) = some ls')
    (tags : set ts i .none = some ts') :
    promoteLocalToMemoryTb wordCmpBody.locals ls ts s i =
      .ok (ty,place s.mem.nextAllocId,ls',ts',save s xs) := by
  let ⟨encode,width,_⟩ := (readable size).1.bytes
  exact Promotion.promote (fresh_free fresh) (lay := layout) rfl encode width
    (Nat.zero_lt_succ 7) typ live tag slots tags

theorem fresh_save (h : Fresh s.mem) (xs : Bytes) : Fresh (save s xs).mem :=
  fresh_extend h layout (encoding xs) true

theorem ref_valid (h : Fresh s.mem) (size : xs.length = 8) :
    refValidInMemTb (save s xs).mem .shared ty (addr s.mem.nextAllocId) {} none [] = .ok () :=
  valid_spill h (readable size)

theorem plain_encoding (xs : Bytes) : tbBytesHaveNoProv (encoding xs) = true := by
  have plain (bs : Bytes) : tbBytesHaveNoProv (bs.map (fun b => .init b none)) = true := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  change tbBytesHaveNoProv (match (if !checkValV2 (num xs) ty then Except.error FaultKind.unsupported else encodeVal .little ty (num xs)) with
    | .error _ => [] | .ok bytes => bytes) = true
  cases checkValV2 (num xs) ty with
  | false => rfl
  | true =>
    unfold encodeVal
    cases checkVal (num xs) ty with
    | false => rfl
    | true => exact plain (encodeUInt .little 8 (BitVec.ofNat 128 (littleEndian xs)).toNat)

theorem read_word {m' : MemoryState} {extra : List Allocation}
    (fresh : Fresh m) (size : xs.length = 8)
    (more : m'.allocations = (spill m ty (num xs) layout).allocations ++ extra) :
    loadIntRefV2 m' .i64 false (ptr m.nextAllocId) = .ok (num xs) := by
  have find : findAllocation m.nextAllocId (spill m ty (num xs) layout).allocations =
      some (stackAlloc m layout (encoding xs) true) := find_extend fresh layout (encoding xs) true
  have load : loadIndirectV2 m' ty (place m.nextAllocId) = .ok (some (num xs)) := by
    have prior := load_fresh fresh (readable size).1
    unfold loadIndirectV2 at prior ⊢
    unfold readBytes at prior ⊢
    rw [more,show (place m.nextAllocId).allocId = m.nextAllocId from rfl,
      findAllocation_append_left_eq ⟨_,find⟩]
    exact prior
  unfold loadIntRefV2
  dsimp only [ptr]
  rw (config := { transparency := .default }) [load]

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec

noncomputable abbrev saved (m : MemoryState) (xs : Bytes) := spill m ty (num xs) layout
noncomputable abbrev twice (m : MemoryState) (xs ys : Bytes) := saved (saved m xs) ys

variable {m : MemoryState} {xs ys : Bytes} {s : StateTb} {t w : TbTagVal}

theorem natural_order (xs ys : Bytes) :
    natOrder (littleEndian xs) (littleEndian ys) = order unsigned64 xs ys := by
  let a := littleEndian xs
  let b := littleEndian ys
  change cmpOrderingOfInt (Int.ofNat a) (Int.ofNat b) =
    if Nat.blt a b then OrderingVal.less else if Nat.blt b a then OrderingVal.greater else OrderingVal.equal
  unfold cmpOrderingOfInt
  cases Nat.lt_or_ge a b with
  | inl less =>
    rw [nat_blt_true less,decide_eq_true ((int_ofNat_lt_iff a b).mpr less)]
    rfl
  | inr le =>
    rw [nat_blt_false le,decide_eq_false
      (fun h => Nat.not_lt_of_le le ((int_ofNat_lt_iff a b).mp h))]
    cases Nat.lt_or_eq_of_le le with
    | inl gt =>
      have ne : Int.ofNat a ≠ Int.ofNat b :=
        fun eq => Nat.ne_of_lt gt (Int.ofNat.inj eq).symm
      rw [nat_blt_true gt,decide_eq_false ne]
      rfl
    | inr eq =>
      rw [eq,nat_blt_false (Nat.le_refl a),decide_eq_true (Eq.refl (Int.ofNat a))]
      rfl

private theorem compare_word (fresh : Fresh m) (lx : xs.length = 8) (ly : ys.length = 8) :
    execCoreContractOpInfallible (twice m xs ys) (.refIntOrdCmp .i64 false)
      [(refTy,addr m.nextAllocId),(refTy,addr (m.nextAllocId + 1))] .ordering =
      .ok (.ordering (order unsigned64 xs ys),twice m xs ys) := by
  let mem := twice m xs ys
  have left : loadIntRefV2 mem .i64 false (ptr m.nextAllocId) = .ok (num xs) :=
    read_word fresh lx (extra := [stackAlloc (saved m xs) layout (encoding ys) true]) rfl
  have right : loadIntRefV2 mem .i64 false (ptr (m.nextAllocId+1)) = .ok (num ys) :=
    read_word (m := saved m xs) (fresh_extend fresh layout (encoding xs) true) ly
      (extra := []) (List.append_nil _).symm
  change (match loadIntRefV2 mem .i64 false (ptr m.nextAllocId),
      loadIntRefV2 mem .i64 false (ptr (m.nextAllocId+1)) with
    | .error k, _ => Except.error k
    | _, .error k => .error k
    | .ok v1, .ok v2 =>
      match evalBinOp .cmp v1 v2 with
      | .error k => .error k
      | .ok res => .ok (res, mem)) = _
  rw [left,right]
  dsimp only
  rw [exec_u64_cmp lx ly,natural_order]

private theorem read_num {id : Nat} (size : xs.length = 8)
    (find : findAllocation id s.mem.allocations =
      some (Promotion.stored id layout (encoding xs)))
    (live : Shared s ty (addr id) t) :
    ∃ u, tbReadIntegerBytes s (ptr id) t 8 = .ok u ∧ Stable s u := by
  have range : Range s (ptr id) t 8 := by
    cases live with
    | ptr sz h =>
      change some 8 = _ at sz
      cases sz
      exact h
  let ⟨u,access,keep⟩ := range.read (start := 0) (width := 8) (Nat.le_refl _)
  have eq : (encoding xs).take 8 = encoding xs := by
    have n : (encoding xs).length = 8 := (readable size).1.bytes.2.1
    rw [← n]
    exact take_all _
  refine ⟨u,?_,keep⟩
  unfold tbReadIntegerBytes
  dsimp only
  change tbAccessMem s (some id) (tbExtractPtrTag? t) (UInt64.toNat 0) 8 .read = .ok u at access
  rw [access]
  dsimp only [ptr]
  rw [keep.mem,find]
  change (if tbBytesHaveNoProv ((encoding xs).take 8) then
    Except.ok u else .error FaultKind.unsupported) = _
  rw [eq,plain_encoding]
  rfl

theorem compare_core (fresh : Fresh m) (lx : xs.length = 8) (ly : ys.length = 8)
    (mem : s.mem = twice m xs ys) (below : Below s.nextFrameId s.tbState.frames)
    (l : Shared s ty (addr m.nextAllocId) t) (r : Shared s ty (addr (m.nextAllocId+1)) w) :
    ∃ u : StateTb, execCoreCallTb {} 0 {} s (.refIntOrdCmp .i64 false)
      [(refTy,addr m.nextAllocId),(refTy,addr (m.nextAllocId+1))] [t,w] .ordering [] =
      (.ok (.ordering (order unsigned64 xs ys)) u.mem,.none,u) ∧ Stable s u := by
  have pure := compare_word fresh lx ly
  rw [← mem] at pure
  dsimp only [execCoreCallTb, refTy, addr]
  rw [pure]
  dsimp only
  apply ReadState.compare l r below
  intro u a b pres _ left right
  have first : findAllocation m.nextAllocId u.mem.allocations =
      some (Promotion.stored m.nextAllocId layout (encoding xs)) := by
    rw [pres.mem,mem]
    exact findAllocation_append_left (find_extend fresh layout (encoding xs) true)
  let ⟨v,read_left,keep⟩ := read_num lx first left
  have second : findAllocation (m.nextAllocId+1) v.mem.allocations =
      some (Promotion.stored (m.nextAllocId+1) layout (encoding ys)) := by
    rw [keep.mem,pres.mem,mem]
    exact find_extend (fresh_extend fresh layout (encoding xs) true) layout (encoding ys) true
  let ⟨z,read_right,after⟩ := read_num ly second (right.keep keep.toPreserve)
  refine ⟨z,?_,keep.trans after⟩
  have reads : tbCmpReads u (ptr m.nextAllocId) (ptr (m.nextAllocId+1)) a b IntWidth.i64.byteSize = .ok z := by
    unfold tbCmpReads
    dsimp only [IntWidth.byteSize]
    rw [read_left]
    exact read_right
  rw [reads]
  dsimp only
  rw [after.mem,keep.mem,pres.mem]

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec (Fresh find_extend)

variable {s u z : StateTb} {t : TbTagVal} {xs : Bytes} {id : Nat}

private theorem growth (fresh : Fresh s.mem) (xs : Bytes) : Grows s (save s xs) :=
  Grows.pack (fresh_free fresh) (fun _ _ _ _ => rfl)

private theorem root (fresh : Fresh s.mem) (size : xs.length = 8) :
    Rooted (save s xs) s.mem.nextAllocId s.nextTag :=
  packed_root (fresh_free fresh) (readable size).1.bytes.2.1

private theorem parent (fresh : Fresh s.mem) (size : xs.length = 8) :
    Shared (save s xs) ty (addr s.mem.nextAllocId) (.ptrTag (some s.nextTag)) := by
  have found : findAllocation s.mem.nextAllocId (save s xs).mem.allocations =
      some (Promotion.stored s.mem.nextAllocId layout (encoding xs)) :=
    find_extend fresh layout (encoding xs) true
  refine .ptr (n := 8) rfl (.backed rfl rfl (root fresh size).tag found ?_)
  change 8 ≤ (encoding xs).length
  exact Nat.le_of_eq (readable size).1.bytes.2.1.symm

/-- Evaluate the promotion and reborrow for either decoded integer. The
returned reference borrows a freshly initialized slot with a known root. -/
private theorem promote_ref (fresh : Fresh s.mem) (size : xs.length = 8)
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {src dst : Nat}
    (typ : get wordCmpBody.locals src = some ty)
    (value : get ls src = some (live (num xs)))
    (tag : get ts src = some .none)
    (slots : set ls src (resident s.mem.nextAllocId) = some ls')
    (tags : set ts src .none = some ts') :
    ∃ u t, evalRvalueTb {} (some dst) wordCmpBody.locals ls ts s refTy
      (.ref .shared (localPlace src)) wordCmpBody.vtables =
        .ok (addr s.mem.nextAllocId,t,ls',ts',u) ∧
      Stable (save s xs) u ∧ Ref u ty (addr s.mem.nextAllocId) t := by
  let ⟨u,t,step,stay,shared⟩ := (parent fresh size).share
  have valid := ref_valid fresh size
  refine ⟨u,t,?_,stay,shared,by rw [stay.mem,valid],rfl⟩
  change evalRefRvalueTb {} dst wordCmpBody.locals ls ts s refTy .shared (localPlace src) [] = _
  dsimp only [evalRefRvalueTb,localPlace]
  rw [promoted fresh size typ value tag slots tags]
  let v := save s xs
  let rv := addr s.mem.nextAllocId
  change (match refValidInMemTb v.mem .shared ty rv {} none [] with
    | .error k => Except.error k
    | .ok () => match tbReborrowVal v none .default_ false refTy rv
        (.ptrTag (tbLookupRootTag s.mem.nextAllocId v.allocRootTags)) {} none [] [] with
      | .error k => .error k
      | .ok (st,t') => .ok (rv,t',ls',ts',st)) = _
  rw [valid,(root fresh size).root,step]

theorem loan {p : Program} {k : Link} {b i src dst : Nat} {bb : BasicBlock}
    {ls held final : List LocalSlot} {ts ts' : List TbTagVal} {out : TbTagVal → List TbTagVal}
    (fresh : Fresh s.mem) (size : xs.length = 8)
    (hb : get p.bodies wordCmpId = some wordCmpBody) (bbok : get wordCmpBody.basicBlocks b = some bb)
    (pc : get bb.statements i =
      some (.assign (localPlace dst) (.ref .shared (localPlace src))))
    (tyok : placeStaticTyV2 wordCmpBody.locals (localPlace dst) = some refTy)
    (dest : resolvePlaceDestTb wordCmpBody.locals ls ts (k.atPc s wordCmpId b i ls ts)
      (localPlace dst) refTy = .ok (imm dst,k.atPc s wordCmpId b i ls ts))
    (typ : get wordCmpBody.locals src = some ty)
    (value : get ls src = some (live (num xs)))
    (tag : get ts src = some .none)
    (slots : set ls src (resident s.mem.nextAllocId) = some held)
    (tags : set ts src .none = some ts')
    (prev : get held dst = some unset)
    (wr : set held dst (live (addr s.mem.nextAllocId)) = some final)
    (tagged : ∀ child, set ts' dst child = some (out child))
    (safe : checkAssignCopyHazardV2 wordCmpBody.locals ls s.mem (.local dst) refTy
      (.ref .shared (localPlace src)) = .ok ()) :
    ∃ u t, Steps p (k.atPc s wordCmpId b i ls ts) (k.atPc u wordCmpId b (i+1) final (out t)) ∧
      Stable (save s xs) u ∧ Ref u ty (addr s.mem.nextAllocId) t := by
  let st := k.atPc s wordCmpId b i ls ts
  have same : Stable (save s xs) (save st xs) := overlay _ _
  let ⟨u,t,run,keep,ref⟩ := promote_ref (s := st) (dst := dst) fresh size typ value tag slots tags
  refine ⟨u,t,Steps.one ?_,same.trans keep,ref⟩
  exact statement hb bbok pc rfl (assign (s' := u) tyok dest run
    (write_local ref.check prev wr (tagged _)) safe)

/-- A decoder has returned an integer and its value has been borrowed. -/
structure Extended (s u : StateTb) (xs : Bytes) (t : TbTagVal) : Prop where
  grow : Grows s u
  mem : u.mem = saved s.mem xs
  next : s.nextFrameId ≤ u.nextFrameId
  frames : u.tbState.frames = s.tbState.frames
  caller : u.callerMem = s.callerMem
  root : ∃ r, Rooted u s.mem.nextAllocId r
  loan : Ref u ty (addr s.mem.nextAllocId) t

theorem extend_state (fresh : Fresh s.mem) (size : xs.length = 8)
    (before : Stable s u) (after : Stable (save u xs) z)
    (ref : Ref z ty (addr u.mem.nextAllocId) t) : Extended s z xs t := by
  have ready : Fresh u.mem := by rw [before.mem]; exact fresh
  refine ⟨((Grows.ofPreserve before.toPreserve).trans (growth ready xs)).trans
    (Grows.ofPreserve after.toPreserve),?_,Nat.le_trans before.next after.next,
    after.frames.trans before.frames,after.caller.trans before.caller,?_,?_⟩
  · rw [after.mem]
    change saved u.mem xs = _
    rw [before.mem]
  · rw [← before.mem]
    exact ⟨u.nextTag,(root ready size).keep after.toPreserve⟩
  · rw [← before.mem]
    exact ref

theorem Extended.fresh (h : Extended s u xs t) (fresh : Fresh s.mem) : Fresh u.mem := by
  rw [h.mem]
  exact fresh_save fresh xs

theorem Extended.next_id (h : Extended s u xs t) :
    u.mem.nextAllocId = s.mem.nextAllocId + 1 := by rw [h.mem]; rfl

theorem Extended.below (h : Extended s u xs t) (older : Below s.nextFrameId s.tbState.frames) :
    Below u.nextFrameId u.tbState.frames := by
  rw [h.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (older f hf) h.next

end U64
end Search
