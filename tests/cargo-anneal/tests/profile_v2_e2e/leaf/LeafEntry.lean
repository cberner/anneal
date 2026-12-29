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
public import LeafWidths
public import LeafTags
public import ReadRoots

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- Physical interpretation of a LeafAccessor. All offsets and widths
refer to the captured target layout. The byte data can be in a subrange
of any caller allocation, including the allocation holding the accessor. -/
structure Image (m : MemoryState) (aid : Nat) (off : UInt64) (fmt : Layout) (raw : Bytes)
    (n : Nat) (p : PtrVal) (len : UInt64) : Prop where
  key : Field m aid off 0 16 widthTy (optWidth fmt.keyWidth)
  value : Field m aid off 2 16 widthTy (optWidth fmt.valueWidth)
  sliceField : Field m aid off 4 16 slice (.slicePtr p len)
  count : ∃ a, CountField m aid off a n
  widthFit : ∀ w, fmt.keyWidth = some w → Fits w
  countFit : n ≤ 65535
  data : PlainSlice m (p,len) raw
  check : checkValV2 (.slicePtr p len) slice = true
  limit : LimitedAt m p

variable {m : MemoryState} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
    {n : Nat} {p : PtrVal} {len : UInt64}

theorem Image.widths (h : Image m aid off fmt raw n p len) :
    Widths m (argument aid off) fmt := by
  refine ⟨aid,off,rfl,asWidth h.key,asWidth h.value,?_⟩
  intro w eq
  have key := h.key
  rw [eq] at key
  exact ⟨h.widthFit w eq,payloadWidth key⟩

abbrev contents (fmt : Layout) (n : Nat) (p : PtrVal) (len : UInt64) : Val :=
  .tuple [.slicePtr p len,optWidth fmt.keyWidth,optWidth fmt.valueWidth,usize n]

theorem Image.decode (h : Image m aid off fmt raw n p len) :
    ∃ a, SharedBorrow.InMemory m aid off.toNat 56 3 a ∧
      decodeValV2 .little leaf ((a.bytes.drop off.toNat).take 56) =
        .ok (some (contents fmt n p len)) := by
  let ⟨a,count⟩ := h.count
  have base := count.baseOk
  let bs := (a.bytes.drop off.toNat).take 56
  have size : bs.length = 56 := list_drop_take_len off.toNat 56 a.bytes base.bound
  have endWord : decodeValV2 .little uint ((bs.drop 48).take 8) = .ok (some (usize n)) := by
    unfold bs
    rw [SharedBorrow.subfield (show 48 + 8 ≤ 56 by decide)]
    exact count.decoded
  have dec : decodeStructFieldsV2 .little bs [32,0,16,48]
      [slice,widthTy,widthTy,uint] = .ok (some
        [.slicePtr p len,optWidth fmt.keyWidth,optWidth fmt.valueWidth,usize n]) :=
    prepend h.sliceField.layout (lane base h.sliceField) (prepend h.key.layout (lane base h.key)
      (prepend h.value.layout (lane base h.value) (prepend rfl endWord rfl)))
  refine ⟨a,base,?_⟩
  change (if !Nat.beq bs.length 56 then Except.error FaultKind.unsupported
    else match decodeStructFieldsV2 .little bs [32,0,16,48] [slice,widthTy,widthTy,uint] with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [size,dec]
  rfl

end Caller
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- The two captured arguments are a shared LeafAccessor and either a
byte-slice query or the slice of indices passed to retained_after_removals. -/
inductive Kind where
  | query
  | indices

abbrev Kind.elem : Kind → MirTy
  | .query => byte
  | .indices => uint

abbrev Kind.layout : Kind → LayoutData
  | .query => ⟨1,0⟩
  | .indices => ⟨8,3⟩

abbrev Kind.ty (k : Kind) := MirTy.slice k.elem

abbrev Kind.types (k : Kind) := [accessor,MirTy.ref .shared k.ty]

abbrev args (aid : Nat) (off : UInt64) (q : PtrVal) (l : UInt64) :=
  [argument aid off,Val.slicePtr q l]

noncomputable abbrev seeded (cm : CallerMemory) (k : Kind) (aid : Nat)
    (off : UInt64) (q : PtrVal) (l : UInt64) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    k.types (args aid off q l) [] []

noncomputable abbrev opened (cm : CallerMemory) (k : Kind) (aid : Nat)
    (off : UInt64) (q : PtrVal) (l : UInt64) :=
  start cm (seeded cm k aid off q l)

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
    {n : Nat} {p : PtrVal} {len : UInt64} {m : MemoryState}

private theorem seed_fields {roots : List (AllocId × Nat)} {target t : Nat}
    (alloc : p.allocId = some target) (found : tbLookupRootTag target roots = some t)
    (fuel : Nat) (k : Kind) (q : PtrVal) (l : UInt64)
    (h : Image m aid off fmt raw n p len) :
    tbSeedEntryMemTagsList [] roots m (fuel+1) (args aid off q l) k.types [] =
      [⟨aid,off.toNat+32,t⟩] := by
  let ⟨a,base,dec⟩ := h.decode
  have reduce : tbSeedEntryMemTagsList [] roots m (fuel+1) (args aid off q l) k.types [] =
      tbSeedDecodedPointeeAt roots m (fuel+1) [] aid off.toNat leaf [] := by
    cases k <;> rfl
  rw [reduce,tbSeedDecodedPointeeAt,base.find]
  change (match decodeValV2 .little leaf ((a.bytes.drop off.toNat).take 56) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m fuel [(aid,off.toNat)]) aid off.toNat v leaf []
    | _ => []) = _
  rw [dec]
  dsimp only
  unfold contents
  cases x : fmt.keyWidth <;> cases y : fmt.valueWidth <;> (
    have copied : tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m fuel [(aid,off.toNat)]) aid (off.toNat+32)
          (.slicePtr p len) slice [] = [⟨aid,off.toNat+32,t⟩] := by
      rw [tbSeedPointeePtrTags,alloc]
      dsimp only
      rw [found]
    exact copied)

private theorem max_positive (a b : Nat) (pos : 0 < a) : 0 < Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue le => exact Nat.lt_of_lt_of_le pos le
  | isFalse _ => exact pos

private theorem seeded_page (k : Kind) (q : PtrVal) (l : UInt64)
    (h : Image (entryMemoryWithCaller cm) aid off fmt raw n p len) {target t : Nat}
    (alloc : p.allocId = some target)
    (found : tbLookupRootTag target (SharedBorrow.rooted cm).allocRootTags = some t) :
    pageTag (opened cm k aid off q l) aid off = .ptrTag (some t) := by
  have seed (fuel : Nat) (positive : 0 < fuel) :
      tbSeedEntryMemTagsList [] (SharedBorrow.rooted cm).allocRootTags
          (entryMemoryWithCaller cm) fuel (args aid off q l) k.types [] =
        [⟨aid,off.toNat+32,t⟩] := by
    cases fuel with
    | zero => cases positive
    | succ n => exact seed_fields alloc found n k q l h
  have tags : seeded cm k aid off q l = [⟨aid,off.toNat+32,t⟩] := by
    unfold seeded tbSeedEntryMemTags
    apply seed
    first | exact Nat.zero_lt_succ _ | exact max_positive _ _ (Nat.zero_lt_succ _)
  change TbTagVal.ptrTag (tbLookupMemTag aid (off.toNat+32) (seeded cm k aid off q l)) = _
  rw [tags,tbLookupMemTag]
  dsimp only
  rw [nat_beq_refl,nat_beq_refl]
  rfl

theorem Image.view (h : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (k : Kind) (q : PtrVal) (l : UInt64) :
    let s := opened cm k aid off q l
    View s (.slicePtr p len) (pageTag s aid off) raw := by
  let s := opened cm k aid off q l
  have mem : s.mem = entryMemoryWithCaller cm := (SharedBorrow.rooted_preserves cm).1
  refine ⟨⟨p,len,rfl,?_⟩,?_,h.check⟩
  · rw [mem]
    exact h.data
  · have resident := resident_byte h.data
    refine Shared.slice (n := len.toNat * 1) rfl ?_
    cases resident with
    | inl empty =>
      rw [empty.2]
      exact .empty empty.1
    | inr backed =>
      let ⟨id,a,alloc,find,live,bound⟩ := backed
      let ⟨r,ok,tag⟩ := root_tag (cm := cm) find live (seeded cm k aid off q l)
      refine .backed alloc ?_ tag ?_ bound
      · rw [seeded_page k q l h alloc ok]
        rfl
      · rw [mem]
        exact find

end Caller
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- Entry arguments have the protected child tags. The pointer inside the
accessor retains its own target's root tag. All three may refer to the same
allocation, and the data and query may overlap. -/
structure Ready (s : StateTb) (cm : CallerMemory) (k : Kind) (aid : Nat) (off : UInt64)
    (p : PtrVal) (len : UInt64) (raw : Bytes) (q : PtrVal) (l : UInt64) (t w : TbTagVal) : Prop where
  mem : s.mem = entryMemoryWithCaller cm
  caller : s.callerMem = cm
  top : Top s 1 []
  accessorLive : Shared s leaf (argument aid off) t
  queryLive : Shared s k.ty (.slicePtr q l) w
  page : View s (.slicePtr p len) (pageTag s aid off) raw

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
    {n : Nat} {p q : PtrVal} {len l : UInt64} {s : StateTb} {k : Kind} {t w : TbTagVal}

theorem Ready.table (h : Ready s cm k aid off p len raw q l t w)
    (data : Image (entryMemoryWithCaller cm) aid off fmt raw n p len) :
    Table s (argument aid off) raw :=
  ⟨aid,off,p,len,rfl,by rw [h.mem]; exact data.sliceField,h.page,by rw [h.mem]; exact data.limit⟩

private theorem pair {ts : List TbTagVal} (h : Params s k.types (args aid off q l) ts) :
    ∃ t w, ts = [t,w] ∧ Shared s leaf (argument aid off) t ∧ Shared s k.ty (.slicePtr q l) w := by
  cases h with
  | plain bad _ => cases bad
  | shared self rest =>
    cases rest with
    | plain bad _ => cases bad
    | shared second tail =>
      cases tail
      exact ⟨_,_,rfl,self,second⟩

theorem Image.retag (h : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (resident : Resident (entryMemoryWithCaller cm) q (l.toNat * k.layout.size)) :
    let st := opened cm k aid off q l
    let vs := args aid off q l
    ∃ s t w, tbRetagParamsLoop {} st (some 1) 1 k.types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (s,[t,w]) ∧
      Ready s cm k aid off p len raw q l t w := by
  let st := opened cm k aid off q l
  let tags := seeded cm k aid off q l
  let ⟨a,count⟩ := h.count
  have base : Resident (entryMemoryWithCaller cm) ⟨some aid,off,.isize⟩ 56 :=
    .inr ⟨aid,a,rfl,count.baseOk.find,count.baseOk.live,count.baseOk.bound⟩
  have top : Top st 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  have layout : layoutOfTyV2 k.elem = some k.layout := by cases k <;> rfl
  let vs := args aid off q l
  have params : Params st k.types vs (vs.map (tbStampValFromRoots st.allocRootTags)) :=
    .shared (.ptr rfl (range base tags))
      (.shared (reference (n := l) layout resident tags) .nil)
  let ⟨u,ts,go,keep,frame,ready⟩ := Params.retag top params 1
  let ⟨a,b,eq,self,query⟩ := pair ready
  rw [eq] at go
  have view := (h.view k q l).keep keep
  unfold pageTag at view
  rw [← keep.stored] at view
  let ⟨mem,caller,_⟩ := SharedBorrow.rooted_preserves cm
  exact ⟨u,a,b,go,keep.mem.trans mem,keep.caller.trans caller,frame,self,query,view⟩

end Caller
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- This equation factors out the constant admission checks of a captured body.
Each concrete instantiation discharges it by reduction. -/
noncomputable def startCall (id : Nat) (b : Body) (k : Kind) (cm : CallerMemory)
    (aid : Nat) (off : UInt64) (q : PtrVal) (l : UInt64) : Except FaultKind StateTb :=
  let vs := args aid off q l
  let m := entryMemoryWithCaller cm
  if !validCallerMemory cm then .error .unsupported
  else if !checkArgsMatchV2 vs k.types then .error .unsupported
  else if !entryRefsValidTb {} m 1 k.types vs [] || !ownedTreeOkWithVTablesV2 [] m k.types vs then
    .error .undefined
  else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 k.types vs []) then
    .error .undefined
  else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
    | .err _ _ => .error .undefined
    | .ok tb =>
      let st := { opened cm k aid off q l with tbState := tb }
      match tbRetagParamsLoop {} st (some 1) 1 k.types vs
          (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
      | .error f => .error f
      | .ok (s,ts) => .ok (atInput id b vs s ts)

structure Method (prog : Program) (id : Nat) (body : Body) (k : Kind) : Prop where
  signature : (body.locals.drop 1).take body.argumentCount = k.types
  metadata : body.tbMeta = {}
  tables : body.vtables = []
  init : ∀ cm aid off q l, initStateTbWith prog tbProgramMeta ⟨args aid off q l,cm⟩ =
    startCall id body k cm aid off q l

variable {prog : Program} {id : Nat} {body : Body}
    {cm : CallerMemory} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
    {n : Nat} {p q : PtrVal} {len l : UInt64} {k : Kind}

theorem header (image : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (refs : entryRefsValidTb {} (entryMemoryWithCaller cm) 1 k.types (args aid off q l) [] = true) :
    Header (entryMemoryWithCaller cm) (argument aid off) n := by
  have good := bool_and_left (bool_and_left (bool_and_left refs))
  let m := entryMemoryWithCaller cm
  let v := argument aid off
  change (match refValidInMemTb m .shared leaf v {} none [] with
    | .ok () => match tbEntryNestedRefsValid m accessor v with
      | .ok () => true | .error _ => false
    | .error _ => false) = true at good
  let ⟨a,count⟩ := image.count
  refine ⟨⟨aid,off,a,rfl,count⟩,?_,?_,image.countFit⟩
  · cases eq : refValidInMemTb m .shared leaf v {} none [] with
    | error _ => rw [eq] at good; cases good
    | ok _ => rfl
  · cases eq : refValidInMemTb m .shared leaf v {} none [] with
    | error _ => rw [eq] at good; cases good
    | ok _ =>
      rw [eq] at good
      dsimp only at good
      cases eq' : tbEntryNestedRefsValid m accessor v with
      | error _ => rw [eq'] at good; cases good
      | ok _ => rfl

theorem enter (method : Method prog id body k)
    (valid : ValidEntryArgsTb body ⟨args aid off q l,cm⟩)
    (image : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (resident : Resident (entryMemoryWithCaller cm) q (l.toNat * k.layout.size)) :
    ∃ s t w, initStateTbWith prog tbProgramMeta ⟨args aid off q l,cm⟩ =
        .ok (atInput id body (args aid off q l) s [t,w]) ∧
      Ready s cm k aid off p len raw q l t w ∧ Header s.mem (argument aid off) n := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith at valid
  rw [method.signature,method.metadata,method.tables] at valid
  let ⟨caller,matchArgs,refs,disjoint,owned⟩ := valid
  let m := entryMemoryWithCaller cm
  let vs := args aid off q l
  have same : entryMemoryForArgsV2 cm k.types vs = m := by cases k <;> rfl
  change entryRefsValidTb {} (entryMemoryForArgsV2 cm k.types vs) 1 k.types vs [] = true at refs
  rw [same] at refs
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {}
      (entryMemoryForArgsV2 cm k.types vs) 1 k.types vs []) = true := disjoint rfl
  rw [same] at safe
  have heap : ownedTreeOkWithVTablesV2 [] m k.types vs = true := by cases k <;> exact owned
  let ⟨s,t,w,retag,ready⟩ := image.retag (k := k) (q := q) (l := l) resident
  refine ⟨s,t,w,?_,ready,?_⟩
  · have begin := SharedBorrow.beginFrame (st := (SharedBorrow.rooted cm).tbState)
      (SharedBorrow.rooted_preserves cm).2.2
    rw [method.init]
    unfold startCall
    dsimp only
    change checkArgsMatchV2 vs k.types = true at matchArgs
    change validCallerMemory cm = true at caller
    rw [caller,matchArgs,refs,heap,safe,begin]
    change (match tbRetagParamsLoop {} (opened cm k aid off q l) (some 1) 1 k.types vs
        (vs.map (tbStampValFromRoots (opened cm k aid off q l).allocRootTags)) [] with
      | .error f => Except.error f
      | .ok (u,ts) => .ok (atInput id body vs u ts)) = _
    rw [retag]
  · rw [ready.mem]
    exact header (k := k) (q := q) (l := l) image refs

end Caller
end Search
