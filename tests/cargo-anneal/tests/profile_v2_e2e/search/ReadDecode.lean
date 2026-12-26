-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafReadBytes
public import ReadCompare

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64

abbrev ty := MirTy.int .i64 false
abbrev arr := ByteArray.chunk 8
abbrev num := Anneal.Redb.KeyOrder.word
noncomputable abbrev resultTy := (Anneal.MirWp.Borrowed.get wordDecodeBody.locals 3).getD .unsupported

theorem format : ByteArray.Format 8 resultTy := by
  refine ⟨.inr (.inl rfl),_,_,_,rfl⟩

theorem valid {xs : Bytes} (size : xs.length = 8) : checkValV2 (num xs) ty = true := by
  have bound := u64_bound size
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 64 < Nat.pow 2 128 from by decide))
  apply checkVal_scalar_of_toNat_lt
  rw [small]
  exact bound

theorem word_call (s : StateTb) {xs : Bytes} (size : xs.length = 8) :
    execCoreCallTb {} 0 {} s (.intFromLeBytes .i64 false)
      [(arr,arrayBytes xs)] [.none] ty [] = (.ok (num xs) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i64 false)
      [(arr,arrayBytes xs)] ty with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have decode : execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i64 false)
      [(arr,arrayBytes xs)] ty = .ok (num xs) s.mem := by
    change (match execIntFromBytes .little .i64 false
        [(.array (.int .i8 false) 8, .array (xs.map byteValue))] (.int .i64 false) with
      | .ok v => CoreCallOutcome.ok v s.mem
      | .error k => .fault k) = _
    rw [exec_from_le size]
  rw [decode]

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64

abbrev localTags (t : TbTagVal) (w : TbTagVal := .none) :=
  [TbTagVal.none,t,.none,.none,w]

abbrev decodeAt (k : Link) (s : StateTb) (v : Val) (t : TbTagVal)
    (bb pc : Nat) (out a b c : LocalSlot) (w : TbTagVal := .none) :=
  k.atPc s wordDecodeId bb pc [out,live v,a,b,c] (localTags t w)

abbrev first (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) :=
  decodeAt k s v t 0 0 unset dead dead dead

abbrev tried (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) (xs : Bytes) :=
  decodeAt k s v t 1 0 unset unset (live (arrayResult xs)) unset

abbrev unwrapped (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) (xs : Bytes) :=
  decodeAt k s v t 2 0 unset (live (arrayBytes xs)) unset dead

abbrev last (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) (xs : Bytes) :=
  decodeAt k s v t 3 1 (live (num xs)) dead dead dead

variable {s : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes}

private theorem prepare (entry : Nat) (k : Link) (view : View s v t xs) :
    ∃ u w, Steps (entryProgForBody program entry) (first k s v t)
      (decodeAt k u v t 0 4 unset unset unset (live v) w) ∧ Stable s u ∧ View u v w xs := by
  let ⟨u,w,run,keep,loan⟩ := borrow (p := entryProgForBody program entry) (k := k)
    (id := wordDecodeId) (b := 0) (i := 3) (body := wordDecodeBody) (src := 1) (dst := 4)
    (ls := [unset,live v,unset,unset,unset]) (ts := localTags t) (ts' := fun w => localTags t w)
    view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  exact ⟨u,w,Steps.move rfl (Steps.move rfl (Steps.move rfl run)),keep,
    view.retag keep.mem loan.live⟩

private theorem try_slice (entry : Nat) (k : Link) (t : TbTagVal) {w : TbTagVal}
    (view : View s v w xs) (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 8) :
    ∃ u, Steps (entryProgForBody program entry) (decodeAt k s v t 0 4 unset unset unset (live v) w)
      (tried k u v t xs) ∧ Stable s u := by
  let st := decodeAt k s v t 0 4 unset unset unset (live v) w
  have ready : Stable s st := overlay _ _
  let ⟨u,exec,keep⟩ := ByteArray.from_slice format (view.keep ready.toPreserve) below size 3
  refine ⟨u,Steps.one ?_,ready.trans keep⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (ByteArray.validResult format size) rfl rfl rfl rfl)

private theorem unwrap (entry : Nat) (k : Link) (s : StateTb) (v : Val) (t : TbTagVal)
    (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (tried k s v t xs) (unwrapped k s v t xs) := by
  let st := decodeAt k s v t 1 1 unset unset (live (arrayResult xs)) dead
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (ByteArray.unwrap format st 2 size) (write_at (ByteArray.valid size) rfl rfl rfl rfl)

private theorem convert (entry : Nat) (k : Link) (s : StateTb) (v : Val) (t : TbTagVal)
    (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (unwrapped k s v t xs) (last k s v t xs) := by
  let st := decodeAt k s v t 2 1 unset (live (arrayBytes xs)) dead dead
  let done := decodeAt k s v t 3 0 (live (num xs)) unset dead dead
  refine Steps.move (t := st) rfl (Steps.move (t := done) ?_ (Steps.one rfl))
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (word_call st size) (write_at (valid size) rfl rfl rfl rfl)

/-- Exact execution of the selected u64::from_bytes body on a complete key. -/
theorem decoder (entry : Nat) (k : Link) (view : View s v t xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 8) :
    ∃ u, Steps (entryProgForBody program entry) (first k s v t) (last k u v t xs) ∧
      Stable s u := by
  let ⟨z,_,start,keep,borrowed⟩ := prepare entry k view
  have fresh : Below z.nextFrameId z.tbState.frames := by
    rw [keep.frames]
    exact fun f h => Nat.lt_of_lt_of_le (below f h) keep.next
  let ⟨u,load,after⟩ := try_slice entry k t borrowed fresh size
  exact ⟨u,Steps.thenDo start (Steps.thenDo load (Steps.thenDo
    (unwrap entry k u v t size) (convert entry k u v t size))), keep.trans after⟩

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64

abbrev ptr (id : Nat) := PtrVal.mk (some id) 0 .isize
abbrev addr (id : Nat) := Val.ptr (ptr id)
abbrev place (id : Nat) := MemPlace.mk id 0
abbrev resident (id : Nat) := LocalSlot.indirect (place id)
abbrev refTy := MirTy.ref .shared ty

/-- There are two calls to the same decoder. While decoding the second
argument, the first integer is already in a borrowed stack slot. -/
inductive Stage where
  | left
  | right (id : Nat) (child : TbTagVal)

namespace Stage

abbrev bb : Stage → Nat | .left => 0 | .right .. => 1
abbrev pc : Stage → Nat | .left => 4 | .right .. => 7
abbrev dst : Stage → Nat | .left => 4 | .right .. => 8
abbrev arg (g : Stage) (c : Cmp) := match g with
  | .left => c.x
  | .right .. => c.y

abbrev ls (g : Stage) (c : Cmp) (out v : LocalSlot) :=
  [unset,live c.x,live c.y] ++ match g with
  | .left => [unset,out,v,dead,dead,dead,dead]
  | .right id _ => [live (addr id),resident id,dead,unset,unset,out,v]

abbrev tags (g : Stage) (c : Cmp) (t : TbTagVal) :=
  [.none,c.left,c.right] ++ match g with
  | .left => [.none,.none,t,.none,.none,.none,.none]
  | .right _ w => [w,.none,.none,.none,.none,.none,t]

abbrev call (g : Stage) (c : Cmp) (s : StateTb) (t : TbTagVal) :=
  c.k.atPc s wordCmpId g.bb g.pc (g.ls c unset (live (g.arg c))) (g.tags c t)

abbrev caller (g : Stage) (c : Cmp) :=
  c.k.frame wordCmpId g.bb g.pc (g.ls c unset unset) (g.tags c .none)

abbrev link (g : Stage) (c : Cmp) (s : StateTb) :=
  nextLink s (g.caller c) c.k.rest g.dst (g.bb+1)

abbrev after (g : Stage) (c : Cmp) (s : StateTb) (xs : Bytes) :=
  c.k.atPc s wordCmpId (g.bb+1) 0 (g.ls c (live (num xs)) unset) (g.tags c .none)

variable {s z : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes} {c : Cmp}

private theorem arguments (view : View s v t xs) :
    Valid s.mem [(slice,v)] [slice] [v] := by
  let ⟨p,n,eq,data⟩ := view.data
  subst v
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (checkValV2 (.slicePtr p n) slice && true) = true
    rw [view.check]
    rfl
  · have ok : refsValidInMemTb s.mem slice (.slicePtr p n) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := data.valid
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ok]
    rfl
  all_goals
    cases p with
    | mk id _ _ => cases id <;> rfl

theorem push (g : Stage) (view : View s (g.arg c) t xs)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u a, Steps c.prog (g.call c s t) (first (g.link c s) u (g.arg c) a) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ View u (g.arg c) a xs := by
  let st := g.call c s t
  have same : Stable s st := overlay _ _
  have formals : Params st [slice] [g.arg c] [t] :=
    .shared (view.live.keep same.toPreserve) .nil
  have step : evalStepTbWith c.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta c.prog (g.caller c) c.k.rest st wordDecodeId wordDecodeBody
        [(slice,g.arg c)] [t] (localPlace g.dst) (some (g.bb+1))) := by
    cases g <;> rfl
  let ⟨u,ts,run,pres,top,ready⟩ := direct (s := st) (p := c.prog) (id := wordDecodeId) (body := wordDecodeBody)
    (arguments (view.keep same.toPreserve)) below formals rfl rfl rfl step
  have keep := same.toPreserve.trans pres
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ a _ _ _ child tail =>
    cases tail
    exact ⟨u,a,run,keep,top,view.retag keep.mem child⟩

theorem pop (g : Stage) (c : Cmp) (a : TbTagVal) (size : xs.length = 8)
    (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.prog (last (g.link c s) z (g.arg c) a xs) (g.after c u xs) ∧ Stable s u := by
  let st := last (g.link c s) z (g.arg c) a xs
  have eq : Stable z st := overlay _ _
  let slots := [live (num xs),live (g.arg c),dead,dead,dead]
  have ret : evalStepTbWithState c.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots c.k wordCmpId (g.bb+1) g.dst wordCmpBody.locals
        (g.ls c unset unset) (g.tags c .none) ty (num xs) .none := by
    cases g <;> rfl
  exact Anneal.MirWp.Borrowed.pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := slots) (tys := wordCmpBody.locals) (ls := g.ls c unset unset) (ts := g.tags c .none)
    (dst := g.dst) (ty := ty) (x := num xs) (tag := .none)
    (fun _ => rfl) (valid size) (fun _ => by cases g <;> rfl)
    (by cases g <;> rfl) (by cases g <;> rfl) (by cases g <;> rfl) ret

theorem run (g : Stage) (view : View s (g.arg c) t xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 8) :
    ∃ u, Steps c.prog (g.call c s t) (g.after c u xs) ∧ Stable s u := by
  let ⟨z,a,call,keep,top,child⟩ := g.push (c := c) view below
  let ⟨v,body,after⟩ := decoder c.entry (g.link c s) child top.below size
  let ⟨u,back,stay⟩ := g.pop c a size (keep.trans after.toPreserve) (after.top top)
  exact ⟨u,Steps.thenDo call (Steps.thenDo body back),stay⟩

end Stage
end U64
end Search
