-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadLoan

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

abbrev beginCmp (c : Cmp) (s : StateTb) :=
  c.k.atPc s wordCmpId 0 0 [unset,live c.x,live c.y,dead,dead,dead,dead,dead,dead,dead]
    (Stage.left.tags c .none)

abbrev firstTag (c : Cmp) (t : TbTagVal) :=
  [.none,c.left,c.right,t,.none,.none,.none,.none,.none,.none]

abbrev firstHeld (c : Cmp) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  c.k.atPc s wordCmpId 1 1
    [unset,live c.x,live c.y,live (addr id),resident id,unset,dead,dead,dead,dead]
    (firstTag c t)

abbrev pairSlots (c : Cmp) (i j : Nat) (arg : LocalSlot) :=
  [unset,live c.x,live c.y,live (addr i),resident i,dead,arg,live (addr j),resident j,dead]

abbrev pairTags (c : Cmp) (a b t : TbTagVal) :=
  [.none,c.left,c.right,a,.none,.none,t,b,.none,.none]

abbrev pairHeld (c : Cmp) (s : StateTb) (i j : Nat) (a b : TbTagVal) :=
  c.k.atPc s wordCmpId 2 2 (pairSlots c i j unset) (pairTags c a b .none)

variable {s : StateTb} {c : Cmp} {xs ys : Bytes} {i : Nat} {a : TbTagVal}

private theorem decode_left (l : View s c.x c.left xs) (size : xs.length = 8)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.prog (beginCmp c s) (Stage.left.after c u xs) ∧ Stable s u := by
  let ⟨u,t,step,keep,ref⟩ := borrow (p := c.prog) (k := c.k) (s := s)
    (id := wordCmpId) (b := 0) (i := 3) (src := 1) (dst := 5) (body := wordCmpBody)
    (ls := Stage.left.ls c unset unset) (ts := Stage.left.tags c .none)
    (ts' := Stage.left.tags c)
    l.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v,call,after⟩ := Stage.run (c := c) .left (l.retag keep.mem ref.live)
    ((Progress.stable keep).below below) size
  exact ⟨v,Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.thenDo step call))),
    keep.trans after⟩

private theorem decode_right (i : Nat) (a : TbTagVal) (r : View s c.y c.right ys)
    (size : ys.length = 8) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.prog (firstHeld c s i a) ((Stage.right i a).after c u ys) ∧
      Stable s u := by
  let g := Stage.right i a
  let ⟨u,t,step,keep,ref⟩ := borrow (p := c.prog) (k := c.k) (s := s)
    (id := wordCmpId) (b := 1) (i := 6) (src := 2) (dst := 9) (body := wordCmpBody)
    (ls := g.ls c unset unset) (ts := g.tags c .none) (ts' := g.tags c)
    r.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v,call,after⟩ := g.run (c := c) (r.retag keep.mem ref.live)
    ((Progress.stable keep).below below) size
  exact ⟨v,Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl
    (Steps.move rfl (Steps.thenDo step call))))),keep.trans after⟩

theorem load_left (l : View s c.x c.left xs) (size : xs.length = 8)
    (fresh : Fresh s.mem) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps c.prog (beginCmp c s) (firstHeld c u s.mem.nextAllocId t) ∧
      Extended s u xs t := by
  let ⟨u,first,keep⟩ := decode_left (c := c) l size below
  have ready : Fresh u.mem := by rw [keep.mem]; exact fresh
  let ⟨v,t,step,after,ref⟩ := loan (s := u) (k := c.k) (p := c.prog)
    (b := 1) (i := 0) (src := 4) (dst := 3)
    (ls := Stage.left.ls c (live (num xs)) unset) (ts := Stage.left.tags c .none)
    (out := firstTag c)
    ready size rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  refine ⟨v,t,Steps.thenDo first ?_,extend_state fresh size keep after ref⟩
  rw [← keep.mem]
  exact step

theorem load_right (i : Nat) (a : TbTagVal) (r : View s c.y c.right ys)
    (size : ys.length = 8) (fresh : Fresh s.mem) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps c.prog (firstHeld c s i a) (pairHeld c u i s.mem.nextAllocId a t) ∧
      Extended s u ys t := by
  let ⟨u,first,keep⟩ := decode_right (c := c) i a r size below
  have ready : Fresh u.mem := by rw [keep.mem]; exact fresh
  let ⟨v,t,step,after,ref⟩ := loan (s := u) (k := c.k) (p := c.prog)
    (b := 2) (i := 1) (src := 8) (dst := 7)
    (ls := [unset,live c.x,live c.y,live (addr i),resident i,dead,unset,unset,live (num ys),dead])
    (ts := firstTag c a) (out := fun t => pairTags c a t .none)
    ready size rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  refine ⟨v,t,Steps.thenDo first (Steps.move rfl ?_),extend_state fresh size keep after ref⟩
  rw [← keep.mem]
  exact step

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

abbrev exitTags (c : Cmp) (t : TbTagVal) :=
  [.none,c.left,c.right,.none,.none,.none,.none,t,.none,.none]

abbrev endCore (c : Cmp) (s : StateTb) (ord : OrderingVal) (i j : Nat) (t : TbTagVal) :=
  c.k.atPc s wordCmpId 3 0
    [live (.ordering ord),live c.x,live c.y,unset,resident i,dead,unset,live (addr j),resident j,dead]
    (exitTags c t)

abbrev compareAt (c : Cmp) (s : StateTb) (i j : Nat) (a b t : TbTagVal) :=
  c.k.atPc s wordCmpId 2 3 (pairSlots c i j (live (addr j))) (pairTags c a b t)

variable {s u z : StateTb} {c : Cmp} {xs ys : Bytes} {i j : Nat} {a b t : TbTagVal}
    {m : MemoryState}

private theorem right_ref (c : Cmp) (i : Nat) (a : TbTagVal) (ref : Ref s ty (addr j) b) :
    ∃ u t, Steps c.prog (pairHeld c s i j a b) (compareAt c u i j a b t) ∧
      Stable s u ∧ Shared u ty (addr j) t := by
  let ⟨u,t,step,keep,child⟩ := borrow (p := c.prog) (k := c.k) (s := s)
    (id := wordCmpId) (b := 2) (i := 2) (src := 7) (dst := 6) (body := wordCmpBody)
    (ls := pairSlots c i j unset) (ts := pairTags c a b .none) (ts' := pairTags c a b)
    ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  exact ⟨u,t,step,keep,child.live⟩

private theorem compare_at (c : Cmp) (b : TbTagVal)
    (fresh : Fresh m) (lx : xs.length = 8) (ly : ys.length = 8)
    (mem : s.mem = twice m xs ys) (below : Below s.nextFrameId s.tbState.frames)
    (l : Shared s ty (addr m.nextAllocId) a) (r : Shared s ty (addr (m.nextAllocId+1)) t) :
    ∃ u, Steps c.prog (compareAt c s m.nextAllocId (m.nextAllocId+1) a b t)
      (endCore c u (order unsigned64 xs ys) m.nextAllocId (m.nextAllocId+1) b) ∧ Stable s u := by
  let st := compareAt c s m.nextAllocId (m.nextAllocId+1) a b t
  have eq : Stable s st := overlay _ _
  let ⟨u,exec,pres⟩ := compare_core (s := st) fresh lx ly mem below
    (l.keep eq.toPreserve) (r.keep eq.toPreserve)
  refine ⟨u,Steps.one ?_,eq.trans pres⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at rfl rfl rfl rfl rfl)

theorem exec_pair (c : Cmp) (left : Extended s u xs a) (right : Extended u z ys b)
    (fresh : Fresh s.mem) (lx : xs.length = 8) (ly : ys.length = 8)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ w, Steps c.prog (pairHeld c z s.mem.nextAllocId u.mem.nextAllocId a b)
      (endCore c w (order unsigned64 xs ys) s.mem.nextAllocId (s.mem.nextAllocId+1) b) ∧
      Stable z w := by
  let ⟨v,t,step,keep,child⟩ := right_ref c s.mem.nextAllocId a right.loan
  have mem : v.mem = twice s.mem xs ys := by rw [keep.mem,right.mem,left.mem]
  have ready := (Progress.stable keep).below (right.below (left.below below))
  have first := (left.loan.live.grow right.grow).keep keep.toPreserve
  rw [left.next_id] at child
  let ⟨w,exec,after⟩ := compare_at c b fresh lx ly mem ready first child
  rw [left.next_id] at step ⊢
  exact ⟨w,Steps.thenDo step exec,keep.trans after⟩

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Anneal.MirSymExec.V2.ProgramExec (Fresh stackAlloc extend find_extend fresh_extend replace_extend)

abbrev exitSlots (c : Cmp) (ord : OrderingVal) :=
  [live (.ordering ord),live c.x,live c.y,dead,dead,dead,dead,dead,dead,dead]

abbrev finished (c : Cmp) (s : StateTb) (ord : OrderingVal) :=
  c.k.atPc s wordCmpId 3 5 (exitSlots c ord) (exitTags c .none)

abbrev dropLeft (c : Cmp) (s : StateTb) (ord : OrderingVal) (i : Nat) :=
  c.k.atPc s wordCmpId 3 3
    [live (.ordering ord),live c.x,live c.y,unset,resident i,dead,dead,dead,dead,dead]
    (exitTags c .none)

variable {s u z w : StateTb} {xs ys : Bytes} {i j r : Nat} {a b : TbTagVal}
    {m : MemoryState} {c : Cmp} {ord : OrderingVal}

private theorem dispose {k : Link} {p : Program} {bb : BasicBlock}
    {st : Nat} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {obj : Allocation}
    (grow : Grows s u) (gone : findAllocation i s.mem.allocations = none)
    (h : Rooted u i r) (clear : miriProtectedTagsOnAlloc i u.tbState.frames = [])
    (find : findAllocation i u.mem.allocations = some obj) (mutable : obj.mutability = .mut)
    (hb : get p.bodies wordCmpId = some wordCmpBody) (bbok : get wordCmpBody.basicBlocks 3 = some bb)
    (pc : get bb.statements st = some (.storageDead j)) (nz : Nat.beq j 0 = false)
    (slot : get ls j = some (resident i)) (wr : set ls j dead = some ls')
    (tags : set ts j .none = some ts') :
    ∃ trees, Steps p (k.atPc u wordCmpId 3 st ls ts)
        (k.atPc (retire u i obj trees) wordCmpId 3 (st+1) ls' ts') ∧ Grows s (retire u i obj trees) := by
  let v := k.atPc u wordCmpId 3 st ls ts
  have same : Stable u v := overlay _ _
  have base := h.keep same.toPreserve
  let ⟨trees,run,other⟩ := release_stack base.tag base.root base.fresh clear find mutable
  refine ⟨trees,Steps.one (statement hb bbok pc rfl ?_),grow.retire gone find other⟩
  unfold Anneal.MirWp.Borrowed.get at slot
  unfold Anneal.MirWp.Borrowed.set at wr tags
  dsimp only [evalStatementTb,Link.frame,FrameTb.mk]
  rw [nz,slot]
  dsimp only
  rw [wr,tags,run]
  rfl

private noncomputable abbrev retired (m : MemoryState) (xs : Bytes) :=
  extend m layout (encoding xs) false

private theorem retire_right {trees : List MiriAllocTree} (fresh : Fresh m)
    (mem : s.mem = saved m ys) :
    (retire s m.nextAllocId (stackAlloc m layout (encoding ys) true) trees).mem = retired m ys := by
  change {s.mem with allocations := replaceAllocation (stackAlloc m layout (encoding ys) false) s.mem.allocations} = _
  rw [mem]
  unfold saved Anneal.MirSymExec.V2.ProgramExec.spill
  rw [replace_extend fresh]
  rfl

private theorem retire_left {trees : List MiriAllocTree} (fresh : Fresh m)
    (mem : s.mem = retired (saved m xs) ys) :
    (retire s m.nextAllocId (stackAlloc m layout (encoding xs) true) trees).mem =
      retired (retired m xs) ys := by
  have same : Nat.beq (stackAlloc m layout (encoding xs) true).allocId m.nextAllocId = true :=
    nat_beq_refl _
  have replace : ∀ tail : List Allocation,
      replaceAllocation (stackAlloc m layout (encoding xs) false)
        ((saved m xs).allocations ++ tail) = (retired m xs).allocations ++ tail := by
    intro tail
    change replaceAllocation (stackAlloc m layout (encoding xs) false)
      (m.allocations ++ [stackAlloc m layout (encoding xs) true] ++ tail) =
        m.allocations ++ [stackAlloc m layout (encoding xs) false] ++ tail
    rw [List.append_assoc,List.append_assoc,
      replaceAllocation_append_of_lt (a' := stackAlloc m layout (encoding xs) false) fresh]
    exact congrArg (m.allocations ++ ·) (replaceAllocation_cons_eq same)
  change {s.mem with allocations := replaceAllocation (stackAlloc m layout (encoding xs) false) s.mem.allocations} = _
  rw [mem]
  exact congrArg (fun allocs => MemoryState.mk (m.nextAllocId+1+1) allocs m.exposedAllocs)
    (replace [stackAlloc (saved m xs) layout (encoding ys) false])

private theorem dead_right (c : Cmp) (ord : OrderingVal) (i : Nat) (fresh : Fresh u.mem)
    (clear : miriProtectedTagsOnAlloc u.mem.nextAllocId z.tbState.frames = [])
    (right : Extended u z ys b) (after : Stable z w) :
    ∃ v, Steps c.prog (endCore c w ord i u.mem.nextAllocId b)
      (dropLeft c v ord i) ∧ Grows u v ∧ v.mem = retired u.mem ys ∧
      v.tbState.frames = w.tbState.frames ∧ v.nextFrameId = w.nextFrameId ∧
      v.callerMem = w.callerMem := by
  let ⟨r,root⟩ := right.root
  have mem := after.mem.trans right.mem
  have found : findAllocation u.mem.nextAllocId w.mem.allocations =
      some (stackAlloc u.mem layout (encoding ys) true) := by
    rw [mem]
    exact find_extend fresh layout (encoding ys) true
  rw [← after.frames] at clear
  let ⟨trees,step,grow⟩ := dispose (p := c.prog) (k := c.k) (j := 8) (st := 0)
    (ls := [live (.ordering ord),live c.x,live c.y,unset,resident i,dead,unset,
      live (addr u.mem.nextAllocId),resident u.mem.nextAllocId,dead]) (ts := exitTags c b)
    (right.grow.trans (Grows.ofPreserve after.toPreserve)) (fresh_free fresh)
    (root.keep after.toPreserve) clear found rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨retire w u.mem.nextAllocId (stackAlloc u.mem layout (encoding ys) true) trees,
    Steps.thenDo step (Steps.move rfl (Steps.one rfl)),grow,
    retire_right fresh mem,rfl,rfl,rfl⟩

private theorem dead_left (c : Cmp) (ord : OrderingVal) (fresh : Fresh s.mem)
    (clear : miriProtectedTagsOnAlloc s.mem.nextAllocId w.tbState.frames = [])
    (left : Extended s u xs a) (after : Grows u w) (mem : w.mem = retired u.mem ys) :
    ∃ v, Steps c.prog (dropLeft c w ord s.mem.nextAllocId) (finished c v ord) ∧
      Grows s v ∧ v.mem = retired (retired s.mem xs) ys ∧
      v.tbState.frames = w.tbState.frames ∧ v.nextFrameId = w.nextFrameId ∧
      v.callerMem = w.callerMem := by
  let ⟨r,root⟩ := left.root
  have found : findAllocation s.mem.nextAllocId w.mem.allocations =
      some (stackAlloc s.mem layout (encoding xs) true) := by
    apply after.find
    rw [left.mem]
    exact find_extend fresh layout (encoding xs) true
  let ⟨trees,step,grow⟩ := dispose (p := c.prog) (k := c.k) (j := 4) (st := 3)
    (ls := [live (.ordering ord),live c.x,live c.y,unset,resident s.mem.nextAllocId,
      dead,dead,dead,dead,dead]) (ts := exitTags c .none)
    (left.grow.trans after) (fresh_free fresh) (after.roots root) clear found
    rfl rfl rfl rfl rfl rfl rfl rfl
  rw [left.mem] at mem
  exact ⟨retire w s.mem.nextAllocId (stackAlloc s.mem layout (encoding xs) true) trees,
    Steps.thenDo step (Steps.one rfl),grow,retire_left fresh mem,rfl,rfl,rfl⟩

theorem cleanup (c : Cmp) (ord : OrderingVal) (safe : Safe s)
    (left : Extended s u xs a) (right : Extended u z ys b) (after : Stable z w) :
    ∃ v, Steps c.prog (endCore c w ord s.mem.nextAllocId (s.mem.nextAllocId+1) b)
      (finished c v ord) ∧ Progress s v := by
  have frames := right.frames.trans left.frames
  have clear : miriProtectedTagsOnAlloc u.mem.nextAllocId z.tbState.frames = [] := by
    rw [frames,left.next_id]
    exact safe.clear _ (Nat.le_succ _)
  let ⟨m,step,grow,mem,f,n,h⟩ := dead_right c ord s.mem.nextAllocId (left.fresh safe.fresh)
    clear right after
  have prev := (f.trans after.frames).trans frames
  have empty : miriProtectedTagsOnAlloc s.mem.nextAllocId m.tbState.frames = [] := by
    rw [prev]
    exact safe.clear _ (Nat.le_refl _)
  let ⟨v,done,last,final,fr,ne,caller⟩ := dead_left c ord safe.fresh empty left grow mem
  rw [left.next_id] at step
  refine ⟨v,Steps.thenDo step done,⟨⟨last,?_,?_,?_,?_⟩,fr.trans prev⟩⟩
  · rw [ne,n]
    exact Nat.le_trans (Nat.le_trans left.next right.next) after.next
  · rw [caller,h,after.caller,right.caller,left.caller]
  · rw [final]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  · intro cm restored
    rw [final]
    exact (restored.extend_dead layout (encoding xs)).extend_dead layout (encoding ys)

theorem body (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (l : View s c.x c.left xs) (r : View s c.y c.right ys)
    (lx : xs.length = 8) (ly : ys.length = 8) :
    ∃ u, Steps c.prog (beginCmp c s) (finished c u (order unsigned64 xs ys)) ∧
      Progress s u := by
  let ⟨u,a,first,left⟩ := load_left (c := c) l lx safe.fresh below
  let ⟨z,b,second,right⟩ := load_right (c := c) s.mem.nextAllocId a (r.grow left.grow)
    ly (left.fresh safe.fresh) (left.below below)
  let ⟨w,cmp,after⟩ := exec_pair c left right safe.fresh lx ly below
  let ⟨v,exit,progress⟩ := cleanup c (order unsigned64 xs ys) safe left right after
  exact ⟨v,Steps.thenDo first (Steps.thenDo second (Steps.thenDo cmp exit)),progress⟩

end U64
end Search
