-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchField

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

/-- A sufficient condition for calling an Arc-backed page method is
that no suspended caller can reach a vector or box handle. This is a
property of the code path, independent of the reference arguments. -/
noncomputable def heapFrame (k : Link) :=
  k.rest.any fun fr => match get program.bodies fr.frame.defId with
    | some b => b.locals.any tyHasHeapHandleTb
    | none => true

def Clear (k : Link) := heapFrame k = false

/-- The direct call guard permits some read-only Arc views. A stack
without heap handles satisfies the guard for every callee, without
needing any of those exceptions. -/
private theorem no_conflict (body : Body) (fs : List FrameTb)
    (ok : (fs.any fun fr => match get program.bodies fr.frame.defId with
      | some b => b.locals.any tyHasHeapHandleTb
      | none => true) = false) :
    (fs.any fun fr => match get program.bodies fr.frame.defId with
      | some b => tbArcViewConflict b body true
      | none => true) = false := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    rw [List.any_cons] at ok ⊢
    cases found : get program.bodies f.frame.defId with
    | none => rw [found] at ok; cases ok
    | some b =>
      rw [found] at ok
      dsimp only at ok
      cases heap : b.locals.any tyHasHeapHandleTb with
      | true => rw [heap] at ok; cases ok
      | false =>
        rw [heap] at ok
        dsimp only
        unfold tbArcViewConflict
        rw [heap]
        exact ih ok

noncomputable def guarded (k : Link) (body : Body) (r : StepResult StateTb TerminalOut) :
    StepResult StateTb TerminalOut :=
  let conflict := k.rest.any fun fr => match get program.bodies fr.frame.defId with
    | some b => tbArcViewConflict b body true
    | none => true
  match (if conflict then .fault .unsupported else tbContinueStep r) with
  | .step st => .step st
  | .done (out, _) => .done out
  | .fault k => .fault k

theorem Clear.run {k : Link} (ok : Clear k) {body : Body} (r : StepResult StateTb TerminalOut) :
    guarded k body r = continuing r := by
  unfold guarded
  dsimp only
  rw [ite_bool_false (no_conflict body k.rest ok)]
  rfl

/-- Unary `&self -> usize` calls share the same calling convention despite
different destination and scratch slots in the captured callers. -/
structure Getter where
  id : Nat
  body : Body
  block : Nat
  pc : Nat
  slots : Val → Nat → List LocalSlot
  tags : TbTagVal → List TbTagVal

structure Site where
  entry : Nat
  k : Link
  id : Nat
  tys : List MirTy
  block : Nat
  pc : Nat
  dst : Nat
  slots : LocalSlot → LocalSlot → List LocalSlot
  tags : TbTagVal → List TbTagVal

noncomputable abbrev Site.prog (a : Site) := entryProgForBody program a.entry

abbrev Site.before (a : Site) (s : StateTb) :=
  a.k.atPc s a.id a.block (a.pc-1) (a.slots unset unset) (a.tags .none)

abbrev Site.calling (a : Site) (s : StateTb) (v : Val) (t : TbTagVal) :=
  a.k.atPc s a.id a.block a.pc (a.slots unset (live v)) (a.tags t)

abbrev Site.saved (a : Site) :=
  a.k.frame a.id a.block a.pc (a.slots unset unset) (a.tags .none)

abbrev Site.next (a : Site) (s : StateTb) :=
  nextLink s a.saved a.k.rest a.dst (a.block+1)

abbrev Site.after (a : Site) (s : StateTb) (n : Nat) :=
  a.k.atPc s a.id (a.block+1) 0 (a.slots (word n) unset) (a.tags .none)

noncomputable abbrev Getter.start (g : Getter) (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) :=
  k.atPc s g.id 0 0 (initLocalsLoop g.body [v] 0 g.body.locals)
    (tbInitCallLocalTags g.body.argumentCount [t] 0 g.body.locals)

abbrev Getter.done (g : Getter) (k : Link) (s : StateTb) (v : Val) (t : TbTagVal) (x : Nat) :=
  k.atPc s g.id g.block g.pc (g.slots v x) (g.tags t)

structure Getter.Reads (g : Getter) (s : StateTb) (v : Val) (n x : Nat) : Prop where
  fit : Fits x
  tm : lookupBodyTbMeta g.id g.body.tbMeta [] = {}
  args : (g.body.locals.drop 1).take g.body.argumentCount = [receiver]
  retire : ∀ u, tbRetireSlots u (g.slots v x) = .ok u
  run : ∀ e k {u t}, Clear k → Preserve s u → Receiver u v t n →
    ∃ z, Steps (entryProgForBody program e) (g.start k u v t) (g.done k z v t x) ∧ Stable u z

variable {s : StateTb} {g : Getter} {n x : Nat} {v : Val} {t : TbTagVal}

theorem Site.run (a : Site) (self : Receiver s v t n) (getter : g.Reads s v n x)
    (clear : Clear a.k) (nextClear : ∀ u, Clear (a.next u))
    (loan : ∃ u r, Steps a.prog (a.before s) (a.calling u v r) ∧ Stable s u ∧ Ref u ty_4 v r)
    (push : ∀ u r, evalStepTbWith a.prog tbProgramMeta 0 (a.calling u v r) =
      guarded a.k g.body
      (enterCalleeTb tbProgramMeta a.prog a.saved a.k.rest (a.calling u v r) g.id g.body
        [(receiver,v)] [r] (localPlace a.dst) (some (a.block+1))))
    (dest : ∀ u, resolvePlaceDestTb a.tys (a.slots unset unset) (a.tags .none) u
        (localPlace a.dst) uint = .ok (imm a.dst, u))
    (empty : get (a.slots unset unset) a.dst = some unset)
    (write : set (a.slots unset unset) a.dst (word x) = some (a.slots (word x) unset))
    (tags : set (a.tags .none) a.dst .none = some (a.tags .none))
    (ret : ∀ u z r, let st := g.done (a.next u) z v r x
      evalStepTbWithState a.prog tbProgramMeta 0 st =
        retDirect st u.nextFrameId (g.slots v x) a.k a.id (a.block+1) a.dst a.tys
          (a.slots unset unset) (a.tags .none) uint (usize x) .none) :
    ∃ u, Steps a.prog (a.before s) (a.after u x) ∧ Stable s u := by
  let ⟨u,r,prep,first,ref⟩ := loan
  let st := a.calling u v r
  have ready : Stable u st := overlay _ _
  have before := first.trans ready
  have params : Params st [receiver] [v] [r] := .shared (ref.live.keep ready.toPreserve) .nil
  let ⟨w,_,call,pres,top,params'⟩ := direct (self.header.keep before.toPreserve).call
    (self.keep before).below params rfl getter.tm getter.args ((push u r).trans (clear.run _))
  have keep := before.toPreserve.trans pres
  cases params' with
  | plain bad _ => cases bad
  | @shared _ _ tag _ _ _ live rest =>
    cases rest
    have recv : Receiver w v tag n := ⟨self.header.keep keep,live,top.below⟩
    let ⟨z,body,endBody⟩ := getter.run a.entry (a.next u) (nextClear u) keep recv
    have done : Stable z (g.done (a.next u) z v tag x) := overlay _ _
    have end_ := endBody.trans done
    let ⟨out,return_,stable⟩ := pop (ready.toPreserve.trans (pres.trans end_.toPreserve))
      (end_.top top) getter.retire getter.fit.valid dest empty write tags (ret u z tag)
    exact ⟨out,Steps.thenDo prep (Steps.thenDo call (Steps.thenDo body return_)),first.trans stable⟩

noncomputable abbrev count : Getter :=
  ⟨10,body_10,0,1,fun v x => [word x,live v],fun t => [.none,t]⟩

theorem read_count (s : StateTb) (v : Val) (n : Nat) (fit : n ≤ 65535) :
    count.Reads s v n n where
  fit := Nat.lt_of_le_of_lt fit (by decide)
  tm := rfl
  args := rfl
  retire _ := rfl
  run e k {_ _} _ _ h := num_keys e k h.header h.shared

end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Captured Search

noncomputable abbrev plusOne (e : Nat) (k : Link) (v : Val) (t : TbTagVal) : Site :=
  ⟨e,k,4,body_4.locals,0,3,2,fun x y => [unset,live v,x,y,unset],
    fun b => [.none,t,.none,b,.none]⟩

noncomputable abbrev children : Getter :=
  ⟨4,body_4,2,2,fun v x => [word x,live v,dead,dead,unset],
    fun t => [.none,t,.none,.none,.none]⟩

theorem children_fits {n : Nat} (fit : n ≤ 65535) : Fits (n+1) :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ fit) (by decide)

theorem read_children (s : StateTb) (v : Val) (n : Nat) (fit : n ≤ 65535) :
    children.Reads s v n (n+1) where
  fit := children_fits fit
  tm := rfl
  args := rfl
  retire _ := rfl
  run e k {u t} clear _ self := by
    let a := plusOne e k v t
    let ref := self.header.ref self.shared
    have init : Steps a.prog (children.start k u v t) (a.before u) :=
      Steps.move rfl (Steps.one rfl)
    let ⟨z,steps,stable⟩ := a.run self (read_count u v n fit) clear (fun _ => clear)
      (borrow (ts' := a.tags) ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ => rfl) rfl) (fun _ _ => by rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
    refine ⟨z,Steps.thenDo init (Steps.thenDo steps ?_),stable⟩
    have fit' : Fits n := Nat.lt_of_le_of_lt fit (by decide)
    have result := children_fits fit
    have add := fit'.add (show Fits 1 from by unfold Fits; decide) result
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr rfl) rfl rfl add) result.pair rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl result.valid rfl rfl rfl rfl) ?_
    exact Steps.one rfl

end Branch
