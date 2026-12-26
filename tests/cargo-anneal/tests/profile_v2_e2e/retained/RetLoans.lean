-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetInvoke

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {a : Arguments} {base s t : StateTb} {parent child tag : TbTagVal} {bs : List AllocByte}
  {fmt : Layout} {raw : Bytes} {n i j env id : Nat} {tail : List Nat} {item : PtrVal}
  {b d : MiriTbState}

private theorem carry (range : Range t item tag 8) (point : item.allocId = some id)
    (different : env ≠ id) (far : Exclusive.Away t (Exclusive.enter t b d) env) :
    Range (Exclusive.enter t b d) item tag 8 := by
  cases range with
  | backed alloc ptr loan find bound =>
    rw [point] at alloc
    cases alloc
    have frame : FrameFor t (Exclusive.enter t b d) id :=
      ⟨rfl,rfl,far id (Ne.symm different),Nat.le_add_right _ 2⟩
    exact .backed point ptr (loan.frame frame) find bound

/-- A single mutable closure slot is used throughout the map. Each
iteration gets a separate protected reference to the current `usize`
as well as a new protected reference to the environment. -/
theorem Context.loans [UnitEntry] (ctx : Context a base fmt raw n parent child bs) :
    Loans base a (a.site parent child base.mem.nextAllocId)
      (Position a base n child bs) fmt raw n := by
  refine ⟨?_,fun pos => Position.finish ctx pos⟩
  intro s i j tail pos acc
  let ⟨item,id,advance,alloc,point,width,diff,data,rest⟩ := pos.current ctx
  let snap := pos.snapshot
  let shared := snap.grows.query (k := .indices) ctx.resident ctx.parent
  have range := item_range (a := a) shared alloc point (data.grow snap.grows)
  let ⟨t,tag,borrow,stay,live,owned⟩ := share_item range point diff pos.owns
  have after := snap.keep stay.toPreserve
  have frames := stay.frames.trans pos.frames
  have below : Below t.nextFrameId t.tbState.frames := by
    rw [frames]
    exact fun _ h => Nat.lt_of_lt_of_le (ctx.safe.below _ h) after.next
  have quiet : Exclusive.Quiet base.mem.nextAllocId t.tbState.frames := by
    rw [frames]
    exact ctx.quiet
  let ⟨b,d,reserve,opened,activate,running,stack,away⟩ :=
    owned.enter quiet below (after.find ctx.safe) rfl rfl
  have before : Below t.nextFrameId base.tbState.frames := by rw [← frames]; exact below
  rw [frames] at stack
  let ⟨u,tv,next,keep,arg,loans⟩ := running.borrow ctx.quiet before
    (Nat.lt_succ_self t.nextFrameId) stack (carry live point diff away)
  let acquired := after.away ctx.safe.free away rfl rfl rfl rfl
    (Nat.le_add_right _ 2) (Nat.le_succ _)
  have current := acquired.keep keep
  have valid := after.args ctx.safe ctx.size (ctx.src.grow after.grows).page.header
    point width diff (data.grow after.grows)
  exact ⟨item,t,Exclusive.adopt t b,tag,newTag t,_,advance,borrow,
    borrow_env snap.root reserve,closure_call a parent child i acc valid opened activate next,
    invoke ctx current loans point data arg rest pos.bounds acc⟩

end Removals
