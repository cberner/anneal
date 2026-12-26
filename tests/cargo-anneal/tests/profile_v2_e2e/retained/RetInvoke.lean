-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetRestore

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {a : Arguments} {base s : StateTb} {parent child tag : TbTagVal} {bs : List AllocByte}
  {fmt : Layout} {raw : Bytes} {n i j id p q fid : Nat} {tail : List Nat} {item : PtrVal}

private theorem resume (ctx : Context a base fmt raw n parent child bs)
    (c : Callback) (snap : Snapshot a base child bs s)
    (loans : Exclusive.Callback s base.mem.nextAllocId base.nextTag p q fid base.tbState.frames)
    (unread : Buffer base.mem a.q (i+1) tail)
    (bound : Every (fun x => x < n) tail) (w : StateTb) (amount : Nat) (stable : Stable s w) :
    ∃ tb, miriExitCallFrame w.mem w.tbState fid = .ok tb ∧
      Position a base n child bs {(c.exit w a.handle child amount) with tbState := tb}
        (i+1) tail := by
  have current := snap.keep stable.toPreserve
  let ⟨st,tb,done,far,keep,owned,frames⟩ :=
    (loans.keep stable).exit (current.find ctx.safe) rfl
  have released := current.away ctx.safe.free far rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _)
  let final := {(c.exit w a.handle child amount) with tbState := tb}
  have overlay : Stable {w with tbState := tb} final := Borrowed.overlay _ _
  have last := (released.keep keep).keep overlay.toPreserve
  exact ⟨tb,done,last,owned.keep overlay.fresh rfl,frames,unread,bound⟩

theorem invoke [UnitEntry] (ctx : Context a base fmt raw n parent child bs)
    (snap : Snapshot a base child bs s)
    (loans : Exclusive.Callback s base.mem.nextAllocId base.nextTag p q fid base.tbState.frames)
    (point : item.allocId = some id)
    (data : Stored base.mem id item.offsetBytes.toNat unsigned (usize j))
    (range : Range s item tag 8) (unread : Buffer base.mem a.q (i+1) tail)
    (bounds : Every (fun x => x < n) (j :: tail)) (acc : Nat) :
    let m := a.site parent child base.mem.nextAllocId
    let c := Site.invoke m fid i acc item (.ptrTag (some q)) tag
    Invocation m (Position a base n child bs) a.handle fmt raw n (c.input s) i acc j tail := by
  let m := a.site parent child base.mem.nextAllocId
  let env := TbTagVal.ptrTag (some q)
  let c := Site.invoke m fid i acc item env tag
  let ⟨u,st,stable,reads,current,far⟩ := fetched c rfl rfl point
    (data.grow snap.grows) range snap.word loans
  let z := {c.pre u 3 (word j) unset unset .none with tbState := st}
  have after : Snapshot a base child bs z := (snap.keep stable.toPreserve).away ctx.safe.free
    far rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨fid,item,env,tag,s,u,z,child,rfl,bounds _ (.head _),reads,
    (ctx.src.grow after.grows).page,current.below,ctx.handle after.grows,
    resume ctx c after current unread (fun _ h => bounds _ (.tail _ h))⟩

end Removals
