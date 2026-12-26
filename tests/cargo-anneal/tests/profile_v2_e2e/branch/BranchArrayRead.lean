-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchChildRead
public import LeafReadBytes
public import PageSteps

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child.Access

structure Chunk where
  c : Access
  v : Val
  t : TbTagVal

namespace Chunk

abbrev slots (h : Chunk) (out arr res loan : LocalSlot) :=
  Load.childInit h.c.b h.c.x ++ [out,arr,res,loan,live h.v,dead,live h.c.w.page,
    dead,dead,dead,dead,dead,dead,unset,live h.c.w.object]

abbrev tags (h : Chunk) (out loan : TbTagVal) :=
  [TbTagVal.none,h.c.b.t] ++ List.replicate 20 .none ++
    [out,.none,.none,loan,h.t,.none,h.c.w.returned] ++
    List.replicate 7 .none ++ [h.c.w.original]

abbrev loaned (h : Chunk) (s : StateTb) (t : TbTagVal) :=
  h.c.b.k.atPc s 3 14 1
    (Load.childInit h.c.b h.c.x ++ [unset,unset,unset,live h.v,live h.v,unset,
      live h.c.w.page,dead,unset,dead,dead,dead,dead,unset,live h.c.w.object])
    (h.tags .none t)

abbrev cast (h : Chunk) (s : StateTb) (t : TbTagVal) :=
  h.c.b.k.atPc s 3 14 3 (h.slots unset unset unset (live h.v)) (h.tags .none t)

abbrev tried (h : Chunk) (s : StateTb) (xs : Bytes) :=
  h.c.b.k.atPc s 3 15 0 (h.slots unset unset (live (arrayResult xs)) unset)
    (h.tags .none .none)

abbrev unwrap (h : Chunk) (s : StateTb) (xs : Bytes) :=
  h.c.b.k.atPc s 3 15 1 (h.slots unset unset (live (arrayResult xs)) dead)
    (h.tags .none .none)

abbrev copied (h : Chunk) (s : StateTb) (xs : Bytes) :=
  h.c.b.k.atPc s 3 16 0 (h.slots unset (live (arrayBytes xs)) unset dead)
    (h.tags .none .none)

abbrev invoke (h : Chunk) (s : StateTb) (xs : Bytes) :=
  h.c.b.k.atPc s 3 16 1 (h.slots unset (live (arrayBytes xs)) dead dead)
    (h.tags .none .none)

noncomputable abbrev resultTy := (get body_3.locals 24).getD .unsupported

theorem format : ByteArray.Format 8 resultTy :=
  ⟨.inr (.inl rfl),_,_,_,rfl⟩

variable {s : StateTb} {xs : Bytes}

theorem prepare (h : Chunk) (view : View s h.v h.t xs) :
    ∃ u t, Steps h.c.b.prog (h.c.result s h.v h.t) (h.cast u t) ∧ Stable s u ∧
      View u h.v t xs := by
  have step : ∃ u t, Steps h.c.b.prog (h.c.result s h.v h.t)
      (h.loaned u t) ∧ Stable s u ∧ Ref u bytes h.v t := by
    exact borrow (ts' := h.tags .none) view.ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,run,keep,loan⟩ := step
  exact ⟨u,t,Steps.thenDo run (Steps.move rfl (Steps.one rfl)),keep,
    view.retag keep.mem loan.live⟩

theorem copy (h : Chunk) (view : View s h.v h.t xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 8) :
    ∃ u, Steps h.c.b.prog (h.c.result s h.v h.t) (h.invoke u xs) ∧ Stable s u := by
  let ⟨w,t,step,pres,loan⟩ := h.prepare view
  have init := pres.trans (show Stable w (h.cast w t) from overlay _ _)
  have fresh : Below (h.cast w t).nextFrameId (h.cast w t).tbState.frames := by
    rw [init.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) init.next
  have ready : Stable w (h.cast w t) := overlay _ _
  let ⟨u,exec,keep⟩ := ByteArray.from_slice format (loan.keep ready.toPreserve) fresh size 24
  have castOk : Steps h.c.b.prog (h.cast w t) (h.tried u xs) :=
    Steps.one (eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exec (write_at (ByteArray.validResult format size) rfl rfl rfl rfl))
  have unpack : Steps h.c.b.prog (h.unwrap u xs) (h.copied u xs) :=
    Steps.one (eval_core (s'' := h.unwrap u xs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ByteArray.unwrap format (h.unwrap u xs) 23 size)
      (write_at (ByteArray.valid size) rfl rfl rfl rfl))
  exact ⟨u,Steps.thenDo step (Steps.thenDo castOk (Steps.move rfl
    (Steps.thenDo unpack (Steps.one rfl)))),init.trans keep⟩

end Chunk
end Child.Access
end Branch
