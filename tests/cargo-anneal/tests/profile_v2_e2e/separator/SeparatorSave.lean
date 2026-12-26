-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorCodec

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (Cell one two)
open Anneal.MirSymExec.V2.ProgramExec (Fresh stackAlloc find_extend)
open Search.Spill.Slot (unused)

namespace Local

noncomputable abbrev pack (v : Local) (s : StateTb) :=
  Promotion.packed s v.layout v.ty v.val v.tags v.raw

-- A promoted local stores the same pointer tags as the immediate value.
-- Exactly one tag is recorded per pointer word, at its actual byte offset.
def Recorded (v : Local) (s : StateTb) (id : Nat) : Prop :=
  match v with
  | .pair x y => tbLookupMemTag id 0 s.memTags = some x.loan ∧
      tbLookupMemTag id 8 s.memTags = some y.loan
  | .field p => tbLookupMemTag id 0 s.memTags = some p.loan

structure Stored (v : Local) (s : StateTb) (id : Nat) : Prop where
  find : findAllocation id s.mem.allocations =
    some ⟨id, 3, .mut, v.raw, true⟩
  tags : v.Recorded s id

variable {s u : StateTb} {v : Local} {id : Nat}

theorem Stored.grow (h : v.Stored s id) (g : Grows s u) : v.Stored u id := by
  refine ⟨g.find h.find, ?_⟩
  have eq := g.stored h.find
  cases v <;> unfold Recorded <;> dsimp only <;>
    first | rw [eq 0, eq 8]; exact h.tags | rw [eq 0]; exact h.tags

theorem Stored.valid (h : v.Stored s id) :
    refValidInMemTb s.mem .shared v.ty (pointer id) {} none [] = .ok () :=
  v.valid h.find rfl rfl rfl

theorem placed (v : Local) (fresh : Fresh s.mem) :
    v.Stored (v.pack s) s.mem.nextAllocId := by
  let i := s.mem.nextAllocId
  refine ⟨?_, ?_⟩
  · cases v <;> exact find_extend fresh _ _ true
  · cases v with
    | pair x y =>
      let tags := ⟨i,8,y.loan⟩ :: ⟨i,0,x.loan⟩ :: tbClearMemTagsRange i 0 16 s.memTags
      change tbLookupMemTag i 0 tags = some x.loan ∧ tbLookupMemTag i 8 tags = some y.loan
      dsimp only [tags, tbLookupMemTag]
      rw [nat_beq_refl]
      exact ⟨rfl, rfl⟩
    | field p =>
      change tbLookupMemTag i 0 (⟨i,0,p.loan⟩ :: tbClearMemTagsRange i 0 8 s.memTags) = _
      rw [tbLookupMemTag, nat_beq_refl]
      rfl

theorem save (v : Local) (fresh : Fresh s.mem) :
    Saved s (v.pack s) v.layout v.raw := by
  refine Saved.pack fresh v.size (Grows.pack (unused fresh) ?_)
  intro i off ne tags
  let id := s.mem.nextAllocId
  cases v with
  | pair x y =>
    change tbLookupMemTag i off (⟨id,8,y.loan⟩ :: ⟨id,0,x.loan⟩ :: tags) = _
    dsimp only [tbLookupMemTag]
    rw [no_beq (Ne.symm ne)]
    rfl
  | field p =>
    change tbLookupMemTag i off (⟨id,0,p.loan⟩ :: tags) = _
    rw [tbLookupMemTag, no_beq (Ne.symm ne)]
    rfl

theorem parent (v : Local) (fresh : Fresh s.mem) :
    Shared (v.pack s) v.ty (pointer s.mem.nextAllocId) (.ptrTag (some s.nextTag)) := by
  refine .ptr (n := v.layout.size) ?_ (.backed rfl rfl (v.save fresh).root.tag
    (v.placed fresh).find ?_)
  · cases v <;> rfl
  · cases v <;> exact Nat.le_refl _

theorem promote (v : Local) (fresh : Fresh s.mem)
    {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {src dst : Nat}
    (typ : get tys src = some v.ty)
    (value : get ls src = some (live v.val))
    (tag : get ts src = some v.tags)
    (slots : set ls src (.indirect ⟨s.mem.nextAllocId, 0⟩) = some ls')
    (tags : set ts src .none = some ts') :
    ∃ u t, evalRefRvalueTb {} dst tys ls ts s (.ref .shared v.ty) .shared (localPlace src) [] =
        .ok (pointer s.mem.nextAllocId, t, ls', ts', u) ∧
      Stable (v.pack s) u ∧ Shared u v.ty (pointer s.mem.nextAllocId) t := by
  let ⟨u, t, step, keep, loan⟩ := (v.parent fresh).share
  have allocated := Promotion.promote (s := s) (unused fresh) v.shape v.encode v.size
    v.positive typ value tag slots tags
  have same : MirTy.beq (.ref .shared v.ty) (.ref .shared v.ty) = true := by
    cases v <;> rfl
  refine ⟨u, t, ?_, keep, loan⟩
  dsimp only [evalRefRvalueTb, localPlace]
  rw [allocated]
  let st := v.pack s
  let i := s.mem.nextAllocId
  change (if !MirTy.beq (.ref .shared v.ty) (.ref .shared v.ty) then
    Except.error FaultKind.unsupported
    else match refValidInMemTb st.mem .shared v.ty (pointer i) {} none [] with
    | .error k => .error k
    | .ok () => match tbReborrowVal st none .default_ false (.ref .shared v.ty) (pointer i)
        (.ptrTag (tbLookupRootTag i st.allocRootTags)) {} none [] [] with
      | .error k => .error k
      | .ok (z,r) => .ok (pointer i, r, ls', ts', z)) = _
  rw [same, (v.placed fresh).valid, (v.save fresh).root.root, step]
  rfl

end Local

end Separator
