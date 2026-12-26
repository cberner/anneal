-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchIndex
public import BranchCompare

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

/-- The probe retains the query reborrow while key(mid) traverses the
accessor and reborrows the Arc-backed page. -/
structure Probe where
  a : Frame
  lo : Nat
  hi : Nat
  mid : Nat

namespace Probe

abbrev slots (c : Probe) (left : LocalSlot) (xs : List LocalSlot) :=
  c.a.args.locals unset
    ([word c.lo,word c.hi,dead,unit,unit,unset,dead,dead,word c.mid,dead,dead,
      unset,left] ++ xs ++ [unset])

abbrev tags (c : Probe) (left key arg : TbTagVal) :=
  [TbTagVal.none,c.a.args.accessorTag,c.a.args.queryTag] ++ List.replicate 12 .none ++
    [left,.none,.none,key,arg] ++ List.replicate 41 .none

abbrev start (c : Probe) (s : StateTb) := c.a.probe s c.lo c.hi c.mid

abbrev query (c : Probe) (s : StateTb) (x : LocalSlot) (t : TbTagVal) (pc : Nat) :=
  c.a.link.atPc s c.a.id 4 pc (c.slots x [dead,dead,dead,dead,dead]) (c.tags t .none .none)

abbrev lending (c : Probe) (s : StateTb) (q : TbTagVal) (x : LocalSlot) (t : TbTagVal) (pc : Nat) :=
  c.a.link.atPc s c.a.id 4 pc (c.slots (live c.a.args.query) [unset,unset,unset,x,dead])
    (c.tags q .none t)

noncomputable abbrev site (c : Probe) (q : TbTagVal) : IndexCall :=
  ⟨c.a.entry,c.a.link,c.a.id,c.a.body.locals,4,5,12,18,
    fun x y z => c.slots (live c.a.args.query) [unset,unset,x,y,z],c.tags q⟩

variable {c : Probe} {s : StateTb} {n : Nat} {xs : Bytes}

theorem first (page : View s c.a.args.query c.a.args.queryTag xs) :
    ∃ u q, Steps c.a.prog (c.start s) (c.lending u q unset .none 9) ∧
      Stable s u ∧ View u c.a.args.query q xs := by
  have prep : Steps c.a.prog (c.start s) (c.query s unset .none 4) := by
    unfold start Frame.probe query Frame.id
    cases c.a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  have loan : ∃ u q, Steps c.a.prog (c.query s unset .none 4)
      (c.query u (live c.a.args.query) q 5) ∧ Stable s u ∧ Ref u bytes c.a.args.query q := by
    unfold query Frame.id
    cases c.a.fixed <;>
      exact borrow (ts' := fun q => c.tags q .none .none) page.ref
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,q,step,keep,ref⟩ := loan
  refine ⟨u,q,Steps.thenDo prep (Steps.thenDo step ?_),keep,page.retag keep.mem ref.live⟩
  unfold query lending Frame.id
  cases c.a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem second (q : TbTagVal)
    (h : Receiver s c.a.args.accessor c.a.args.accessorTag n) (fit : Fits c.mid) :
    ∃ u t, Steps c.a.prog (c.lending s q unset .none 9)
        ((c.site q).submit u c.a.args.accessor t c.mid) ∧
      Stable s u ∧ Receiver u c.a.args.accessor t n := by
  have loan : ∃ u t, Steps c.a.prog (c.lending s q unset .none 9)
      (c.lending u q (live c.a.args.accessor) t 10) ∧ Stable s u ∧
      Ref u ty_4 c.a.args.accessor t := by
    unfold lending Frame.id
    cases c.a.fixed <;>
      exact borrow (ts' := c.tags q .none) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,ref⟩ := loan
  refine ⟨u,t,Steps.thenDo step ?_,keep,h.header.keep keep.toPreserve,ref.live,(h.keep keep).below⟩
  unfold lending IndexCall.submit site Frame.id
  cases c.a.fixed <;> exact Steps.move rfl (Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl))

theorem push (q : TbTagVal) {t : TbTagVal}
    (h : Receiver s c.a.args.accessor t n) (clear : Clear c.a.link) (fit : c.mid ≤ 65535) :
    ∃ u r, Steps c.a.prog ((c.site q).submit s c.a.args.accessor t c.mid)
        (Column.keys.begin ((c.site q).callee s c.a.args.accessor r c.mid) u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      Receiver u c.a.args.accessor r n := by
  refine (c.site q).enter 5 body_5 h fit clear rfl rfl ?_
  unfold IndexCall.prog IndexCall.saved IndexCall.submit site Frame.id
  cases c.a.fixed <;> rfl

theorem next_clear (c : Probe) (q : TbTagVal) (s : StateTb) (clear : Clear c.a.link) :
    Clear ((c.site q).next s) := by
  unfold Clear heapFrame IndexCall.next IndexCall.saved site Frame.id
  cases c.a.fixed <;> exact clear

end Probe
end Branch
