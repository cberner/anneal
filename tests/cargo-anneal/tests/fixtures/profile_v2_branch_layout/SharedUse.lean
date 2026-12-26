-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedHeap
import TbSteps

namespace SharedUse
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp SharedHeap TbTrace

abbrev usize := MirTy.int .isize false
abbrev opt := MirTy.option usize
abbrev refOpt := MirTy.ref .shared opt

-- Freeze reborrows leave caller memory, local slots and the tag of
-- the source reference intact. The result has the next fresh tag.
theorem borrow {s : StateTb} {x : Loans} {id size t len : Nat} {p : PtrVal}
    (rules : Rules) (valid : Valid s.mem x) (alloc : Found s.mem id size)
    (old : x.known id t) (aid : p.allocId = some id)
    (room : p.offsetBytes.toNat + len ≤ size) :
    ∃ y, tbReborrowOnePtr (x.apply s) none .default_ false .shared false
        p (tag t) {} len = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known id x.next := by
  let ⟨y, step, frame, next, ok, kept, fresh⟩ :=
    rules.borrow s.mem x valid id size alloc t _ len old room
  refine ⟨y, ?_, ok, kept, fresh⟩
  unfold tbReborrowOnePtr
  rw [aid]
  dsimp only [Loans.apply, tag, tbExtractPtrTag?]
  rw [step]
  dsimp only
  rw [Nat.beq_refl, frame, next]
  rfl

theorem read {s : StateTb} {x : Loans} {id size t len off : Nat}
    (rules : Rules) (valid : Valid s.mem x) (alloc : Found s.mem id size)
    (old : x.known id t) (room : off + len ≤ size) :
    ∃ y, tbAccessMem (x.apply s) (some id) (some t) off len .read =
        .ok (y.apply s) ∧ Valid s.mem y ∧ Extends x y := by
  let ⟨y, step, frame, next, ok, kept⟩ :=
    rules.read s.mem x valid id size alloc t off len old room
  refine ⟨y, ?_, ok, kept⟩
  dsimp only [tbAccessMem, Loans.apply]
  rw [step, frame, next]

theorem field_ref {tys : List MirTy} {xs : Slots} {ts : TbTrace.Tags}
    {i j k : Nat} {x y : Loans} {s : StateTb} {t : Nat} {p : PtrVal}
    (aligned : pathIsUnderAlignedV2
      ((Trusted.MirSemantics.getElem? tys i).getD .unsupported)
      [.deref, .field j opt] = false)
    (addr : placeAddrTb tys xs ts (x.apply s) i [.deref, .field j opt] =
      .ok (opt, .shared, p, some t, xs, ts, x.apply s))
    (good : refValidInMemTb s.mem .shared opt (.ptr p) {} none [] = .ok ())
    (step : tbReborrowOnePtr (x.apply s) none .default_ false .shared false
      p (tag t) {} 16 = .ok (y.apply s, tag x.next)) :
    evalRvalueTb {} (some k) tys xs ts (x.apply s) refOpt
        (.ref .shared ⟨i, [.deref, .field j opt]⟩) [] =
      .ok (.ptr p, tag x.next, xs, ts, y.apply s) := by
  change evalRefRvalueTb {} k tys xs ts (x.apply s) refOpt
    .shared ⟨i, [.deref, .field j opt]⟩ [] = _
  dsimp only [evalRefRvalueTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2]
  rw [aligned, addr]
  dsimp only
  rw [show Mutability.beq .shared .mut = false from rfl, Bool.and_false]
  change (match refValidInMemTb s.mem .shared opt (.ptr p) {} none [] with
    | .error e => Except.error e
    | .ok () =>
      match tbReborrowOnePtr (x.apply s) none .default_ false .shared false
          p (tag t) {} 16 with
      | .error e => Except.error e
      | .ok (z, tv) => .ok (Val.ptr p, tv, xs, ts, z)) = _
  rw [good]
  dsimp only
  rw [step]

theorem field_addr {tys : List MirTy} {xs : Slots} {ts : TbTrace.Tags}
    {s : StateTb} {i j t size align off : Nat} {obj : MirTy} {a : Allocation}
    (ty : Trusted.MirSemantics.getElem? tys i = some (.ref .shared obj))
    (val : Trusted.MirSemantics.getElem? xs i =
      some (slot (.ptr ⟨some 2, 0, .isize⟩)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t))
    (sz : isUnsizedTy obj = false)
    (lay : layoutOfTyV2 obj = some ⟨size, align⟩)
    (proj : projectMemoryLayoutV2 obj [.field j opt] = .ok (opt, off))
    (find : findAllocation 2 s.mem.allocations = some a)
    (live : a.live = true) (room : isInBounds a 0 size = true)
    (alg : isAligned a 0 align = true) :
    placeAddrTb tys xs ts s i [.deref, .field j opt] =
      .ok (opt, .shared, ⟨some 2, UInt64.ofNat off, .isize⟩, some t,
        xs, ts, s) := by
  unfold placeAddrTb
  rw [ty, val, tv]
  dsimp only [slot, readSlotValTb]
  rw [sz, lay]
  dsimp only
  rw [proj]
  dsimp only
  rw [find]
  dsimp only
  rw [live, show (0 : UInt64).toNat = 0 from rfl, room, alg, Nat.zero_add]
  rfl

end SharedUse
