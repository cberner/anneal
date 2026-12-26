-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetExit
public import Advance

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Anneal.MirSymExec.V2.ProgramExec (Restored)

/-- A mapper can leave its caller's memory unchanged, or append its
one private, now-dead closure slot. In particular it cannot leave
arbitrary allocations in the suffix. -/
def MapperSlot (m u : MemoryState) : Prop :=
  u = m ∨ ∃ bs : List AllocByte, bs.length = 8 ∧
    u = Anneal.MirSymExec.V2.ProgramExec.extend m ⟨8,3⟩ bs false

/-- A continuation can return its result under the same Tree Borrows
frame stack. Existing allocations and their active tags are preserved.
A dead private slot for the mapper is allowed. -/
structure Restorable (a : Arguments) (start s : StateTb) : Prop
    extends Ready a s, Search.U64.Progress start s where
  safe : Search.U64.Safe s
  slot : MapperSlot start.mem s.mem

variable {a : Arguments} {start s u : StateTb}

theorem Restorable.refl (ready : Ready a s) (saved : Search.U64.Safe s) :
    Restorable a s s :=
  ⟨ready,.refl _,saved,.inl rfl⟩

theorem Restorable.restored (h : Restorable a start s) :
    Restored start.callerMem s.mem := by
  rw [← h.caller]
  exact h.safe.restored

theorem Restorable.keep (h : Restorable a start s) (stable : Stable s u) :
    Restorable a start u :=
  ⟨h.toReady.keep stable,h.toProgress.trans (.stable stable),
    (Search.U64.Progress.stable stable).safe h.safe,by rw [stable.mem]; exact h.slot⟩

theorem Restorable.before (h : Restorable a s u) (stable : Stable start s) :
    Restorable a start u :=
  ⟨h.toReady,(Search.U64.Progress.stable stable).trans h.toProgress,h.safe,by rw [← stable.mem]; exact h.slot⟩

abbrev Cursor := StateTb → Nat → List Nat → Prop

/-- The memory interface of a callback. Besides the two loads, a frame
protector must be released safely if control reaches the return instruction.
Stable preserves shared tags and frames the private mutable environment. -/
def Invocation (m : Site) (ready : Cursor) (v : Val) (fmt : Layout) (raw : Bytes) (n : Nat)
    (start : StateTb) (i acc j : Nat) (tail : List Nat) : Prop :=
  ∃ fid ptr env item s u z t, let c := Site.invoke m fid i acc ptr env item
    start = c.input s ∧ j < n ∧ Reads c s u z j v t ∧ Page z v fmt raw n ∧
    Below z.nextFrameId z.tbState.frames ∧ Ref z accessorStruct v t ∧
    ∀ w amount, Stable z w →
      ∃ tb, miriExitCallFrame w.mem w.tbState fid = .ok tb ∧
        ready {(c.exit w v t amount) with tbState := tb} (i + 1) tail

abbrev invariant (origin : StateTb) (a : Arguments) (m : Site) (ready : Cursor) (fmt : Layout) (raw : Bytes) (n : Nat) :
    Invariant where
  ready := ready
  entry := Invocation m ready a.handle fmt raw n
  released := fun s => Restorable a origin s ∧ Page s a.handle fmt raw n

/-- The dispatcher borrows one input and the same environment at each
iteration. On exhaustion it releases that environment allocation. -/
structure Loans (origin : StateTb) (a : Arguments) (m : Site) (ready : Cursor) (fmt : Layout) (raw : Bytes)
    (n : Nat) : Prop where
  enter : ∀ {s i j tail}, ready s i (j :: tail) → ∀ acc,
    ∃ ptr t u itemTag envTag start,
      ptrAdvanceElem s.mem 8 m.q i = .ok ptr ∧
      tbReborrowVal s none .default_ false (.ref .shared unsigned) (.ptr ptr) m.parent
        { isFreeze := true } none m.p.vtables = .ok (t, itemTag) ∧
      tbReborrowVal t none .default_ false (.ref .mut m.env) m.envPtr
        (tbStampValFromRoots s.allocRootTags m.envPtr) { isFreeze := true } none m.p.vtables =
          .ok (u, envTag) ∧
      m.enter u i acc ptr envTag itemTag = .step start ∧
      Invocation m ready a.handle fmt raw n start i acc j tail
  release : ∀ {s i}, ready s i [] → ∃ t,
    deallocateLocalTb s (.indirect m.slot) = .ok t ∧ Restorable a origin t ∧ Page t a.handle fmt raw n

theorem callbacks [UnitEntry] {origin : StateTb} {a : Arguments} {parent child : TbTagVal} {id : Nat}
    {fmt : Layout} {raw : Bytes} {xs : List Entry} {ready : Cursor}
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (contract : Measures fmt raw xs.length)
    (loans : Loans origin a (a.site parent child id) ready fmt raw xs.length) :
    let m := a.site parent child id
    Calls m (invariant origin a m ready fmt raw xs.length)
      (fun j => Retained.lengthOfPairs fmt raw xs.length j (j+1)) := by
  let m := a.site parent child id
  have enough : payloadBytes xs < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fits.2.2.2) small
  refine ⟨loans.enter, ?_, loans.release⟩
  intro start i acc j tail amount entered added measured
  let ⟨fid, ptr, env, item, s, u, z, t, shape, index, reads, page, below, ref, retire⟩ := entered
  subst start
  let c := Site.invoke m fid i acc ptr env item
  have within := bounded (Retained.measurements decoded fits).1 (Nat.zero_le j)
    (by rw [Nat.zero_add]; exact index) measured
  let ⟨w, steps, stable⟩ := oneBody reads contract page below ref index
    (Nat.lt_of_le_of_lt within enough) added measured
  let ⟨tb, exit, keep⟩ := retire w amount stable
  exact ⟨c.exit w a.handle t amount, _, steps,
    returnOne (a := a) (id := id) (parent := parent) (child := child) (env := env)
      (item := item) (ptr := ptr) (i := i) (acc := acc) (amount := amount) (t := t)
      (s := w) exit, keep⟩

end Removals
