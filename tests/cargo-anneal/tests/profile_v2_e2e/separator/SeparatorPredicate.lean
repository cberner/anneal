-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorLoans

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (equalByte)
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

namespace Invocation

abbrev tailAt (c : Invocation) (s : StateTb) (result : Bool) (pc : Nat) (a b : LocalSlot) :=
  c.k.atPc s 4 1 pc [flag result, live RedbPredicate.receiver, live c.arg, a, b, dead, dead]
    (c.tags .none .none .none .none)

abbrev exit (c : Invocation) (s : StateTb) (result : Bool) :=
  c.tailAt s result 4 dead dead

variable {s u v w : StateTb} {a b : Address} {x y : UInt8}

private theorem cleanup (c : Invocation) (result : Bool)
    (l : Pushed s u a) (r : Pushed u v b) (after : Stable v w)
    (clearL : miriProtectedTagsOnAlloc s.mem.nextAllocId w.tbState.frames = [])
    (clearR : miriProtectedTagsOnAlloc u.mem.nextAllocId w.tbState.frames = []) :
    ∃ z, Steps prog ((c.pair s.mem.nextAllocId u.mem.nextAllocId).done w result)
        (c.exit z result) ∧ Scope s z ∧ z.tbState.frames = w.tbState.frames := by
  let i := s.mem.nextAllocId
  let j := u.mem.nextAllocId
  let st := c.tailAt w result 2 (held i) (held j)
  have before : Stable w st := overlay _ _
  let ⟨mid, releaseR, first, frames⟩ :=
    r.pop (.keep (after.trans before).toPreserve) clearR
  let last := c.tailAt mid result 3 (held i) dead
  have atLeft : Stable mid last := overlay _ _
  let ⟨z, releaseL, next, done⟩ := l.pop (first.trans (.keep atLeft.toPreserve))
    (by rw [atLeft.frames, frames]; exact clearL)
  refine ⟨z, ?_, next, done.trans (atLeft.frames.trans frames)⟩
  have right : Steps prog st last :=
    storageDead (j := 4) rfl rfl rfl rfl rfl rfl rfl rfl releaseR
  have left : Steps prog last (c.exit z result) :=
    storageDead (j := 3) rfl rfl rfl rfl rfl rfl rfl rfl releaseL
  exact Steps.move rfl (Steps.move rfl (Steps.thenDo right left))

-- Reborrowing the two byte references and both fields only creates read
-- loans. Equality does not depend on whether the input slices overlap.
theorem compare (c : Invocation) (left : Field a s x) (right : Field b s y)
    (below : Below s.nextFrameId s.tbState.frames) (fresh : Fresh s.mem)
    (clear : ∀ id, s.mem.nextAllocId ≤ id →
      miriProtectedTagsOnAlloc id s.tbState.frames = []) :
    ∃ z, Steps prog (c.fields s a b) (c.exit z (equalByte x y)) ∧
      Scope s z ∧ z.tbState.frames = s.tbState.frames := by
  let ⟨u, p, first, l, f, lhs⟩ := c.pushLeft b left fresh
  let ⟨v, q, second, r, g, rhs⟩ := c.pushRight s.mem.nextAllocId p
    (right.grow l.grow) l.available
  have older : Below v.nextFrameId v.tbState.frames := by
    rw [g, f]
    exact fun t ht => Nat.lt_of_lt_of_le (below t ht) (Nat.le_trans l.next r.next)
  let ⟨w, step, keep⟩ := RedbPredicate.predicate (c.pair s.mem.nextAllocId u.mem.nextAllocId)
    (lhs.grow r.grow).arg rhs.arg older
  have frames := keep.frames.trans (g.trans f)
  have ids : u.mem.nextAllocId = s.mem.nextAllocId + 1 := congrArg MemoryState.nextAllocId l.mem
  let ⟨z, last, scope, done⟩ := c.cleanup (equalByte x y) l r keep
    (by rw [frames]; exact clear _ (Nat.le_refl _))
    (by rw [frames, ids]; exact clear _ (Nat.le_succ _))
  exact ⟨z, first.thenDo (second.thenDo (Steps.move step last)), scope, done.trans frames⟩

theorem run {c : Invocation} (input : c.Input s x y)
    (below : Below s.nextFrameId s.tbState.frames) (fresh : Fresh s.mem)
    (clear : ∀ id, s.mem.nextAllocId ≤ id →
      miriProtectedTagsOnAlloc id s.tbState.frames = []) :
    ∃ z, Steps prog (c.start s) (c.exit z (equalByte x y)) ∧
      Scope s z ∧ z.tbState.frames = s.tbState.frames := by
  let ⟨u, a, b, start, keep, left, right⟩ := project input
  let ⟨z, body, scope, done⟩ := c.compare left right ((Progress.stable keep).below below)
    (by rw [keep.mem]; exact fresh) (by rw [keep.mem, keep.frames]; exact clear)
  exact ⟨z, start.thenDo body, (Scope.keep keep.toPreserve).trans scope,
    done.trans keep.frames⟩

end Invocation

end Separator
