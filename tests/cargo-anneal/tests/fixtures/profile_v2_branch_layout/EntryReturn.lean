-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderSlices

namespace EntryReturn
open SharedHeap Trusted.MirAst Trusted.MirSemantics ReaderContext ReadMir
open Anneal.MirWp SharedFrame SharedGet TbTrace PageInput

-- EntryAccessor::new returns the two fields directly. LeafAccessor::entry
-- puts that struct in the sole field of the active Some variant.
abbrev pair (k0 k1 v0 v1 : Nat) :=
  Val.tuple [slice k0 k1, slice v0 v1]

abbrev someEntry (k0 k1 v0 v1 : Nat) :=
  Val.adtVal 1 (.tuple [pair k0 k1 v0 v1])

variable {s : StateTb} {d : Data} {x y : Loans} {k0 k1 v0 v1 t u : Nat}

theorem pageSlice {l r : Nat} (h : Ready d s)
    (order : l ≤ r) (bound : r ≤ d.page.length) :
    refValidInMemTb s.mem .shared (.slice byte) (slice l r) {} none [] =
      .ok () ∧
    (UInt64.ofNat l).toNat + (UInt64.ofNat (r - l)).toNat * 1 ≤
      d.page.length := by
  have room : l + (r - l) ≤ d.page.length := by
    rw [Nat.add_sub_of_le order]
    exact bound
  let ⟨_, fit, good⟩ := SharedTry.pageSlice (ReaderSlices.page h) h.small room
  exact ⟨good, fit⟩

theorem pairValid (h : Ready d s)
    (a : k0 ≤ k1) (b : k1 ≤ d.page.length)
    (c : v0 ≤ v1) (e : v1 ≤ d.page.length) :
    refsValidInMemTb s.mem ty_25 (pair k0 k1 v0 v1) {} none [] [] =
      .ok () := by
  change refsValidInMemTbStructFields [] [] s.mem _ 0
    [slice k0 k1, slice v0 v1] [refBytes, refBytes] = _
  simp only [refsValidInMemTbStructFields, lookupStructFieldFacts,
    refsValidInMemTbCore, (pageSlice h a b).1, (pageSlice h c e).1]

theorem someValid (h : Ready d s)
    (a : k0 ≤ k1) (b : k1 ≤ d.page.length)
    (c : v0 ≤ v1) (e : v1 ≤ d.page.length) :
    refsValidInMemTb s.mem ty_28 (someEntry k0 k1 v0 v1) {} none [] [] =
      .ok () := by
  change (match refsValidInMemTb s.mem ty_25 (pair k0 k1 v0 v1) {} none [] []
      with
    | .error k => Except.error k
    | .ok () => .ok ()) = _
  rw [pairValid h a b c e]

theorem pairRefs (h : Ready d s)
    (a : k0 ≤ k1) (b : k1 ≤ d.page.length)
    (c : v0 ≤ v1) (e : v1 ≤ d.page.length) :
    entryRefsValidTb {} s.mem 0 [ty_25] [pair k0 k1 v0 v1] [] = true := by
  simp only [entryRefsValidTb, tbRefsValidList, lookupLocalFacts,
    lookupPointeeSize, pairValid h a b c e]
  rfl

theorem pairSpans (m : MemoryState) :
    spansPairwiseDisjoint
      (tbEntryValueSpans {} m 0 [ty_25] [pair k0 k1 v0 v1] []) = true := rfl

theorem pairOwned (m : MemoryState) :
    tbReturnOwnedTreeOk [] m ty_25 (pair k0 k1 v0 v1) = true := rfl

private theorem pairStep {st mid out : StateTb} {t' u' : Nat}
    (key : tbReborrowValCore [] [] none .default_ false (slice k0 k1) st
      refBytes (tag t) {} none = .ok (mid, tag t'))
    (value : tbReborrowValCore [] [] none .default_ false (slice v0 v1) mid
      refBytes (tag u) {} none = .ok (out, tag u')) :
    tbReborrowVal st none .default_ false ty_25 (pair k0 k1 v0 v1)
      (.seq [tag t, tag u]) {} none [] [] =
        .ok (out, .seq [tag t', tag u']) := by
  change (match tbReborrowStructFields [] [] none .default_ false _ 0
      [slice k0 k1, slice v0 v1] st [refBytes, refBytes] [tag t, tag u] with
    | .error k => Except.error k
    | .ok (s2, ts) => .ok (s2, TbTagVal.seq ts)) = _
  simp only [tbReborrowStructFields, lookupStructFieldFacts, List.headD,
    List.tail, key, value]

-- Both slices borrow from allocation 1 and may overlap. Reborrowing the
-- key preserves the value's source tag. The second reborrow in turn keeps
-- the new key tag live, so the caller can use both fields.
theorem pairReborrow {st : StateTb} (h : Ready d s) (mem : st.mem = s.mem)
    (valid : Valid s.mem x) (key : x.known 1 t) (value : x.known 1 u)
    (a : k0 ≤ k1) (b : k1 ≤ d.page.length)
    (c : v0 ≤ v1) (e : v1 ≤ d.page.length) :
    ∃ z t' u',
      tbReborrowVal (x.apply st) none .default_ false ty_25 (pair k0 k1 v0 v1)
        (.seq [tag t, tag u]) {} none [] [] =
          .ok (z.apply st, .seq [tag t', tag u']) ∧
      Valid s.mem z ∧ Extends x z ∧ z.known 1 t' ∧ z.known 1 u' := by
  have found : Found st.mem 1 d.page.length := mem.symm ▸ h.found
  let ⟨y, first, ok, afterKey, k⟩ :=
    SharedUse.borrow (p := SharedTry.pagePtr k0) SharedRules.shared
      (mem.symm ▸ valid) found key rfl (pageSlice h a b).2
  let ⟨z, second, done, afterValue, v⟩ :=
    SharedUse.borrow (p := SharedTry.pagePtr v0) SharedRules.shared
      ok found (afterKey.keep _ _ value) rfl (pageSlice h c e).2
  exact ⟨z, x.next, y.next, pairStep first second,
    mem ▸ done, afterKey.trans afterValue, afterValue.keep _ _ k, v⟩

theorem someReborrow {st out : StateTb} {t' u' : Nat}
    (step : tbReborrowVal st none .default_ false ty_25 (pair k0 k1 v0 v1)
      (.seq [tag t, tag u]) {} none [] [] = .ok (out, .seq [tag t', tag u'])) :
    tbReborrowVal st none .default_ false ty_28 (someEntry k0 k1 v0 v1)
      (.some (.seq [.seq [tag t, tag u]])) {} none [] [] =
        .ok (out, .some (.seq [.seq [tag t', tag u']])) := by
  change tbReborrowValCore [] [] none .default_ false (pair k0 k1 v0 v1)
    st ty_25 (.seq [tag t, tag u]) {} none = _ at step
  change (match (match tbReborrowStructFields [] [] none .default_ false _ 0
      [pair k0 k1 v0 v1] st [ty_25] [.seq [tag t, tag u]] with
    | .error k => Except.error k
    | .ok (s1, ts) => .ok (s1, TbTagVal.seq ts)) with
    | .error k => Except.error k
    | .ok (s1, tv) => .ok (s1, TbTagVal.some tv)) = _
  simp only [tbReborrowStructFields, lookupStructFieldFacts, List.headD,
    step]

theorem top (h : Ready d s)
    (cm : s.callerMem = (Count.receiver d.page d.bs).callerMem)
    (valid : Valid s.mem x) (active : Active x y 2)
    (key : y.known 1 t) (value : y.known 1 u)
    (a : k0 ≤ k1) (b : k1 ≤ d.page.length)
    (c : v0 ≤ v1) (e : v1 ≤ d.page.length) :
    Resume (entryProgForBody program 5) tbProgramMeta
      (fun o => o = .returned ⟨someEntry k0 k1 v0 v1, s.callerMem⟩)
      s {id := x.frame} y 5 body_5 (someEntry k0 k1 v0 v1)
      (.some (.seq [.seq [tag t, tag u]])) := by
  have refs : entryRefsValidTb {} s.mem 0 [ty_28] [someEntry k0 k1 v0 v1]
      [] = true := by
    simp only [entryRefsValidTb, tbRefsValidList, lookupLocalFacts,
      lookupPointeeSize, someValid h a b c e]
    rfl
  have caller : validCallerMemory s.callerMem = true := by
    rw [cm]
    exact h.entry.1
  have same : s.mem = entryMemoryWithCaller s.callerMem := by
    rw [cm]
    exact h.mem
  have rodata : hasEscapingRodataPtr s.callerMem s.mem ty_28
      (someEntry k0 k1 v0 v1) = false := by
    rw [cm]
    rfl
  have stay : refsStayInCallerMem s.callerMem ty_28
      (someEntry k0 k1 v0 v1) = true := by
    rw [cm]
    rfl
  refine SharedFinish.deliver (ty := ty_28) valid h.read.key.found active
    rfl rfl rfl rfl caller same rodata stay refs rfl rfl ?_
  intro w ok keep st mem
  let ⟨out, t', u', step, _⟩ :=
    pairReborrow h mem ok (keep _ _ key) (keep _ _ value) a b c e
  exact ⟨_, _, someReborrow step⟩

end EntryReturn
