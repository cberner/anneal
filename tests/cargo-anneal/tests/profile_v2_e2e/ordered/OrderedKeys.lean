-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedLaws
import UpdateVerify
import DispositionProofs

namespace Ordered
open Spec

variable {c : Config} {cmp : Compare} {K : Type} {e : Encoding K}

-- In this projection a call receives the serialized key. The codec
-- obligation for the caller is separate from the eight-byte ABI.
private theorem encoded (k : Bytes) : Point.typed false k :=
  fun h => nomatch h

private theorem legal (valid : Faithful c e) (x : Endpoint K) :
    Scan.Legal c (e.bound x) := by
  cases x with
  | unbounded => exact True.intro
  | included k | excluded k => exact valid.size k

private theorem start (valid : Faithful c e) (x : K) (a : Endpoint K) :
    matchesLower c (e.bytes x) (e.bound a) ↔ e.fromKey x a := by
  cases a with
  | unbounded => exact Iff.rfl
  | excluded k => exact valid.order k x
  | included k =>
    exact or_congr ⟨valid.unique k x, congrArg e.bytes⟩ (valid.order k x)

private theorem stop (valid : Faithful c e) (x : K) (b : Endpoint K) :
    matchesUpper c (e.bytes x) (e.bound b) ↔ e.toKey x b := by
  cases b with
  | unbounded => exact Iff.rfl
  | excluded k => exact valid.order x k
  | included k =>
    exact or_congr ⟨valid.unique x k, congrArg e.bytes⟩ (valid.order x k)

-- Prove membership by induction to avoid a dependency on Quot.sound.
private theorem mapped {α β : Type} {f : α → β} {xs : List α} {y : β} :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil =>
    constructor
    · intro mem
      cases mem
    · intro found
      obtain ⟨_, mem, _⟩ := found
      cases mem
  | cons a xs ih =>
    rw [List.map_cons, List.mem_cons, ih]
    constructor
    · intro found
      cases found with
      | inl same => exact ⟨a, .head _, same.symm⟩
      | inr tail =>
        obtain ⟨x, mem, eq⟩ := tail
        exact ⟨x, .tail _ mem, eq⟩
    · intro found
      obtain ⟨x, mem, eq⟩ := found
      cases mem with
      | head => exact .inl eq.symm
      | tail _ mem => exact .inr ⟨_, mem, eq⟩

-- Recover typed rows in the original list order. Each cons step
-- takes a preimage of the head and reflects its ordering against
-- every element of the tail. No decidable equality on K is needed.
private theorem rowsOf (valid : Faithful c e) (xs : List Entry)
    (sorted : ordered c xs)
    (domain : ∀ k v, (k, v) ∈ xs → ∃ x, e.bytes x = k) :
    ∃ ys : List (K × Bytes), ys.Pairwise (fun p q => e.lt p.1 q.1) ∧
      ys.map e.entry = xs := by
  induction xs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons p xs ih =>
    obtain ⟨k, v⟩ := p
    obtain ⟨x, rfl⟩ := domain k v (.head _)
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ys, order, rfl⟩ :=
      ih tail (fun y w mem => domain y w (.tail _ mem))
    refine ⟨(x, v) :: ys, .cons ?_ order, rfl⟩
    intro q mem
    exact (valid.order x q.1).mp (lt (e.entry q) (mapped.mpr ⟨q, mem, rfl⟩))

private theorem member (valid : Faithful c e) (ys : List (K × Bytes)) (x : K)
    (v : Bytes) : (x, v) ∈ ys ↔ (e.bytes x, v) ∈ ys.map e.entry := by
  constructor
  · exact fun mem => mapped.mpr ⟨(x, v), mem, rfl⟩
  · intro found
    obtain ⟨⟨y, w⟩, mem, same⟩ := mapped.mp found
    obtain ⟨key, rfl⟩ := Prod.mk.inj same
    cases valid.unique y x key
    exact mem

private theorem bounds (valid : Faithful c e) {s t}
    (read : Reads false c cmp s t (Update.rows t)) (a b : Endpoint K) :
    Bounds e c cmp s t a b := by
  obtain ⟨sorted, back, entries, run⟩ :=
    read.range _ _ (legal valid a) (legal valid b)
  have exactHit := fun x v => (entries (e.bytes x) v).trans
    (and_congr Iff.rfl (and_congr (start valid x a) (stop valid x b)))
  refine ⟨run, exactHit, ?_⟩
  intro domain
  obtain ⟨ys, order, image⟩ :=
    rowsOf valid _ sorted (fun k v found => domain k v ((entries k v).mp found).1)
  refine ⟨ys, order, image, ?_, ?_⟩
  · rw [List.map_reverse, image, back]
  · intro x v
    rw [member valid, image]
    exact exactHit x v

private theorem client (law : Law false c cmp) (valid : Faithful c e) :
    Client e c cmp := by
  constructor
  · intro s h t tree short k
    exact (law.initial s h t tree short).get _ (encoded (e.bytes k))
  · intro s h t tree short a b
    have both := bounds valid (law.initial s h t tree short)
      (.included a) (.excluded b)
    refine ⟨both.1, both.2.1, ?_⟩
    intro domain k v
    obtain ⟨ys, _, image, _, hits⟩ := both.2.2 domain
    change (k, v) ∈ forward cmp (lower (e.bound (.included a)))
      (upper (e.bound (.excluded b))) (Update.rows t) ↔ _
    rw [← image, mapped]
    constructor
    · intro found
      obtain ⟨⟨x, w⟩, mem, same⟩ := found
      obtain ⟨key, rfl⟩ := Prod.mk.inj same
      exact ⟨x, key, (hits x w).mp mem⟩
    · intro hit
      obtain ⟨x, rfl, allowed⟩ := hit
      exact ⟨(x, v), (hits x v).mpr allowed, rfl⟩
  · intro s h t k new old db after n out
    obtain ⟨level, root, name, size, bound, _, change⟩ := out
    rw [← size] at bound
    have reads := law.initial db level root change.valid bound
    have count := reads.len
    rw [size] at count
    have hit := reads.get _ (encoded (e.bytes k))
    rw [change.current] at hit
    refine ⟨change.old.symm, root, name, count, hit, ?_, ?_⟩
    · intro domain key value found
      by_cases same : key = e.bytes k
      · exact ⟨k, same.symm⟩
      · rw [change.others key same] at found
        exact domain key value found
    intro x ne
    have other := reads.get _ (encoded (e.bytes x))
    rw [change.others _ (fun same => ne (valid.unique x k same))] at other
    exact other
  · intro s plan h t mem moved short
    constructor
    · unfold Represents
      rw [Update.singleton, Update.singleton]
      exact fun before => before
    intro k
    have reads := law.moved s plan h t mem moved short
    unfold atKey
    rw [Update.singleton]
    exact reads.get _ (encoded (e.bytes k))

  · intro s h t tree short a b
    exact bounds valid (law.initial s h t tree short) a b

theorem applies {fixed pick ins del} (reads : Law fixed c cmp)
    (runs : Update.Executes fixed c cmp pick ins del) :
    Applied fixed c cmp pick ins del :=
  runs _ (fun _ _ _ _ _ _ _ _ _ out => ⟨out, reads.edited _ _ _ _ _ _ _ _ _ out⟩)

theorem native (proof : Production) (runs : Update.Native) : Native :=
  ⟨fun c => applies (proof.2.2.2.2.2.2.1 c) (runs.1 c),
   fun c => applies (proof.2.2.2.2.2.2.2 c) (runs.2 c)⟩

-- Reuse the same verified page operations as the two concrete
-- controllers. No successful-update property is assumed of a new key
-- implementation. Its observable calls must have the given bodies,
-- a lawful order, a common encoded width and a valid separator.
theorem general (direct : Direct.Production) : General := by
  intro c cmp order widths
  have point : Point.Lookup false c cmp :=
    Point.projected (fun h => nomatch h) order widths
  have reads := law point (Scan.family false order widths)
  refine ⟨reads, fun _ _ => client reads, ?_⟩
  intro pick separates ins del insertCode deleteCode
  have pages := direct.1.1.1.2.2.2.2.1
  have preserve := (direct.1.1.2.2.1 c cmp order pick separates).1
  have pack := TreeFlow.Rebuild.packed pages PageLog.leafPlan BuilderSplit.leaf
  have repair := TreeFlow.Repair.law pages (PageLog.deleteWith pages) pack
    (TreeFlow.Lift.pack pages PageLog.branchPlan BuilderSplit.branch)
  have insert := Direct.insertBytes insertCode pages widths preserve
  have remove := Direct.deleteKey deleteCode pages repair preserve
  have change := Update.projected (fixed := false) pages (TreeFlow.LeafCall.law pages)
    (TreeFlow.Rebuild.law pages pack) (fun h => nomatch h) order widths insert remove
  have runs := Update.executes (fixed := false) (fun h => nomatch h) order pages
    ⟨insertCode, deleteCode, preserve⟩ change
    (Direct.inserted true pages insert) (Direct.deleted true pages remove)
  exact ⟨change, applies reads runs⟩

end Ordered
