-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCallerClient
import PageEventsProof
import PageHistoryProof
import PublicMapProof

namespace MVCC.TableCaller
open PublicMap TableBytes Update.Machine
open PageEvents (backend Consistent)

variable {f : File} {s : Store} {r : Root} {e : Edit}

theorem binding {v : Option Spec.View} {b : Option TreeFlow.Child} {n : Nat}
    (same : v.map Spec.View.root = b.map Prod.fst) (len : (Update.rows v).length = n) :
    TreeStorage.binding (root (Update.Plan.Trial.headerAt b n)) v := by
  rw [rows] at len
  cases v <;> cases b
  · exact trivial
  · cases same
  · cases same
  · exact ⟨congrArg number (Option.some.inj same).symm, BitVec.isLt _, len.symm⟩

theorem initialImage {base : Spec.Store} {a : Snapshot}
    (same : initial a = r) (cache : Consistent s ((backend base).read a.version))
    (ok : Update.Table.Ready (backend base) f.format a) :
    Image f s r ((backend base).read a.version) a.height a.tree := by
  refine ⟨?_, ok.valid, ok.count, cache.same ok.valid⟩
  rw [← same]
  apply binding _ rfl
  unfold Update.Table.Snapshot.root
  cases a.tree <;> rfl

theorem image (state : Legal f s r e) :
    Image f s r ((backend e.base).read e.before.version) e.before.height e.before.tree :=
  initialImage state.1 state.2.1 state.2.2.1

theorem released {base : Spec.Store} {held after : PageEvents.Version}
    {due : Option Memory.Removal}
    (run : Update.Table.Release (backend base) f.format held due after) :
    release f base held due = some after := by
  cases due with
  | none => exact congrArg some (Eq.symm run)
  | some r =>
    obtain ⟨_, page, present, updated⟩ := run
    rw [release, present]
    exact congrArg some (Eq.symm updated)

theorem encoded (old : Option Spec.Bytes) : (old.map decode).map encode = old := by
  cases old with
  | none => rfl
  | some v => simp only [Option.map_some, bytes]

-- Use ByRoot for a successful removal. This instantiates the local
-- finisher checks on the job returned by this exact primitive feed.
theorem supply {task : Update.Descent.Subcall} {q : Schedule}
    (slot : Update.Table.BySlot task false f.format Spec.compareBytes
      Direct.Calls.insertBytes Direct.Calls.deleteBytes (backend e.base) e.before
      (encode e.key) (e.value.map encode) q)
    (cut : Update.Table.ByRoot task false f.format Spec.compareBytes (Spec.byteSeparator none)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes (backend e.base) e.before
      e.supply (encode e.key) (e.value.map encode) q) :
    ∃ src, Feed f e q src ∧
      Update.Table.BySlot task false f.format Spec.compareBytes
        Direct.Calls.insertBytes Direct.Calls.deleteBytes (backend e.base) e.before
        (encode e.key) (e.value.map encode) q src := by
  cases value : e.value.map encode with
  | some raw =>
    rw [value] at slot
    exact ⟨none, .inl ⟨rfl, .inl (fun h => by rw [value] at h; cases h)⟩, slot⟩
  | none =>
    rw [value] at slot
    cases seen : Spec.lookup (encode e.key) (Update.rows e.before.tree) with
    | none => exact ⟨none, .inl ⟨rfl, .inr seen⟩, slot⟩
    | some raw =>
      cases tree : e.before.tree with
      | none => rw [tree] at seen; cases seen
      | some t =>
        rw [tree, rows] at seen
        change Spec.lookup (encode e.key) t.rows = some raw at seen
        have hit : Spec.lookup (encode e.key) t.rows ≠ none :=
          fun h => by cases seen.symm.trans h
        obtain ⟨j, w, g, actual, ready, root⟩ := cut t tree value hit
        rw [value] at root
        exact ⟨_, .inr ⟨t, j, w, g, tree, value, hit, actual, ready, rfl⟩, root⟩

theorem invoked (tables : Update.Table.Law) (state : Legal f s r e) :
    let db := backend e.base
    let k := encode e.key
    let v := e.value.map encode
    ∃ q, Direct.Primitive.Returns (Update.Table.respond false f.format Spec.compareBytes
      (Spec.byteSeparator none) db e.before e.supply k v) q ∧
      Publications.Complete q ∧ Terminal f e q ∧
      Update.Table.Result false f.format Spec.compareBytes db e.before k v q e.call e.out := by
  obtain ⟨_, _, ok, space, ⟨read, installed, localCalls⟩, done⟩ := state
  let db := backend e.base
  obtain ⟨q, generated, complete, _, task, bound, _, _, ⟨_, _, _, slot, cut⟩, _⟩ :=
    tables.2 f.layout _ db (PageEvents.contract _ _) e.before e.supply
      (encode e.key) (e.value.map encode) ok space
  obtain ⟨src, prepared, applyRun⟩ := supply (e := e) slot cut
  have frames : Frames f e q read := (generated _).mp localCalls
  have checked := frames task bound src prepared
  have log : e.log.Valid db := PageHistory.valid _ _ _
  obtain ⟨actual, writes, count, ret⟩ :=
    applyRun.2 _ e.call e.log e.visible read installed log checked e.fuel e.out done
  exact ⟨q, generated, complete,
    ⟨⟨read, installed, ret⟩, count, PageHistory.law.2 _ _ _ e.before.version e.held writes⟩,
    actual⟩

-- Both entry points use the same map, guard release and reader
-- results. Only their proofs of the invocation differ.
theorem completed (ordered : Ordered.Production) {q : Schedule}
    (generated : Direct.Primitive.Returns (Update.Table.respond false f.format Spec.compareBytes
      (Spec.byteSeparator none) (backend e.base) e.before e.supply
      (encode e.key) (e.value.map encode)) q)
    (complete : Publications.Complete q) (terminal : Terminal f e q)
    (actual : Update.Table.Result false f.format Spec.compareBytes (backend e.base) e.before
      (encode e.key) (e.value.map encode) q e.call e.out) :
    ∃ result, finish f e = some result ∧ Observed f e result ∧ Rebuilt f e result := by
  obtain ⟨direct, observed, b, n, due, field, _, _, owed, ⟨⟨after, dropped⟩, loan⟩,
    next⟩ := actual
  obtain ⟨pending, t, deferred, applied, directory, version, same, ready, count, exactRows,
      changed⟩ := next after dropped
  have client : Ordered.Law false f.format Spec.compareBytes :=
    ordered.2.2.2.2.2.2.2 f.layout
  obtain ⟨_, _, seen, matched, reads⟩ := client.edited _ _ _ _ _ _ _ _ _ changed
  let old := Spec.lookup (encode e.key) (Update.rows e.before.tree)
  let result : Completion := ⟨old.map decode, root (Update.Plan.Trial.headerAt b n), after⟩
  have canonical : result.old.map encode = old := encoded old
  refine ⟨result, ?_, ?_, ?_⟩
  · have last := released (f := f) dropped
    dsimp only [Update.Table.Invocation.serviceCall] at observed field owed last
    unfold finish Edit.held
    simp only [observed, field, owed, last, Option.bind_eq_bind, Option.bind_some]
    rfl
  · have back : initial t = result.table := by
      rw [initial, same, count]
    unfold Observed
    dsimp only
    rw [canonical]
    refine ⟨q, due, pending, t, generated, complete, terminal, direct, observed, owed,
      loan, deferred, applied, directory, version, ready, back, exactRows, seen, ?_, reads⟩
    rw [same, matched]
  · obtain ⟨level, tree, shape, size, fits, _, delta⟩ := changed
    refine ⟨level, tree, ?_, binding shape size, size.symm ▸ fits⟩
    rw [canonical]
    exact delta

theorem law (tables : Update.Table.Law) (ordered : Ordered.Production) : Law := by
  intro f s r e state
  obtain ⟨q, generated, complete, terminal, actual⟩ := invoked tables state
  exact ⟨image state, completed ordered generated complete terminal actual⟩

end MVCC.TableCaller
