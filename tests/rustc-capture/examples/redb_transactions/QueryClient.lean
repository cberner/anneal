-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Queries
import WriterClient
import PagesProof
import Anneal.Redb.Search
import Anneal.Redb.Range
import Anneal.Redb.Relocation

namespace MVCC.Isolation.Maps
open Anneal.Redb

def index (r : Root) := r.map TreeRoot.page

def link (fmt : Layout) : Links :=
  fun _ _ bytes _ q => ∃ ps ks, decodePage fmt bytes = some (.branch ps ks) ∧ q ∈ ps

-- M3 supplies the typed lookup in the directory (#141) and the
-- interpretation of links for the fixed table. Both read through the
-- *given* root. The frame premise concerns only directory lookups.
-- Below we prove the separate frame law for all rows of the table.
structure Directory (cfg : Reclaim.Config) (fmt : Layout) where
  role : Role
  resolve : MVCC.Store → Root → Option Root
  other : MVCC.Store → Root → Kind → Prop
  empty : ∀ s, resolve s none = none
  stable : ∀ s t r, Frame cfg.links (seed r) s t → resolve t r = resolve s r
  root : ∀ s r p, seed ((resolve s r).getD none) p → Visit cfg.links s (seed r) role p
  child : ∀ s r p bytes q,
    Reach (link fmt) s (seed ((resolve s r).getD none)) p → s p = some bytes →
    link fmt 0 p bytes 0 q → cfg.links role p bytes role q

def bound : Isolation.Bound → Anneal.Redb.Bound
  | .unbounded => .unbounded
  | .included k => .included k
  | .excluded k => .excluded k

variable {cfg : Reclaim.Config} {fmt : Layout}

-- Edits use an empty map when creating a table. A successful read
-- additionally requires a typed lookup in the saved directory.
def Directory.table (dir : Directory cfg fmt) (s : MVCC.Store) (r : Root) :=
  (dir.resolve s r).getD none

def tree (dir : Directory cfg fmt) {ord : KeyOrder}
    (s : MVCC.Store) (r : Root) (m : Contents ord) :=
  ValidTree fmt ord s (index (dir.table s r)) m.entries

def traverse (fmt : Layout) (ord : KeyOrder)
    (s : MVCC.Store) (r : Root) (q : Query) (fuel : Nat) : Option Answer :=
  let p := index r
  match q with
  | .point k => (get fmt ord s p k fuel).map Answer.point
  | .scan l h b =>
    (rangeScan fmt ord s p (bound l) (bound h) b fuel).map Answer.rows

-- #172 supplies the renamed root and the byte/child specification of
-- each moved page. Distinct targets are needed only for *this* tree.
-- A partial rename acts as the identity on all unchanged pages.
def moved (fmt : Layout) (ord : KeyOrder)
    (s : MVCC.Store) (r : Root) (t : MVCC.Store) (u : Root) :=
  ∃ rename, index u = (index r).map rename ∧
    ∀ p h pages xs, index r = some p →
      Row fmt (decodePage fmt) ord s h [p] [] pages xs →
      (∀ x y, x ∈ pages → y ∈ pages → rename x = rename y → x = y) ∧
        Relocated fmt s t rename pages

-- These are the outstanding single-revision adapters. A successful
-- production query must implement traverse (#169, #170), including
-- the bounds, direction and iterator position. #171 supplies Update
-- and the new tree at the live table root before staging. This
-- interface uses the bundled M3 laws directly. It does not assume
-- that captures made at a different redb revision are interchangeable.
def api (dir : Directory cfg fmt) (ord : KeyOrder) : Api (Contents ord) where
  config := cfg
  table := Writers.contentsTable ord
  scan := fun m l h b => range m (bound l) (bound h) b
  resolve := dir.resolve
  other := dir.other
  tableTree := fun s r m => ValidTree fmt ord s (index r) m.entries
  tableLinks := link fmt
  query := traverse fmt ord
  update := fun _ _ m k v old t u n => Update m n k v old ∧
    ValidTree fmt ord t (index u) n.entries
  relocate := moved fmt ord

variable {ord : KeyOrder} {s t : MVCC.Store} {r : Root} {m : Contents ord}
  {dir : Directory cfg fmt}

theorem directory (dir : Directory cfg fmt) {p : Nat}
    (h : Reach (link fmt) s (seed (dir.table s r)) p) :
    Reach cfg.links s (seed r) p := by
  rcases h with ⟨_, path⟩
  refine ⟨dir.role, ?_⟩
  induction path with
  | root entry => exact dir.root s r _ entry
  | child parent read edge ih =>
    exact .child ih read (dir.child _ _ _ _ _ ⟨_, parent⟩ read edge)

theorem reached {h ps ks pages xs}
    (row : Row fmt (decodePage fmt) ord s h ps ks pages xs)
    (roots : ∀ p, p ∈ ps → Reach (link fmt) s (seed r) p) :
    ∀ p, p ∈ pages → Reach (link fmt) s (seed r) p := by
  induction row with
  | leaf => exact roots
  | join _ _ _ left right =>
    intro p mem
    cases List.mem_append.mp mem with
    | inl m =>
      exact left (fun q h => roots q (List.mem_cons.mpr
        (.inl ((List.mem_cons.mp h).resolve_right List.not_mem_nil)))) p m
    | inr m => exact right (fun q h => roots q (.tail _ h)) p m
  | branch read decode _ _ ih =>
    have parent := roots _ (.head _)
    intro p mem
    cases mem with
    | head => exact parent
    | tail _ rest =>
      let ⟨_, visit⟩ := parent
      exact ih (fun q h => ⟨0, .child visit read ⟨_, _, decode, h⟩⟩) p rest

theorem framedTable (h : ValidTree fmt ord s (index r) m.entries)
    (f : Frame (link fmt) (seed r) s t) : ValidTree fmt ord t (index r) m.entries := by
  cases e : r with
  | none => rw [e] at h; exact h
  | some p =>
    rw [e] at h
    let ⟨n, pages, unique, row⟩ := h
    have start : Reach (link fmt) s (seed r) p.page :=
      .root ⟨p, e, rfl⟩
    have all := reached row (r := r) (by
      intro q mem
      rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
      exact start)
    exact ⟨n, pages, unique, row.frame (fun q mem => f q (all q mem))⟩

theorem framed (h : tree dir s r m) (f : Frame cfg.links (seed r) s t) :
    tree dir t r m := by
  unfold tree
  have kept : dir.table t r = dir.table s r :=
    congrArg (fun result => result.getD none) (dir.stable s t r f)
  rw [kept]
  exact framedTable h (fun q mem => f q (directory dir mem))

theorem distinct {ps : List PageNo} {rename : Nat → Nat} (unique : UniquePages ps)
    (inj : ∀ x y, x ∈ ps → y ∈ ps → rename x = rename y → x = y) :
    UniquePages (ps.map rename) := by
  induction unique with
  | nil => exact .nil
  | @cons p ps new _ ih =>
    refine .cons ?_ (ih (fun x y a b => inj x y (.tail _ a) (.tail _ b)))
    intro h
    let ⟨q, mem, eq⟩ := List.mem_map.mp h
    have same := inj q p (.tail _ mem) (.head _) eq
    exact new (same ▸ mem)

theorem relocated {u : Root} (h : ValidTree fmt ord s (index r) m.entries)
    (motion : moved fmt ord s r t u) : ValidTree fmt ord t (index u) m.entries := by
  let ⟨rename, target, change⟩ := motion
  rw [target]
  cases e : index r with
  | none => rw [e] at h; exact h
  | some p =>
    rw [e] at h
    let ⟨n, pages, unique, row⟩ := h
    let ⟨inj, bytes⟩ := change _ _ _ _ e row
    exact ⟨n, pages.map rename, distinct unique inj, row.relocate bytes⟩

theorem queried (h : ValidTree fmt ord s (index r) m.entries) (q : Query) :
    (api dir ord).traverse s r q ((api dir ord).expected m q) := by
  cases q with
  | point k =>
    let ⟨n, seek⟩ := get_correct h
    exact ⟨n, fun fuel ok => congrArg (Option.map Answer.point) (seek k fuel ok)⟩
  | scan l u b =>
    let ⟨n, scan⟩ := rangeScan_correct h
    exact ⟨n, fun fuel ok =>
      congrArg (Option.map Answer.rows) (scan (bound l) (bound u) b fuel ok)⟩

theorem observed (h : tree dir s r m) (present : (dir.resolve s r).isSome = true)
    (q : Query) :
    (api dir ord).read s r q ((api dir ord).expected m q) :=
  ⟨present, queried (m := m) (r := dir.table s r) h q⟩

theorem laws (dir : Directory cfg fmt) (ord : KeyOrder) : Laws (api dir ord) :=
  ⟨dir.empty, dir.stable, fun _ _ _ _ => framed,
    fun _ _ _ _ => framedTable, fun _ r m => queried (m := m) (r := r),
    fun _ _ _ _ _ _ _ _ _ _ ok => ⟨ok.2, ok.1⟩,
    fun _ _ _ _ _ => relocated⟩

end MVCC.Isolation.Maps
