-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CascadeHeld

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {d : Directory} {s : Store} {p : Page} {node : Node} {r : Result}
  {a : Source} {right : Bool} {t : Tip} {h : Grant}

namespace Tip

abbrev Start (t : Tip) (d : Directory) (s : Store) :=
  LeafCall.Base t.a d s t.old

theorem Start.held (base : Start t d s) : Held d t.a.p := ⟨_, base.node⟩

theorem hit (yes : t.found = true) :
    t.old = t.l ++ t.kv :: t.r := by
  unfold old Rebuild.source x
  dsimp only
  rw [yes]
  rfl

theorem absent (no : t.found = false) :
    t.old = t.l ++ t.r := by
  unfold old Rebuild.source x
  dsimp only
  rw [no]
  rfl

theorem checks (law : LeafCall.Law) (base : Start t d s)
    (op : Open t d s) :
    LeafCall.Safe t.a t.old ∧ t.x.i ≤ LeafCall.n t.a ∧
    (t.found = true → t.x.i < LeafCall.n t.a) ∧
    (t.rebuild → t.x.Build t.a t.kv) ∧
    (t.ordinary → t.x.CanEdit t.a → LeafCall.Fast t.a d s t.x t.kv t.edit) := by
  unfold Start at base
  cases found : t.found with
  | true =>
    rw [hit found] at base
    obtain ⟨safe, pos, _, fast, slow⟩ :=
      law.2 t.a d s t.l t.r t.kv.1 t.kv.2 t.own t.right base
    refine ⟨(hit found).symm ▸ safe, Nat.le_of_lt pos, fun _ => pos, ?_, ?_⟩
    · intro h
      have no := h.2.1
      unfold x at no ⊢
      rw [found] at no ⊢
      exact (slow no).2 (h.2.2.1 found)
    · intro _
      unfold edit x
      rw [found]
      exact fast
  | false =>
    rw [absent found] at base
    obtain ⟨safe, pos, _, normal⟩ :=
      law.1 t.a d s t.l t.r t.own t.right base op.gap
    refine ⟨(absent found).symm ▸ safe, pos, ?_, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      have no := h.2.1
      have edge := h.2.2.2 found
      unfold x at no edge ⊢
      rw [found] at no edge ⊢
      rw [op.miss found]
      exact ((normal (h.1 found)).2 no).2 edge
    · intro h
      unfold edit x
      rw [found, op.miss found]
      exact (normal (h found)).1

private theorem inColumn {f : Entry → Bytes} {xs : List Entry} {e : Entry}
    (row : e ∈ xs) : f e ∈ xs.map f := by
  induction row with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

-- If both columns vary, a stored pair fits with the entire header
-- and at least the two first end slots. The old key need not have
-- the same byte length as the lookup key.
private theorem variablePair {c : Config} {xs : List Entry} {e : Entry}
    {p : Page} (live : leaf c s p xs) (row : e ∈ xs)
    (key : c.keyWidth = none) (value : c.valueWidth = none) :
    e.1.length + e.2.length ≤ storedLimit := by
  have stop := live.2.2.2.2.1
  rw [value] at stop
  have fits : keyStart c xs.length + (xs.map Prod.fst).flatten.length +
      (xs.map Prod.snd).flatten.length < 4294967296 := stop
  have n : 1 ≤ xs.length := List.length_pos_iff.mpr live.1
  have room : 12 ≤ keyStart c xs.length := by
    rw [keyStart, key, value]
    have four := Nat.mul_le_mul_left 4 n
    exact Nat.add_le_add (Nat.add_le_add_left four 4) four
  have k := (List.sublist_flatten_of_mem (inColumn
    (f := Prod.fst) row)).length_le
  have v := (List.sublist_flatten_of_mem (inColumn
    (f := Prod.snd) row)).length_le
  have bytes := Nat.le_trans (Nat.add_le_add (Nat.add_le_add room k) v)
    (Nat.le_of_lt_succ fits)
  rw [Nat.add_assoc] at bytes
  exact Nat.le_of_add_le_add_left
    (show 12 + (e.1.length + e.2.length) ≤ 12 + storedLimit from bytes)

private theorem retainedPair {c : Config} {xs ys : List Entry} {k q u v : Bytes}
    {p : Page} {db : Store} (old : leaf c s p xs)
    (fresh : leaf c db p ys) (input : Input c q v) (ok : Pairs xs)
    (before : (k, u) ∈ xs) (after : (k, v) ∈ ys) :
    k.length + v.length ≤ storedLimit := by
  cases key : c.keyWidth with
  | some w =>
    have ks := old.2.2.2.1
    rw [key] at ks
    have eq : k.length = w := ks _ (inColumn (f := Prod.fst) before)
    rw [eq, ← input.1 _ key]
    exact Nat.le_trans input.2.2.2 (by decide)
  | none =>
    cases value : c.valueWidth with
    | some w =>
      have vs := old.2.2.2.2.1
      rw [value] at vs
      have eq : u.length = w := vs _ (inColumn (f := Prod.snd) before)
      rw [input.2.1 _ value, ← eq]
      exact ok _ before
    | none => exact variablePair fresh after key value

theorem retains (base : Start t d s) (op : Open t d s)
    (fast : t.ordinary → t.x.CanEdit t.a →
      LeafCall.Fast t.a d s t.x t.kv t.edit) : t.Retains := by
  intro yes allow
  have ordinary : t.ordinary := by
    intro h
    rw [yes] at h
    cases h
  obtain ⟨db, _, present, _⟩ := (fast ordinary allow).1.2.2
  have old : leaf t.a.c s t.a.p t.old :=
    base.present _ (.leaf t.old) op.whereAt
  have pairs := op.pairs
  rw [hit yes] at old pairs
  let ys := t.l ++ (t.kv.1, t.a.v) :: t.r
  have out : expected t.edit = some (.leaf ys) := by
    rw [edit, yes]
    rfl
  have live : leaf t.a.c db t.a.p ys :=
    present _ (.leaf ys) ((here _ _ _).trans out)
  have before : t.kv ∈ t.l ++ t.kv :: t.r :=
    List.mem_append.mpr (.inr (.head _))
  have after : (t.kv.1, t.a.v) ∈ ys := List.mem_append.mpr (.inr (.head _))
  have bound := retainedPair old live op.input pairs before after
  refine ⟨?_, ?_⟩
  · intro e mem
    cases List.mem_append.mp mem with
    | inl left => exact pairs _ (List.mem_append.mpr (.inl left))
    | inr right =>
      cases List.mem_cons.mp right with
      | inl eq => rw [eq]; exact bound
      | inr rest => exact pairs _ (List.mem_append.mpr (.inr (.tail _ rest)))
  · intro len
    refine ⟨?_, op.input.2.1, len, bound⟩
    intro w same
    have ks := old.2.2.2.1
    rw [same] at ks
    exact ks _ (inColumn (f := Prod.fst) before)

theorem edited (d : Directory) (t : Tip) :
    Held (PageLog.advance d ⟨t.a.p, t.edit⟩) t.a.p := by
  unfold edit
  cases t.found
  · exact written _ _ rfl
  · exact written _ _ rfl

end Tip

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {r : Result}
  {a : Source} {right : Bool} {t : Tip} {g h : Grant} {k : Bytes}

namespace Tip

theorem fast (ok : LeafCall.Fast t.a d s t.x t.kv t.edit) :
    let out := Rebuild.result t.x t.a.p none
    Checked t.a d s out [⟨t.a.p, t.edit⟩] [t.a.p] ∧
    ∃ es, LeafCall.Call t.a t.right es out := by
  obtain ⟨run, _, _, call, _⟩ := ok
  exact ⟨⟨run, self _ _ _, single (edited _ _) rfl rfl⟩, _, call⟩

theorem copy (pages : PageLog.Law) (leaf : LeafCall.Law)
    (base : Start t d s) (yes : t.found = true) (no : ¬t.x.CanEdit t.a)
    (same : t.kv.2.length = t.a.v.length)
    (space : LeafCall.CopyStorage t.a d g.p g.buf) :
    let out := Rebuild.result t.x g.p none
    Checked t.a d s out [t.patch g.p, t.oldRetired] [t.a.p] ∧
    ∃ es, LeafCall.Call t.a t.right es out := by
  have old := Start.held base
  unfold Start at base
  rw [hit yes] at base
  unfold x at no
  rw [yes] at no
  have slow := (leaf.2 t.a d s t.l t.r t.kv.1 t.kv.2 t.own t.right base).2.2.2.2
  obtain ⟨call, run⟩ := (slow no).1 same g.p g.buf space
  have live := one (op := (t.patch g.p).op) old space.1.1 rfl
  have kept := old.stays (step := t.patch g.p) (old.ne space.1.1)
  refine ⟨⟨verified pages base.support base.free base.present ⟨run.1.1, kept, trivial⟩,
    live.1, single live.2 rfl rfl⟩, ?_⟩
  unfold x
  rw [yes]
  exact ⟨_, call⟩

theorem double (old : Held d t.a.p) (space : LeafCall.Alloc t.a d g.p g.buf)
    (new : LeafCall.FreshLeaf t.a d s g.p g.buf)
    (key : Key t.a.c k) (side : Bool) :
    Checked t.a d s (LeafCall.double t.a g.p k side)
      [singleton g.p g.buf t.a.k t.a.v] [t.a.p] := by
  let step := singleton g.p g.buf t.a.k t.a.v
  have keep := old.stays (step := step) (old.ne space.1)
  have out : Held (PageLog.advance d step) g.p := written d g.p rfl
  refine ⟨new.1, freshOnly space.1, ?_⟩
  cases side
  · exact both keep out key rfl rfl rfl
  · exact both out keep key rfl rfl rfl

theorem miss (leaf : LeafCall.Law) (base : Start t d s) (op : Open t d s)
    (no : t.found = false) (space : LeafCall.Alloc t.a d g.p g.buf)
    (key : Key t.a.c k) (side : Bool)
    (why : (LeafCall.large t.a ∧ side = decide (t.l.length = 0)) ∨
      (¬LeafCall.large t.a ∧ ¬t.x.CanEdit t.a ∧ t.x.Append t.a ∧ side = false)) :
    let out := LeafCall.double t.a g.p k side
    Checked t.a d s out [singleton g.p g.buf t.a.k t.a.v] [t.a.p] ∧
    out.old = t.x.prev ∧ ∃ es, LeafCall.Call t.a t.right es out := by
  have old := Start.held base
  unfold Start at base
  rw [absent no] at base
  obtain ⟨_, _, early, normal⟩ := leaf.1 t.a d s t.l t.r t.own t.right base op.gap
  have prev : t.x.prev = none := by
    unfold LeafCall.Slot.prev x
    dsimp only
    rw [no]
    rfl
  cases why with
  | inl h =>
    obtain ⟨_, _, start⟩ := early h.1
    obtain ⟨new, call⟩ := start g.p g.buf k space
    rw [h.2]
    exact ⟨double old space new key _, prev.symm, _, call⟩
  | inr h =>
    obtain ⟨small, slow, edge, eq⟩ := h
    unfold x at slow edge
    rw [no] at slow edge
    obtain ⟨_, _, _, start⟩ := ((normal small).2 slow).1 edge
    obtain ⟨new, call⟩ := start g.p g.buf k space
    rw [eq]
    exact ⟨double old space new key _, prev.symm, _, call⟩

end Tip

end TreeFlow.Cascade
