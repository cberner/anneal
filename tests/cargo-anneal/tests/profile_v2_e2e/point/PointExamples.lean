-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PointSpec
import LookupClient
import Tree

namespace Point.Examples
open Spec

private noncomputable def config :=
  byteKeys ⟨64, none, none, fun _ _ => False⟩

private def row : Entry := ([2], [91])
private def one : View := ⟨⟨0, 0, 0⟩, [], [row]⟩
private def raw : Bytes :=
  [1, 0, 1, 0, 13, 0, 0, 0, 14, 0, 0, 0, 2, 91] ++ List.replicate 50 0

private theorem tree : WellFormedTree config (fun _ => some raw) 0 one :=
  ⟨rfl, List.cons_ne_nil _ _, by decide, List.pairwise_singleton _ _,
    (by exact (show 13 < 4294967296 by decide)),
    (by exact (show 14 < 4294967296 by decide)),
    0, ⟨by decide, by decide, by decide⟩, (by exact Nat.succ_pos 63),
    List.replicate 50 0, rfl, rfl, by exact (show 64 < 2 ^ 64 by decide)⟩

-- Drop every other handle, including a temporary clone. The client's
-- read still sees the original value at the exact encoded offset.
theorem surviving {p} (receipt : specs.property p) :
    ∃ g, Read ⟨0, 7⟩ false config compareBytes (fun _ => some raw)
      ⟨one.root, raw⟩ 1 [2] (fun _ => none) (.hit g) ∧
      ValueRead false g [91] ⟨1, g.source.image⟩ := by
  have law := receipt.2.2.2.2.2.2.2 config
  obtain ⟨_, find, image, loaded, _, query⟩ :=
    law.2.2 _ 0 one tree (by decide) ⟨0, 7⟩
  cases loaded
  obtain ⟨reply, run, correct, _, _, after⟩ :=
    query [2] (fun h => nomatch h) (fun _ => none)
  have found := ((find [2]).1 [91]).mpr List.mem_cons_self
  rw [found] at correct
  cases reply with
  | miss => cases correct
  | failed => cases correct
  | hit g =>
    obtain ⟨_, eq, _, read⟩ := correct
    cases eq
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, history⟩, _⟩ := after g rfl
    have sole := (history 0).2.2.2.2
    have still : Held g.source ⟨1, g.source.image⟩ :=
      .later (.later sole .retain (Nat.succ_pos _)) .drop (Nat.succ_pos _)
    exact ⟨g, run, read _ still⟩

theorem absent {p} (receipt : specs.property p) :
    Read ⟨0, 7⟩ false config compareBytes (fun _ => some raw)
      ⟨one.root, raw⟩ 1 [3] (fun _ => none) .miss := by
  let ⟨_, loaded, run⟩ := gap ⟨0, 7⟩ (receipt.2.2.2.2.2.2.2 config) tree
    (by decide) (q := [3]) (by intro h; cases h) (by
      intro v hv
      cases List.mem_singleton.mp hv)
  cases loaded
  exact run

theorem noReuse (r : Snapshot) (next : Bytes) :
    ¬Held r ⟨0, next⟩ :=
  by
    intro h
    cases h with
    | cloned step => cases step
    | later _ _ positive => exact Nat.lt_irrefl _ positive

theorem missized : ¬typed true [2] :=
  fun h => (by decide : (1 : Nat) ≠ 8) (h rfl)

end Point.Examples

namespace Point.Fork
open Spec
open Tree.Sample (page valid zeros cfg rootData)

noncomputable def formats (c : Config) :=
  byteKeys { c with keyWidth := none, valueWidth := none }

-- Client checks using the property in the receipt. The layout sample
-- supplies a 64-byte branch with child numbers 1 and 2 and separator [3].
-- Here both columns vary in width, including a zero-length value.
def first : Entry := ([2], [])
def second : Entry := ([5, 0], [91, 87])
def left : View := ⟨page 1, [], [first]⟩
def right : View := ⟨page 2, [], [second]⟩
def root : View := ⟨page 0, [page 1, page 2], [first, second]⟩

def pages : Store := fun p =>
  match p.index with
  | 0 => some (rootData ++ zeros 3)
  | 1 => some ([1, 0, 1, 0, 13, 0, 0, 0, 13, 0, 0, 0, 2] ++ zeros 51)
  | 2 => some ([1, 0, 1, 0, 14, 0, 0, 0, 16, 0, 0, 0, 5, 0, 91, 87] ++ zeros 48)
  | _ => none

theorem singleton {c : Config} (e : Entry) : ordered c [e] :=
  .cons (fun _ h => by cases h) .nil

theorem tree : WellFormedTree (formats cfg) pages 1 root := by
  have one : WellFormedTree (formats cfg) pages 0 left :=
    ⟨rfl, List.cons_ne_nil _ _, by decide, singleton _,
      (by change 13 < 4294967296; decide), (by change 13 < 4294967296; decide),
      0, valid _ (by decide), by decide, zeros 51, rfl, rfl, by decide⟩
  have two : WellFormedTree (formats cfg) pages 0 right :=
    ⟨rfl, List.cons_ne_nil _ _, by decide, singleton _,
      (by change 14 < 4294967296; decide), (by change 16 < 4294967296; decide),
      0, valid _ (by decide), by decide, zeros 48, rfl, rfl, by decide⟩
  refine ⟨[left, right], [[3]], rootData, ?_, .next ?_ ?_ (.last right),
    rfl, rfl, ?_, ?_⟩
  · exact ⟨List.cons_ne_nil _ _, by decide, rfl, (by change 61 < 4294967296; decide),
      ⟨valid 0 (by decide), by decide, zeros 3, rfl, rfl, by decide⟩,
      0, zeros 4, zeros 32, rfl, rfl, rfl⟩
  · intro e he
    cases List.eq_of_mem_singleton he
    exact .inr rfl
  · intro e he
    change e ∈ [second] at he
    cases List.eq_of_mem_singleton he
    rfl
  · exact (Tree.tree_laws _ _ _ _ Tree.Sample.good).2.2.1
  · intro v hv
    cases List.mem_cons.mp hv with
    | inl eq => rw [eq]; exact one
    | inr mem => rw [List.eq_of_mem_singleton mem]; exact two

private theorem tag {req fixed c cmp s q fault r owned es a}
    (walk : Descent req fixed c cmp s q fault r owned es a)
    (g : Guard) (hit : a = .hit g) : g.source.image.head? = some 1 := by
  induction walk with
  | miss => cases hit
  | failed => cases hit
  | hit fields _ _ _ _ => cases hit; exact fields.header.kind
  | child _ _ _ _ _ ih => exact ih hit

-- The guard for the second leaf remains usable after the descent
-- drops its page. Neither the lookup nor its nested callees receive
-- the expected answer. A miss on this input would violate uniqueness.
theorem descended {p} (receipt : specs.property p) :
    let snapshot : Snapshot := ⟨root.root, rootData ++ zeros 3⟩
    let query := Execution false (formats cfg) compareBytes pages
      (fun _ => none) (cached ⟨0, 7⟩ snapshot 2) [5, 0]
    (∃ g es, query (Reply.hit g).result ∧ PinHistory false g.source g true es ∧
      ValueRead false g [91, 87] ⟨1, g.source.image⟩) ∧ ¬query Reply.miss.result := by
  have law := receipt.2.2.2.2.2.2.2 cfg
  obtain ⟨_, find, image, loaded, _, lookup⟩ :=
    law.2.2 pages 1 root tree (by decide) ⟨0, 7⟩
  change some (rootData ++ zeros 3) = some image at loaded
  cases loaded
  obtain ⟨reply, _, correct, unique, exactGet, after⟩ :=
    lookup [5, 0] (by intro h; cases h) (fun _ => none)
  have found := ((find [5, 0]).1 [91, 87]).mpr
    (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [found] at correct
  cases reply with
  | failed => cases correct
  | miss => cases correct
  | hit g =>
    obtain ⟨v, eq, delivers⟩ := correct
    cases eq
    obtain ⟨⟨es, owned, _, walk, borrowed, history⟩, read⟩ := after g rfl
    have leaf := tag walk g rfl
    cases owned with
    | false =>
      rw [borrowed.mp rfl] at leaf
      cases leaf
    | true =>
      refine ⟨⟨g, es, (exactGet _).mpr rfl, history, read _ delivers 0⟩, ?_⟩
      intro miss
      cases (exactGet _).mp miss

theorem noWrongDrop (r : Snapshot) (before after : Backing) :
    ¬PinStep r (dropPage r) before after ∨ ¬PinStep r (clonePage r) before after := by
  cases Nat.lt_or_ge before.count after.count with
  | inl smaller =>
    left
    intro drop
    cases drop
    exact Nat.not_lt_of_ge (Nat.le_succ _) smaller
  | inr larger =>
    right
    intro clone
    cases clone
    exact Nat.not_le_of_lt (Nat.lt_succ_self _) larger

end Point.Fork
