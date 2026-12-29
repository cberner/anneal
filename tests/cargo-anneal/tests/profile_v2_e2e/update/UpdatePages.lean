-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateReplace
import TreeExample

namespace Direct.Example.Pages
open Spec TreeFlow TreeEdit PageLog
open Tree.Sample (page zeros)
open Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

-- Four entries in two leaves under one separator. Choose the widths
-- so that each row, including any offsets, occupies sixteen bytes.
-- One remaining row is just below the one-third repair threshold.
noncomputable def config (w : Bool) := if w then words cfg else bc
noncomputable def cmp (w : Bool) := if w then compareWords else compareBytes
def pick (w : Bool) : Separator := if w then fun a _ => a else byteSeparator none
def key (w : Bool) := little (if w then 8 else 1)
def row (w : Bool) (n : Nat) : Entry :=
  (key w n, little (if w then 8 else 7) (n + 10))

def leafAt (w : Bool) (i n : Nat) : View :=
  ⟨page i, [], [row w n, row w (n + 1)]⟩

def left (w : Bool) := leafAt w 1 1
def right (w : Bool) := leafAt w 2 3
def root (w : Bool) : View :=
  ⟨page 0, [page 1, page 2], (left w).rows ++ (right w).rows⟩

-- Reuse the page numbers and their disjointness proof from the tree
-- example. Replace all three nodes, including their encoded contents.
def table (w : Bool) (p : Page) : Option Node :=
  (TreeEdit.Example.directory p).map fun _ =>
    match p.index with
    | 0 => .branch [page 1, page 2] [key w 2]
    | 1 => .leaf (left w).rows
    | _ => .leaf (right w).rows

noncomputable def block (w : Bool) (t : View) :=
  Spec.image (config w) 0 t.rows ++ zeros 28

def head (w : Bool) : Bytes :=
  [2, 0, 1, 0] ++ zeros 36 ++ (page 1).encode ++ (page 2).encode ++
    (if w then [] else little 4 61) ++ key w 2

def pad (w : Bool) := zeros (if w then 0 else 3)
noncomputable def db (w : Bool) : Store := fun p =>
  match p.index with
  | 0 => some (head w ++ pad w)
  | 1 => some (block w (left w))
  | 2 => some (block w (right w))
  | _ => none

theorem strict (w : Bool) {i j : Nat} (lt : i < j) (bound : j < 256) :
    (config w).lt (key w i) (key w j) := by
  have le : i < 256 := Nat.lt_trans lt bound
  have step : (BitVec.ofNat 8 i).toNat < (BitVec.ofNat 8 j).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt le, Nat.mod_eq_of_lt bound]
    exact lt
  cases w
  · change compareBytes [BitVec.ofNat 8 i] [BitVec.ofNat 8 j] = .less
    unfold compareBytes
    simp only [List.map_cons, List.map_nil]
    rw [byteListCmp, byteCmp]
    have less : (UInt8.ofBitVec (BitVec.ofNat 8 i)).toNat <
        (UInt8.ofBitVec (BitVec.ofNat 8 j)).toNat := step
    rw [nat_blt_true less]
    rfl
  · change rank (BitVec.ofNat 8 i :: little 7 (i / 256)) <
      rank (BitVec.ofNat 8 j :: little 7 (j / 256))
    rw [Nat.div_eq_of_lt le, Nat.div_eq_of_lt bound, rank, rank]
    exact Nat.add_lt_add_right step _

private theorem leafData (w : Bool) (t : View) (n : Nat) (small : n + 1 < 256)
    (eq : t.rows = [row w n, row w (n + 1)]) (live : t.root.valid)
    (zero : t.root.order = 0)
    (atPage : db w t.root = some (block w t)) :
    leaf (config w) (db w) t.root t.rows := by
  have order : ordered (config w) t.rows := by
    rw [eq]
    refine .cons ?_ (.cons (fun _ h => by cases h) .nil)
    intro item mem
    cases List.eq_of_mem_singleton mem
    exact strict w (Nat.lt_succ_self n) small
  unfold block at atPage
  rw [eq] at atPage order ⊢
  refine ⟨(fun h => by cases h), (by change 2 < 65536; decide), order,
    ?_, ?_, 0, live, ?_, zeros 28, atPage, ?_, ?_⟩
  · cases w
    · exact (show 22 < 4294967296 by decide)
    · intro x mem
      cases mem with
      | head => rfl
      | tail _ h => cases List.eq_of_mem_singleton h; rfl
  · cases w
    · exact (show 36 < 4294967296 by decide)
    · intro x mem
      cases mem with
      | head => rfl
      | tail _ h => cases List.eq_of_mem_singleton h; rfl
  · cases w <;> decide
  · rw [zero]
    cases w <;> rfl
  · cases w <;> exact (show 64 < 18446744073709551616 by decide)

theorem supported (w : Bool) : PageLog.Supported (config w) := by
  cases w
  · exact ⟨by decide, fun _ h => (by cases h), fun _ h => by cases h⟩
  · have fits : PageInput.fits (some 8) := by
      intro n h
      cases h
      decide
    exact ⟨by decide, fits, fits⟩

private theorem parent (w : Bool) :
    Spec.branch (config w) (db w) (page 0) [page 1, page 2] [key w 2] (head w) := by
  refine ⟨(fun h => by cases h), (by change 1 < 65536; decide), rfl, ?_,
    ⟨Tree.Sample.valid 0 (by decide), ?_, pad w, rfl, ?_, ?_⟩,
    0, zeros 4, zeros 32, rfl, rfl, ?_⟩
  · cases w
    · exact (show 61 < 4294967296 by decide)
    · intro x mem
      cases List.eq_of_mem_singleton mem
      rfl
  · cases w <;> decide
  · cases w <;> rfl
  · cases w <;> decide
  · cases w <;> rfl

theorem inSample {w p node} (loc : table w p = some node) :
    ∃ n, TreeEdit.Example.directory p = some n := by
  unfold table at loc
  cases found : TreeEdit.Example.directory p with
  | some n => exact ⟨n, rfl⟩
  | none => rw [found] at loc; cases loc

private theorem apart (w : Bool) : Disjoint (table w) := by
  intro p q a b hp hq ne
  obtain ⟨_, before⟩ := inSample hp
  obtain ⟨_, other⟩ := inSample hq
  exact TreeEdit.Example.apart p q _ _ before other ne

theorem starts (w : Bool) : Starts (config w) (table w) (db w) 1 (root w) := by
  have a := leafData w (left w) 1 (by decide) rfl
    (Tree.Sample.valid 1 (by decide)) rfl rfl
  have b := leafData w (right w) 3 (by decide) rfl
    (Tree.Sample.valid 2 (by decide)) rfl rfl
  refine ⟨⟨supported w, apart w, ?_⟩, ?_, ?_⟩
  · intro p node loc
    obtain ⟨_, atP⟩ := inSample loc
    rcases TreeEdit.Example.entries atP with rfl | rfl | rfl
    · cases loc
      refine ⟨?_, _, parent w⟩
      intro q h
      cases h with
      | head => exact Tree.Sample.valid _ (by decide)
      | tail _ m =>
        cases List.eq_of_mem_singleton m
        exact Tree.Sample.valid _ (by decide)
    · cases loc
      exact a
    · cases loc
      exact b
  · refine ⟨[left w, right w], [key w 2], _, parent w,
      .next ?_ ?_ (.last (right w)), rfl, rfl,
      (Tree.tree_laws _ _ _ _ Tree.Sample.good).2.2.1, ?_⟩
    · intro x mem
      change x ∈ [row w 1, row w 2] at mem
      cases mem with
      | head => exact .inr (strict w (by decide) (by decide))
      | tail _ h => cases List.eq_of_mem_singleton h; exact .inl rfl
    · intro x mem
      change x ∈ [row w 3, row w 4] at mem
      cases mem with
      | head => exact strict w (by decide) (by decide)
      | tail _ h =>
        cases List.eq_of_mem_singleton h
        exact strict w (by decide) (by decide)
    · intro v mem
      cases mem with
      | head => exact ⟨rfl, a⟩
      | tail _ h => cases List.eq_of_mem_singleton h; exact ⟨rfl, b⟩
  · intro p mem
    change p ∈ [page 0, page 1, page 2] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end Direct.Example.Pages
