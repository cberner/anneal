-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanBasic
import ScanStep

namespace Scan
open Spec

variable {w : World} {log : History} {p : Page} {page used : Bytes}
variable {xs : List Entry} {ps : List Page} {ks : List Bytes}
variable {g : Gap Bytes} {i : Nat}

theorem fits_length {n : Nat} {tag : BitVec 8}
    (header : Fields.Header page tag n) : n < 65536 :=
  header.count.fits

theorem lower_entry (p : Page) (fields : Fields.LeafFields w.cfg page xs)
    (slot : LeafSlot w page xs g i) :
    Trace w .lowerEntry [.shared (.leaf p page xs), gap g] log log (.bits i) [] := by
  cases slot with
  | first => exact .done rfl
  | last => exact .done rfl
  | before probe found => exact .find found probe (.done rfl)
  | @after k j hit probe found bound =>
    cases hit with
    | false => exact .find found probe (.done rfl)
    | true =>
      have room : j + 1 < 2 ^ 64 := Nat.lt_trans
        (Nat.lt_of_le_of_lt bound (fits_length fields.header)) (by decide)
      exact .find found probe (.check (Nat.not_le_of_gt room) (.done rfl))

theorem child_to_visit {q : Page}
    (fields : Fields.BranchFields w.cfg page used ps ks)
    (slot : ChildSlot w p page ks q g i)
    (bytes : Fields.ChildAt page ks.length i q) :
    Trace w .child [.shared (.branch p page ps ks), gap g] log log (.bits i) [] := by
  cases slot with
  | first => exact .done rfl
  | last =>
    have small : ¬ps.length < 1 := by rw [fields.count]; exact Nat.not_lt_of_ge (Nat.succ_pos _)
    have len : ps.length - 1 = ks.length := by rw [fields.count]; rfl
    rw [← len]
    exact .check small (.done rfl)
  | before probe found => exact .route found bytes probe (.done rfl)
  | after probe found => exact .route found bytes probe (.done rfl)

theorem entry_ranges (p : Page) (fields : Fields.LeafFields w.cfg page xs)
    (bound : i < xs.length) :
    Trace w .ranges [.shared (.leaf p page xs), .bits i] log log
      (spans (locate w.cfg p page xs.length i)) [] :=
  .check ⟨fields, bound⟩ (.check ⟨fields, bound⟩
    (.check ⟨fields, bound⟩ (.check ⟨fields, bound⟩ (.done rfl))))

theorem new_guard (g : Guard) :
    Trace w .guard [.page g.page, g.key, g.value] log log g.data [] :=
  .done rfl

-- Keep the physical page and both ranges in the result. The association
-- to a row is proved separately, at the slot used for entry_ranges.
theorem get_entry (width : w.cfg.keyWidth = w.cfg.valueWidth)
    {tip : Tip} {e : Entry} (row : ReadsRow w.cfg w.store tip i e) (pos : Nat) :
    ∃ g, Backed w g e ∧ ∀ log,
      Trace w .entry [.shared (leafValue ⟨tip.page, pos, tip.len⟩), .bits i]
        log log g.data [] := by
  let ⟨page, rows, stored, fields, _, atI⟩ := row
  let ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
  let g := locate w.cfg tip.page page rows.length i
  have slices : Slices g page e := by
    rw [← eq]; exact fields.entry lt
  refine ⟨g, ⟨page, rows, i, stored, fields, atI, rfl, slices⟩, ?_⟩
  intro log
  exact .memory stored fields.header.kind (.leaf rfl width fields
    (.call (entry_ranges tip.page fields lt) rfl (.call (new_guard g) rfl (.done rfl))))

private theorem room (fields : Fields.BranchFields w.cfg page used ps ks)
    (index : i < ps.length) : ¬ 2 ^ 64 ≤ i + 1 := by
  apply Nat.not_le_of_gt
  have small := fits_length fields.header
  rw [fields.count] at index
  exact Nat.lt_of_le_of_lt index
    (Nat.lt_trans (Nat.succ_lt_succ small) (by decide))

def adjacentArgs (w : World) (d : Side) (p : Page) (i : Nat) :=
  [Data.shared (frame ⟨p, i⟩), side d, .width w.cfg.keyWidth]

theorem no_sibling {d : Side} (stored : w.store p = some page)
    (fields : Fields.BranchFields w.cfg page used ps ks)
    (index : i < ps.length) (stop : Adjacent ps.length i d none) :
    Trace w .adjacent (adjacentArgs w d p i) log log absent [] := by
  cases stop with
  | last eq =>
    have no : ¬i + 1 < ps.length := by rw [eq]; exact Nat.lt_irrefl _
    exact .branch rfl stored fields (.check (room fields index)
      (.skip no (.done rfl)))
  | first eq =>
    subst i
    exact .branch rfl stored fields
      (.skip (Nat.not_succ_le_zero _) (.done rfl))

theorem sibling {d : Side} {j : Nat} {q : Page} (stored : w.store p = some page)
    (fields : Fields.BranchFields w.cfg page used ps ks)
    (index : i < ps.length) (go : Adjacent ps.length i d (some j))
    (child : ps[j]? = some q) (bytes : Fields.ChildAt page ks.length j q) :
    Trace w .adjacent (adjacentArgs w d p i) log log
      (present (.fields [.bits j, .number q])) [] := by
  cases go with
  | next lt =>
    exact .branch rfl stored fields (.check (room fields index)
      (.take lt (.child child bytes (.done rfl))))
  | prev eq =>
    subst i
    exact .branch rfl stored fields (.take (Nat.succ_pos _)
      (.child child bytes (.done rfl)))

end Scan
