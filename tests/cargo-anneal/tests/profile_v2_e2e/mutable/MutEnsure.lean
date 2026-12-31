-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutVisitSpec
import MutSeek

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

theorem available (d : Side) (x : Scan.Focus) :
    Run .available [.shared (focus x), d.value] (.test (d.has x)) [] [] := by
  cases d <;> exact fun _ => .done rfl

theorem index (d : Side) (x : Scan.Focus) (has : d.has x) :
    Run .index [.shared (focus x), d.value] (.bits (d.slot x)) [] [] := by
  cases d
  · exact fun _ => .done rfl
  · exact fun _ => .check (Nat.not_lt_of_ge has) (.done rfl)

theorem shift (d : Side) (x : Scan.Focus) (has : d.has x) (fits : x.tip.len < 65536) :
    Run .shift [.mutable (focus x), d.value] unit [focus (d.shift x)] [] := by
  cases d
  · have small : x.tip.pos + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt has fits) (by decide)
    exact fun _ => .check (Nat.not_le_of_gt small) (.done rfl)
  · exact fun _ => .check (Nat.not_lt_of_ge has) (.done rfl)

theorem Visit.ran {a i permit d pos next v log}
    (visit : Visit a i permit d pos next v log) :
    Body .ensure (clean i.root pos) [d.value] v (clean i.root next) log := by
  intro rest
  cases visit with
  | empty =>
    cases d <;> exact .call (check i.root absent absent _) rfl (.event rfl (.done rfl))
  | @localRow x has =>
    have test := available d x
    cases d <;> exact .call (check i.root _ absent _) rfl
      (.event rfl (.call (test rest) rfl (.yes has (.done rfl))))
  | @edge x no stop =>
    have test := available d x
    cases d <;> exact .call (check i.root _ absent _) rfl
      (.event rfl (.call (test _) rfl (.no no (.event rfl (.done rfl)))))
  | @cross x y done no step has =>
    have first := available d x
    have second := available d y
    cases d <;> exact .call (check i.root _ absent _) rfl
      (.event rfl (.call (first _) rfl (.no no (.event rfl
        (.call (second rest) rfl (.yes has (.done rfl)))))))
  | @fault x past p path no deny step e =>
    have test := available d x
    cases d <;> exact .call (check i.root _ absent _) rfl
      (.event rfl (.call (test _) rfl (.no no (.event rfl (.done rfl)))))

end MutCursor
