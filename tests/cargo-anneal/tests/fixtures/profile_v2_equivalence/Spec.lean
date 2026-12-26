-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.


module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Each second function can take the place of the first one. `lookup` panics if
the index is out of bounds, and `lookup_or_zero` returns 0 there. `find` panics
if `source` is too short, and `find_reordered` does so for fewer words. -/
def specs : SpecsV2 where
  safety := fun _ _ => True
  property := fun p =>
    ReplacesV2 p "rust-path-v1::Rows::combine"
      p "rust-path-v1::Rows::combine_unrolled" ∧
    ReplacesV2 p "rust-path-v1::Rows::choose"
      p "rust-path-v1::Rows::choose_reordered" ∧
    ReplacesV2 p "rust-path-v1::Rows::find"
      p "rust-path-v1::Rows::find_reordered" ∧
    ReplacesV2 p "rust-path-v1::Rows::mark"
      p "rust-path-v1::Rows::mark_once" ∧
    ReplacesV2 p "rust-path-v1::Rows::pick"
      p "rust-path-v1::Rows::pick_inlined" ∧
    ReplacesV2 p "rust-path-v1::Rows::get"
      p "rust-path-v1::Rows::get_shifted" ∧
    ReplacesV2 p "rust-path-v1::Rows::clear"
      p "rust-path-v1::Rows::clear_hoisted" ∧
    ReplacesV2 p "rust-path-v1::Rows::crop"
      p "rust-path-v1::Rows::crop_hoisted" ∧
    ReplacesV2 p "rust-path-v1::Rows::last"
      p "rust-path-v1::Rows::last_once" ∧
    ReplacesV2 p "rust-path-v1::Rows::both"
      p "rust-path-v1::Rows::both_lazy" ∧
    ReplacesV2 p "rust-path-v1::Split::exchange"
      p "rust-path-v1::Split::exchange_once" ∧
    ReplacesV2 p "rust-path-v1::add" p "rust-path-v1::add_unrolled" ∧
    ReplacesV2 p "rust-path-v1::lookup" p "rust-path-v1::lookup_or_zero" ∧
    ReplacesV2 p "rust-path-v1::cost" p "rust-path-v1::cost_unchecked" ∧
    ReplacesV2 p "rust-path-v1::above" p "rust-path-v1::above_unswitched" ∧
    ReplacesV2 p "rust-path-v1::count" p "rust-path-v1::count_once"

end Spec

end
