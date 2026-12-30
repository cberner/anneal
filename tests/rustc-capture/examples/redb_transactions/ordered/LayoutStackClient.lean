-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutStack

namespace MVCC.LayoutStack.Client
open FileGrowth LayoutOps

-- A parent log cannot substitute a different trailing header or
-- length, including on the two paths that never publish the layout.
theorem preserved {f x k} (ok : Checked f x k) {M N} {t : Stack M N} {b e}
    (seen : Entered f x k e t b) (r : Region) (tail : b.tail = some r) :
    r.header = b.template.header ∧ r.size = b.template.size ∧ 0 < r.pages := by
  have eq := (ok.records _ _ _ _ _ seen).exactLayout
  subst b
  unfold build at tail
  dsimp only at tail
  split at tail
  · cases tail
  · rename_i positive
    cases tail
    exact ⟨rfl, rfl, Nat.pos_of_ne_zero positive⟩

theorem noInstall {f x k} (ok : Checked f x k) {M N} {t : Stack M N} {b}
    (seen : Entered f x k (some .sync) t b) (n : Nat)
    (measured : (t.measured.view.read t.measured.input.after).get 0 = .number n) :
    (t.parent.view.read t.parent.input.after).effects =
      [.sync, .resize n, .calculate (target f x k * f.size) f] := by
  have result := ok.records _ _ _ _ _ seen
  have eq := Cell.number.inj (measured.symm.trans result.measured)
  rw [eq, result.same.1]
  exact result.parent

end MVCC.LayoutStack.Client
