-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiRangeSpec
import ScanLaws
import OwnedRead

namespace TableApi
open Spec Dispatch Point

private theorem wrapGuard {fixed v lo hi} (r : Snapshot)
    (field : Fields.Slice r.image lo hi v) (small : r.image.length < 2 ^ 64)
    (fits : typed fixed v) : Loan fixed r lo hi v := by
  have read := delivers r field small fits
  exact ⟨(makeGuard fixed r [] 0 lo hi).2, read,
    fun tb b live => TableRead.Owned.law.read tb _ _ _ read _ b live⟩

theorem loans {w : Scan.World} {fixed g e} (types : Types fixed w.cfg)
    (backed : Scan.Backed w g e) :
    ∃ page, w.store g.page = some page ∧
      Loan fixed ⟨g.page, page⟩ g.keyLo g.keyHi e.1 ∧
      Loan fixed ⟨g.page, page⟩ g.valueLo g.valueHi e.2 := by
  obtain ⟨page, xs, i, stored, fields, _, atSlot, key, value⟩ := backed
  have typedKey := key
  have typedValue := value
  rw [atSlot] at typedKey typedValue
  exact ⟨page, stored, wrapGuard _ key fields.header.length (Scan.Read.sized types.1 typedKey),
    wrapGuard _ value fields.header.length (Scan.Read.sized types.2 typedValue)⟩

private theorem pair (d : Scan.Side) (g : Scan.Guard) (bs : Bytes) : item d g bs := by
  cases d <;> exact ⟨rfl, rfl⟩

private theorem io (d : Scan.Side) (e : Data) : rangeError d e := by
  cases d <;> exact ⟨rfl, rfl⟩

private theorem wrapSteps {w : Scan.World} {fixed v log ds rs}
    (types : Types fixed w.cfg) (calls : Scan.Executes w v log ds rs) :
    PublicSteps fixed w v log ds rs := by
  induction calls with
  | stop => exact .stop
  | @done _ d _ _ _ _ _ call _ ih =>
    refine .done call ?_ ih
    cases d <;> exact ⟨rfl, rfl⟩
  | item backed call _ ih =>
    obtain ⟨page, stored, key, value⟩ := loans types backed
    exact .row call stored (pair _ _ _) key value ih
  | failed refused call _ ih => exact .fail refused call (io _) ih
  | previousIo call _ ih => exact .latched call (io _ _) ih

theorem rangeLaw : RangeLaw := by
  intro fixed c cmp types order s allow h root w valid a b lower upper ds
  have scan := (Scan.family fixed order (types.1.trans types.2.symm)).2.2.1 s allow
  obtain ⟨v, rs, start, calls, answers, exactRows, _⟩ :=
    scan.iterate h root valid a b lower upper ds
  exact ⟨v, rs, start, wrapSteps types calls, answers, exactRows⟩

end TableApi
