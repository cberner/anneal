-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCaller

namespace MVCC.TableCaller.Client
open PublicMap TableBytes Update.Machine

-- The caller cannot return the new value instead of the old one.
theorem old (law : Law) {f : File} {s : Store} {r : Root} {e : Edit}
    (run : Legal f s r e) {result} (returned : finish f e = some result) :
    Spec.lookup (encode e.key) (Update.rows e.before.tree) = result.old.map encode := by
  obtain ⟨_, done, _, _, _, changed, _⟩ := (law _ _ _ _ run).2
  cases Option.some.inj (returned.symm.trans done)
  exact changed.old

-- Pending deletion must edit the promised slot before the next
-- operation can consume this version.
theorem due {f : File} {base : Spec.Store} {held : PageEvents.Version}
    {r : Memory.Removal} {page : Spec.Bytes}
    (live : (PageEvents.backend base).read held r.page = some page) :
    release f base held (some r) =
      some (held ++ [⟨r.page, some (Update.Guard.erased f.format page r.slot)⟩]) := by
  rw [release, live]
  rfl

theorem missing {f : File} {base : Spec.Store} {held : PageEvents.Version}
    {r : Memory.Removal} (gone : (PageEvents.backend base).read held r.page = none) :
    release f base held (some r) = none := by
  rw [release, gone]
  rfl

-- There must be an actual slot-zero read on this very execution
-- whose counter equals the number of publications in the held log.
theorem measured (law : Law) {f : File} {s : Store} {r : Root} {e : Edit}
    (run : Legal f s r e) :
    ∃ read z, Entry e read ∧ read z = some e.out ∧
      e.call.e.tick z = .done (.returned e.out) ∧
      e.visible z = (PageHistory.suffix e.before.version e.held).length := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, terminal, _⟩, _⟩ := (law _ _ _ _ run).2
  obtain ⟨⟨read, entry, x, z, boot, past, _, _, seen, done⟩, clock, _, count, _⟩ := terminal
  exact ⟨read, z, entry, seen, done, (clock x z boot past done).2.trans count.symm⟩

theorem mismatch (law : Law) {f : File} {s : Store} {r : Root} {e : Edit}
    (bad : ∀ z, e.call.e.tick z = .done (.returned e.out) →
      e.visible z ≠ (PageHistory.suffix e.before.version e.held).length) :
    ¬Legal f s r e := by
  intro run
  obtain ⟨_, z, _, _, done, count⟩ := measured law run
  exact bad z done count

end MVCC.TableCaller.Client
