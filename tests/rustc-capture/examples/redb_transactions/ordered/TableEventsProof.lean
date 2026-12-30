-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableEventsClient
import PageLineageProof
import PageScopeProof
import FiniteTableProof

namespace MVCC.TableEvents
open Isolation Reclaim PublicMap TableBytes
open PageEvents (backend Consistent readAt)
open TableCaller (finish entries Completion)

theorem descriptor (f : File) {s : Store} {r : Root} {h : Nat} {tree : Option Spec.View}
    (held : TreeStorage.Holds f.format s r h tree) {v : Option Blob}
    (found : Spec.lookup (encode f.name) (Update.rows tree) = v.map encode) :
    (api f).resolve s r = v.bind (fun b => read (encode b)) := by
  have actual := ((DirectoryMap.law f.format f.extra f.name s r).1 _ _ held).2
  rw [PublicMap.rows] at found
  rw [found] at actual
  cases v <;> exact actual

theorem law (caller : FiniteTable.Law) : Law := by
  intro f now id h x r e result v j y ok link step
  have finite := (caller _ _ _).2 _ step.legal
  have old := finite.image
  obtain ⟨answer, returned, observed, rebuilt⟩ := finite.result
  have eq := Option.some.inj (returned.symm.trans step.returned)
  subst answer
  obtain ⟨level, tree, changed, header, count⟩ := rebuilt
  have read : (backend e.base).read result.after = readAt (start e) v := by
    rw [step.suffix]
    exact List.foldl_append
  let ⟨actions, cache⟩ := step.memory.refine finite.cache
  have after : Consistent j.disk.arena.store ((backend e.base).read result.after) := by
    rw [read]
    exact cache
  have same := after.same changed.valid
  have next : PublicMap.Image f j.disk.arena.store result.table
      ((backend e.base).read result.after) level tree := ⟨header, changed.valid, count, same⟩
  refine ⟨observed, actions, ⟨_, _, _, _, _, _, old, rfl, changed, header, same,
    count, changed.exactRows⟩, ⟨level, tree, next.holds,
    (PublicMap.rows tree).symm.trans changed.exactRows, ?_⟩, ?_, ?_⟩
  · intro t eq p mem
    have valid := changed.valid
    rw [eq] at valid
    obtain ⟨raw, hit⟩ := PageEvents.backed valid p mem
    rw [read] at hit
    exact PageLineage.carry ok link step.memory finite.cache p raw hit
  · intro n live
    have final := (PageScope.law _ _ _ _ _ next.holds).2.2.2.2
    obtain ⟨p, mem, rfl⟩ := (final _).mp live
    have valid := changed.valid
    cases shape : tree with
    | none => rw [shape] at mem; cases mem
    | some t =>
      rw [shape, PageScope.list] at mem
      rw [shape] at valid
      obtain ⟨bs, got⟩ := PageEvents.backed valid p mem
      rw [read] at got
      cases PageLineage.carry ok link step.memory finite.cache p bs got with
      | inl own => exact .inl own
      | inr prior =>
        have hit : start e p = some bs := prior.1.symm.trans got
        rw [step.scope] at hit
        have path := (PageScope.law _ _ _ _ _ old.holds).2.2.2.2
        exact .inr ⟨(path _).mpr ⟨p, PageScope.member hit, rfl⟩,
          PageLineage.untouched step.memory _ prior.2⟩
  · intro named
    have before := changed.old
    have current := changed.current
    rw [named] at before current
    exact ⟨descriptor f old.holds before, descriptor f next.holds current⟩

end MVCC.TableEvents
