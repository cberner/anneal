-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import PointExamples

namespace Ordered.Examples
open Spec Dispatch TableRead TableRead.Edge
open Tree.Sample (cfg valid page zeros rootData)
open Point.Fork (formats pages root first second)

private theorem pick {p} (checked : specs.property p) (last : Bool) :
    Side last := by
  have ends := checked.2.2.2.2.1.edges
  cases last
  · exact ends.1
  · exact ends.2

-- With no root both methods return None, even if a fetch would fail.
theorem empty {p} (checked : specs.property p) (tb last : Bool) (name : Data) :
    ∀ fault out, Read (program tb) true last (Direct.words cfg) pages fault name
      (Point.receiver (Point.ReadArgs.hint ⟨0, 0⟩) Point.absent Point.absent) out ↔
      out = Point.ok Point.absent :=
  pick checked last tb true _ ⟨rfl, rfl⟩ pages 0 none rfl (by decide) name ⟨0, 0⟩

-- The two children contain different keys. The left value has zero
-- length. The value is still readable after releasing the key guard.
theorem split {p} (checked : specs.property p) (tb last : Bool) (name : Data) :
    let t := Point.cached ⟨0, 7⟩ ⟨root.root, rootData ++ zeros 3⟩ 2
    let row := if last then second else first
    ∃ k v : Point.Guard,
      Read (program tb) false last (formats cfg) pages (fun _ => none) name t
        (Reply.pair k v).result ∧ k.source = v.source ∧
      Point.ValueRead false k row.1 ⟨2, k.source.image⟩ ∧
      Point.ValueRead false v row.2 ⟨2, k.source.image⟩ ∧
      Point.ValueRead false v row.2 ⟨1, k.source.image⟩ := by
  have law := pick checked last tb false (formats cfg) ⟨rfl, rfl⟩
    pages 1 (some root) Point.Fork.tree (by decide) name ⟨0, 7⟩
  obtain ⟨image, stored, _, run⟩ := law
  change some (rootData ++ zeros 3) = some image at stored
  cases stored
  obtain ⟨reply, _, correct, result⟩ := run (fun _ => none)
  cases reply with
  | failed => cases correct.2
  | pair k v =>
    obtain ⟨same, _, _, a, b, position, _, value, decode⟩ := correct
    have eq : some (if last then second else first) = some (a, b) := by
      cases last <;> exact position
    refine ⟨k, v, (result _).mpr rfl, same, ?_⟩
    rw [Option.some.inj eq]
    obtain ⟨held, key, pair⟩ := decode 0
    have lone : Point.Held v.source ⟨1, k.source.image⟩ := by
      rw [← same]
      exact .later held .drop (Nat.succ_pos _)
    exact ⟨key, pair, value.2 _ lone⟩

-- The cached branch is already available. A resolver error while
-- acquiring its chosen child must reach the table client unchanged.
theorem error {p} (checked : specs.property p) (tb last : Bool) (name e : Data) :
    let t := Point.cached ⟨0, 7⟩ ⟨root.root, rootData ++ zeros 3⟩ 2
    ∀ out, Read (program tb) false last (formats cfg) pages (fun _ => some e)
      name t out ↔ out = Point.err e := by
  have law := pick checked last tb false (formats cfg) ⟨rfl, rfl⟩
    pages 1 (some root) Point.Fork.tree (by decide) name ⟨0, 7⟩
  obtain ⟨image, stored, _, run⟩ := law
  change some (rootData ++ zeros 3) = some image at stored
  cases stored
  obtain ⟨reply, path, _, result⟩ := run (fun _ => some e)
  cases path with
  | leaf fields =>
    have bad : some (2 : BitVec 8) = some 1 := fields.header.kind
    cases bad
  | failed _ _ failed => cases failed; exact result
  | child _ _ ok => cases ok

private def row : Entry := (little 8 7, little 8 11)
private def one : View := ⟨page 0, [], [row]⟩
private def image : Bytes := [1, 0, 1, 0] ++ row.1 ++ row.2 ++ zeros 44

private theorem single :
    WellFormedTree (Direct.words cfg) (fun _ => some image) 0 one := by
  refine ⟨rfl, List.cons_ne_nil _ _, by decide, Point.Fork.singleton _, ?_, ?_,
    0, valid _ (by decide), by decide, zeros 44, rfl, rfl, by decide⟩
  · intro x mem
    cases List.eq_of_mem_singleton mem
    rfl
  · intro x mem
    cases List.eq_of_mem_singleton mem
    rfl

-- Both directions choose the same fixed-width row without a resolver
-- call. Release the root and key while keeping the owned value.
theorem singleton {p} (checked : specs.property p) (tb last : Bool)
    (name : Data) (fault : Point.Fault) :
    let t := Point.cached ⟨0, 7⟩ ⟨one.root, image⟩ 1
    ∃ k v : Point.Guard,
      Read (program tb) true last (Direct.words cfg) (fun _ => some image)
        fault name t (Reply.pair k v).result ∧ k.source = v.source ∧
      Point.ValueRead true k (little 8 7) ⟨3, k.source.image⟩ ∧
      Point.ValueRead true v (little 8 11) ⟨3, k.source.image⟩ ∧
      ∃ owner, Owned.Build (program tb) true v Point.transaction owner ∧
        Owned.Read (program tb) true v ⟨1, v.source.image⟩ owner
          (Point.asValue true (little 8 11)) := by
  have law := pick checked last tb true (Direct.words cfg) ⟨rfl, rfl⟩
    _ 0 (some one) single (by decide) name ⟨0, 7⟩
  obtain ⟨_, stored, _, run⟩ := law
  cases stored
  obtain ⟨reply, _, correct, result⟩ := run fault
  cases reply with
  | failed => cases correct.1
  | pair k v =>
    obtain ⟨same, _, _, a, b, position, _, value, decode⟩ := correct
    have eq : some (little 8 7, little 8 11) = some (a, b) := by
      cases last <;> exact position
    cases eq
    have own := checked.2.2.2.2.1.owned
    have both := (decode 1).1
    rw [same] at both
    have pair := Point.Held.later both .drop (Nat.succ_pos _)
    have held := Point.Held.later pair .drop (Nat.succ_pos _)
    exact ⟨k, v, (result _).mpr rfl, same, (decode 1).2.1, (decode 1).2.2,
      Owned.wrap v Point.transaction, (own.build _ _ _ _ _).mpr rfl,
      (own.read tb _ _ _ value _ _ held _).mpr rfl⟩

end Ordered.Examples
