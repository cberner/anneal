-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTreesClient
import OrderedCallsProof
import PublicMapProof
import SchemaCallsProof
import LookupHeight

namespace MVCC.OrderedTrees
open Isolation PublicMap TableBytes TreeStorage OrderedCalls

variable {f : File} {s : Store} {r : Root} {h : Nat} {v : Option Spec.View}

theorem faithful (f : File) : Ordered.Faithful f.format codec := by
  refine ⟨?_, ?_, fun _ _ => Iff.rfl⟩
  · intro k
    exact legal f (.included k.bytes) k.small
  · intro a b same
    have eq : encode a.bytes = encode b.bytes := same
    have one := congrArg decode eq
    rw [blob, blob] at one
    cases a
    cases b
    cases one
    rfl

theorem valid (held : Holds f.format s r h v) :
    Update.Valid f.format (store s) h v ∧ (Update.rows v).length < 2 ^ 64 := by
  rw [rows]
  cases v with
  | none => exact ⟨held.2, by decide⟩
  | some t => exact held.2

theorem calls (law : Ordered.Law false f.format Spec.compareBytes)
    (held : Holds f.format s r h v) : Calls f s v (DirectoryMap.rows v) := by
  have state := valid held
  have facts := law.initial _ _ _ state.1 state.2
  rw [rows] at facts
  exact OrderedCalls.law _ _ _ _ facts

theorem directory (law : Ordered.Law false f.format Spec.compareBytes)
    (held : Holds f.format s r h v) : Resolves f s r v := by
  have lookup := calls law held
  refine ⟨lookup, ?_⟩
  intro req
  obtain ⟨out, got, only⟩ := lookup.point f.name req
  refine ⟨⟨out, (only _).mpr rfl⟩, ?_⟩
  intro raw call
  have eq := ((DirectoryMap.law f.format f.extra f.name s r).1 _ _ held).2
  change openResult raw = DirectoryMap.resolve f.format f.name s r
  rw [openResult, (only _).mp call, got, eq, PublicMap.get]
  cases Spec.lookup (encode f.name) (DirectoryMap.rows v) with
  | none => rfl
  | some bs =>
    change read (encode (decode bs)) = read bs
    rw [bytes]

theorem legalGap (f : File) (q : Gap.Seek) (ok : BoundOK q.bound) :
    Scan.LegalGap f.format (PublicScan.position q) := by
  rcases q with ⟨d, b⟩
  cases b with
  | unbounded => cases d <;> exact trivial
  | included k | excluded k =>
    cases d <;> exact legal f (.included k) ok

theorem seek (family : Scan.Family false f.format Spec.compareBytes)
    {t : Spec.View} (held : Holds f.format s r h (some t)) :
    Positioned f s h t := by
  have localLaws : Scan.Laws (reader f s) :=
    family.2.2.1 _ (fun _ _ => true)
  have limit := Nat.le_of_lt (Point.height held.2.1 held.2.2)
  intro q ok path old failed past
  obtain ⟨focus, l, r, same, cut, view, down, trace⟩ :=
    localLaws.seek h t limit held.2.1 _ (legalGap f q ok) path old failed past
  cases trace with
  | inl yes =>
    obtain ⟨done, steps⟩ := yes
    refine ⟨focus, l, r, done, same, cut, view, down, steps, ?_⟩
    rw [same, PublicScan.split f q l r cut]
  | inr no =>
    obtain ⟨_, _, _, denied, _⟩ := no
    cases denied

theorem law (prod : Ordered.Production) (keys : Ordered.General) : Law := by
  refine ⟨SchemaCalls.law, ?_⟩
  intro f
  have known : Ordered.Law false f.format Spec.compareBytes :=
    prod.2.2.2.2.2.2.2 f.layout
  have family : Scan.Family false f.format Spec.compareBytes :=
    prod.1.1.2.2.2.2 f.layout
  have client := (keys _ _ family.1 rfl).2.1 Key codec (faithful f)
  refine ⟨faithful f, client, prod.1.2, fun _ _ _ _ => directory known, ?_⟩
  intro s r h v xs good eq
  subst xs
  refine ⟨calls known good, ?_⟩
  intro t someTree
  rw [someTree] at good
  exact seek family good

end MVCC.OrderedTrees
