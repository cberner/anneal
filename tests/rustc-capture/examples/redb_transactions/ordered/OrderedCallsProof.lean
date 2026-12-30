-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedCallsClient
import PublicScanProof

namespace MVCC.OrderedCalls
open Isolation PublicMap TableBytes

variable {f : File} {s : Store} {root : Option Spec.View} {xs : Rows}

theorem observed {v : Option Spec.Bytes} {result : Point.Reply}
    (correct : Point.Correct false (fun _ => none) v result) :
    value result.result = some (v.map decode) := by
  cases result with
  | miss =>
    have empty : v = none := correct
    rw [empty]
    rfl
  | failed p e => cases correct
  | hit g =>
    obtain ⟨b, same, slice, _⟩ := correct
    have bytes := slice.bytes
    rw [Nat.add_sub_cancel_left] at bytes
    rw [same]
    change (if g.offset + g.size ≤ g.source.image.length then
      some (some (decode ((g.source.image.drop g.offset).take g.size))) else none) =
        some (some (decode b))
    rw [ite_eq_left slice.bound, bytes]

theorem point (reads : Ordered.Reads false f.format Spec.compareBytes (store s) root xs)
    (k : Blob) : Points f s root k (get xs k) := by
  intro req
  have got := reads.get (encode k) (fun h => by cases h)
  cases root with
  | none =>
    have missing : Spec.lookup (encode k) xs = none := got.2
    refine ⟨Point.ok Point.absent, ?_, ?_⟩
    · rw [PublicMap.get, missing]
      rfl
    · exact ((got.1 req).2 (encode k)).2 _ _ _ _
  | some t =>
    obtain ⟨image, reply, atRoot, _, _, correct, outcome⟩ := got req
    refine ⟨reply.result, observed correct, ?_⟩
    intro out
    constructor
    · intro call
      obtain ⟨bs, atRoot', run⟩ := call
      have eq := Option.some.inj (atRoot'.symm.trans atRoot)
      subst bs
      exact (outcome.2.1 out).mp run
    · exact fun eq => ⟨image, atRoot, (outcome.2.1 out).mpr eq⟩

theorem legal (f : File) (b : Bound) (ok : BoundOK b) :
    Scan.Legal f.format (endpoint b) := by
  cases b with
  | unbounded => exact trivial
  | included x | excluded x =>
    refine ⟨?_, fun _ eq => by cases eq⟩
    rw [encode, List.length_map]
    exact ok

theorem bounds (reads : Ordered.Reads false f.format Spec.compareBytes (store s) root xs)
    (lo hi : Bound) (l : BoundOK lo) (h : BoundOK hi) (rev : Bool) :
    Ranges f s root lo hi rev (scan xs lo hi rev) := by
  intro ds
  have steps := (reads.range _ _ (legal f lo l) (legal f hi h)).2.2.2
  obtain ⟨start, raw, begin, _, seen, alone⟩ := steps (ds.map (PublicScan.side rev))
  refine ⟨raw, ?_, ?_⟩
  · have eq := congrArg (List.map (fun v => Option.bind v PublicScan.reply)) seen
    rw [List.map_map, List.map_map] at eq
    exact eq.trans (PublicScan.normal (range xs lo hi) rev ds)
  · intro out
    constructor
    · intro call
      obtain ⟨initial, ready, calls⟩ := call
      exact (alone initial out ready).mp calls
    · exact fun eq => ⟨start, begin, (alone _ _ begin).mpr eq⟩

theorem law : Law :=
  fun _ _ _ _ reads => ⟨reads, point reads, bounds reads⟩

end MVCC.OrderedCalls
