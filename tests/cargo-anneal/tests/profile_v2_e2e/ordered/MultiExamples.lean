-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import MultiControl
import MemberExamples

namespace Ordered.Multimap
open Spec TableApi
open Tree.Sample (cfg)

-- For a 512-byte page, an inline leaf must be strictly smaller than
-- 256 bytes. The fixed-width example grows from 252 to 260 bytes.
-- With variable-width offsets the second example hits 256 exactly.
def Crosses (f : Bool) (a b : Bytes) (tail : List Entry) :=
  let layout :=
    { cfg with pageSize := 512, keyWidth := Point.fieldWidth f, valueWidth := some 0 }
  let before : List Entry := (a, []) :: tail
  leafSize layout before < layout.pageSize / 2 ∧
    layout.pageSize / 2 ≤ leafSize layout (before ++ [(b, [])])

def RoundTrip (f : Bool) (a b : Bytes) (tail : List Entry) :=
  let small := Layout.mk false true true true
  let big := Layout.mk false false true true
  let tree := Layout.mk true true true true
  let rows : List Entry := (a, []) :: tail
  Crosses f a b tail ∧
  Executes (input big b rows [] none) (putPair f)
    [.call .lookup, .call .promote, .call .addMember, .call .publish, .call .inc] .no ∧
  Executes (input tree b rows [] (some [])) (cutPair f)
    [.call .lookup, .call .cutMember, .call .inline, .call .freeRoot, .call .dec] .yes ∧
  Executes (input small a [] [] (some [])) (putPair f) [.call .lookup] .yes ∧
  Executes (input small a [] [] (some [])) (cutPair f)
    [.call .lookup, .call .erase, .call .dec] .yes

private theorem roundTrip (f a b tail) (size : Crosses f a b tail) :
    RoundTrip f a b tail := by
  cases tail <;> cases f <;>
    exact ⟨size, complete (.pass (.step (.pass (.pass (.step (.step (.pass
      (.step (.pass (.step .done)))))))))),
      complete (.step (.pass (.step (.pass (.pass (.step (.pass (.step (.step .done))))))))),
      complete (.pass (.step (.pass .done))),
      complete (.step (.pass (.step (.pass (.step .done)))))⟩

open MemberExamples (outerPage span)
open MemberExamples.Repeated (raw decode)
open TableProgress.Multi (pool collectionGuard)

-- Supply the exact singleton encoding returned by the builder. Reopen
-- that directory and use the resulting validity for remove_all below.
def singleton (f : Bool) (a : Bytes) : Decode :=
  fun bs => if bs = raw f then [(a, [])] else []

def atGuard (f : Bool) (b : Backing) :=
  let g := span f (raw f)
  let bs := outerPage f (raw f)
  decode f (collectionGuard (arcSpan g (raw f) b) (arcBytes bs (raw f) b)) (raw f)

def Removed (f : Bool) (c : Config) (cmp : Compare) (k a : Bytes) :=
  let d := singleton f a
  let g := span f (raw f)
  let bs := outerPage f (raw f)
  let xs := install cmp [] k (raw f) [(a, [])]
  Valid c d xs ∧ lookup k xs = some (raw f) ∧ membersAt d xs k = [(a, [])] ∧
    pairs d xs = 1 ∧ Published c cmp d xs k [] 0 ∧
    Executes (simple 1) (removeAll f)
      [.call .erase, .call .subtractGroup, .call .retire] .group ∧
    Gets g bs (raw f) (atGuard f .immutable) (getOwned f)
      (TableProgress.Multi.persistent (TableProgress.Multi.initial g bs (atGuard f .immutable))) ∧
    (∀ ds, stream [(a, [])] pool g bs ds (atGuard f .immutable)) ∧
    Delivered pool g bs (raw f) .immutable [(a, [])] (atGuard f .immutable) ∧
    Delivered pool g bs (raw f) (.writable 0) [(a, [])] (atGuard f (.writable 0))

private theorem single (f c cmp k a) (order : KeyOrder c cmp) (h : Law)
    (slices : Scan.Slices (span f (raw f)) (outerPage f (raw f)) (k, raw f))
    (decodedOne : Decodes (span f (raw f)) (outerPage f (raw f)) [(a, [])]
      (atGuard f .immutable))
    (rebased : Decodes (arcSpan (span f (raw f)) (raw f) (.writable 0)) (raw f)
      [(a, [])] (atGuard f (.writable 0))) :
    Removed f c cmp k a := by
  let l := Layout.mk false true true true
  have initial : Valid c (singleton f a) [] :=
    ⟨.nil, show 0 < 2 ^ 64 by decide, fun _ _ eq => by cases eq⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pub⟩ :=
    h.edits f true _ _ _ [] k a l order initial (fun _ _ => show 1 < 2 ^ 64 by decide)
  have encoded : singleton f a (raw f) = [(a, [])] := ite_eq_left rfl
  obtain ⟨valid, count, read, _⟩ := pub (raw f) (fun _ => encoded)
  change Valid c (singleton f a) [(k, raw f)] at valid
  have here : lookup k [(k, raw f)] = some (raw f) := by rw [lookup, ite_eq_left rfl]
  have gone := h.remove f _ _ _ _ k pool order valid
  unfold Removal membersAt at gone
  rw [here] at gone
  simp only [Option.map_some, Option.getD_some, encoded] at gone
  obtain ⟨deliver, call, _⟩ := gone.2.2.2.2
  unfold Delivery at deliver
  rw [encoded] at deliver
  have get := gone.2.1.2
  unfold membersAt at get
  rw [here] at get
  rw [Option.map_some, Option.getD_some, encoded] at get
  have readGroup := get _ _ _ slices decodedOne
  change pairs (singleton f a) [(k, raw f)] = 1 at count
  have emptyResult := gone.2.2.2.1
  rw [count] at emptyResult
  exact ⟨valid, here, read, count, emptyResult, call, readGroup.2.2.1, readGroup.2.2.2,
    deliver _ _ .immutable _ slices rfl decodedOne,
    deliver _ _ (.writable 0) _ slices rfl rebased⟩

private def wordRows (first : Nat) : Nat → List Entry
  | 0 => []
  | n + 1 => (little 8 first, []) :: wordRows (first + 1) n

private theorem more (key : Bytes) (xs : List Entry) :
    payload ((key, []) :: xs) = key.length + payload xs := by
  simp only [payload, List.map_cons, List.flatten_cons, List.nil_append,
    List.length_append, Nat.add_assoc]

private theorem size (first n : Nat) (xs : List Entry) :
    payload (wordRows first n ++ xs) = 8 * n + payload xs := by
  induction n generalizing first with
  | zero => simp [wordRows]
  | succ n ih =>
    rw [wordRows, List.cons_append, more, Tree.little_length, ih, Nat.mul_succ]
    simp only [Nat.add_comm, Nat.add_assoc]

theorem examples {p : Trusted.MirAst.Program} (checked : specs.property p) :
    RoundTrip true (little 8 0) (little 8 31)
      (wordRows 1 30) ∧
    RoundTrip false [2] (List.replicate 243 5) [] ∧
    Removed true (wordKeys { cfg with valueWidth := none }) compareWords
      (little 8 42) (little 8 7) ∧
    Removed false (Direct.slices cfg) compareBytes [42] [7] := by
  have h := checked.2.2.2.2.1.multimap
  refine ⟨roundTrip _ _ _ _ ?_, roundTrip _ _ _ _ ?_,
    single true _ _ _ _ (WordOrder.total _) h ?_ ?_ ?_,
    single false _ _ _ _ (ByteKeys.total _) h ?_ ?_ ?_⟩
  · unfold Crosses leafSize
    have before := size 1 30 []
    rw [List.append_nil] at before
    simp only [List.cons_append, more, before, size, Tree.little_length]
    exact ⟨show 252 < 256 by decide, show 256 ≤ 260 by decide⟩
  · unfold Crosses leafSize
    simp only [List.cons_append, List.nil_append, more, List.length_replicate]
    exact ⟨show 9 < 256 by decide, Nat.le_refl 256⟩
  · exact ⟨⟨rfl, by decide, rfl⟩, ⟨rfl, by decide, rfl⟩⟩
  · refine ⟨rfl, ?_⟩
    intro j e found
    cases j with
    | zero =>
      cases found
      exact ⟨21, 29, rfl, rfl, by decide⟩
    | succ => cases found
  · refine ⟨rfl, ?_⟩
    intro j e found
    cases j with
    | zero =>
      cases found
      exact ⟨5, 13, rfl, rfl, by decide⟩
    | succ => cases found
  · exact ⟨⟨rfl, by decide, rfl⟩, ⟨rfl, by decide, rfl⟩⟩
  · refine ⟨rfl, ?_⟩
    intro j e found
    cases j with
    | zero =>
      cases found
      exact ⟨22, 23, rfl, rfl, by decide⟩
    | succ => cases found
  · refine ⟨rfl, ?_⟩
    intro j e found
    cases j with
    | zero =>
      cases found
      exact ⟨9, 10, rfl, rfl, by decide⟩
    | succ => cases found

end Ordered.Multimap
