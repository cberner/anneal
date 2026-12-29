-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import Lex
import Tree

namespace Ordered
open Spec

-- One value inserted into an empty table can be read through either
-- endpoint. A get at another key still sees an empty slot.
theorem first {fixed c cmp s db after k v}
    (law : Law fixed c cmp)
    (done : Update.Output fixed c cmp s 0 none k (some v) none db after 1)
    (key : Point.typed fixed k) :
    ∃ root : Option View, root.map View.root = after.map Prod.fst ∧
      Count fixed 1 root ∧ Get fixed c cmp db k (some v) root ∧
      (∀ x, x ≠ k → Point.typed fixed x → Get fixed c cmp db x none root) ∧
      Range (reader fixed c cmp db) root .unbounded .unbounded [(k, v)] := by
  obtain ⟨_, _, root, name, reads⟩ := law.edited _ _ _ _ _ _ _ _ _ done
  change Reads fixed c cmp db root [(k, v)] at reads
  have found := reads.get k key
  rw [lookup, ite_eq_left rfl] at found
  refine ⟨root, name, reads.len, found, ?_,
    (reads.range .unbounded .unbounded trivial trivial).2.2.2⟩
  intro x ne typed
  have missing := reads.get x typed
  rw [lookup, ite_eq_right ne] at missing
  exact missing

-- A successful publication cannot leave the observed cardinality
-- unchanged if the requested removal returned a guard.
theorem noStaleCount {fixed c cmp s db h t after k v}
    (law : Law fixed c cmp) :
    ¬Update.Output fixed c cmp s h t k none (some v) db after
      (Update.rows t).length := by
  intro stale
  have size := (law.edited _ _ _ _ _ _ _ _ _ stale).2.1
  exact Nat.ne_of_lt (Nat.lt_succ_self _) size.symm

-- Start once with the encoded bounds. Both typed constructors give
-- the same observations for the same sequence of front and back calls,
-- including guard locations and calls past exhaustion.
theorem sameGuards (spec : Production) (q : Scan.Typed.Input)
    {c cmp s root xs v ds raw}
    (table : Reads q.fixed c cmp s root xs)
    (lo : Scan.Legal c q.lower) (hi : Scan.Legal c q.upper)
    (opened : Scan.Starts (reader q.fixed c cmp s) root q.lower q.upper v)
    (calls : Scan.Calls (reader q.fixed c cmp s) v (.live []) ds raw) :
    let w := reader q.fixed c cmp s
    let rows := forward cmp (lower q.lower) (upper q.upper) xs
    ordered c rows ∧ backward cmp (lower q.lower) (upper q.upper) xs = rows.reverse ∧
    raw.map (Scan.observeReply w) = (Scan.normal rows ds).map some ∧
    ∀ tb, let p := Scan.Typed.program tb
      Scan.Typed.Named p ∧ Scan.Typed.Encoded p q ∧
      Scan.Typed.Forward p q (Scan.rootPage root) ∧ Scan.Typed.Opens p q w root v ∧
      ∀ u out, Scan.Typed.Opens p q w root u →
        (Scan.Calls w u (.live []) ds out ↔ out = raw) := by
  obtain ⟨constructor, ranges⟩ := spec.1.2
  obtain ⟨order, back, _, run⟩ := ranges q _ _ _ _ _ table lo hi
  obtain ⟨_, replies, _, _, observed, only⟩ := run ds
  have starts := (((constructor false).2 q).2.2 _ _ _).mpr opened
  have same : raw = replies := (only false v raw starts).mp calls
  subst raw
  refine ⟨order, back, observed, ?_⟩
  intro tb
  obtain ⟨named, law⟩ := constructor tb
  obtain ⟨encoded, forward, inputs⟩ := law q
  exact ⟨named, encoded, forward _, (inputs _ _ _).mpr opened, only tb⟩

-- For two u64 arguments no size or endpoint-order proof is necessary.
theorem wordRange (spec : Production) (c : Config) {s t xs}
    (table : Reads true (Direct.words c) compareWords s t xs) (a b : BitVec 64) :
    Constructed (reader true (Direct.words c) compareWords s) t (.word a b)
      (forward compareWords (.before (little 8 a.toNat)) (.before (little 8 b.toNat)) xs) := by
  have size (n : Nat) : (little 8 n).length < 2 ^ 63 ∧
      ∀ w, (Direct.words c).keyWidth = some w → (little 8 n).length = w := by
    rw [Tree.little_length]
    exact ⟨by decide, fun _ eq => Option.some.inj eq⟩
  exact (spec.1.2.2 (.word a b) _ _ _ _ _ table (size _) (size _)).2.2.2

-- The excluded upper key cannot come back, even if it occurs in the tree.
theorem sliceRange (spec : Production) (c : Config) {s t xs}
    (table : Reads false (Direct.slices c) compareBytes s t xs)
    (a b : Bytes) (lo : a.length < 2 ^ 63) (hi : b.length < 2 ^ 63) :
    let selected := forward compareBytes (.before a) (.before b) xs
    Constructed (reader false (Direct.slices c) compareBytes s) t (.slice a b) selected ∧
    ∀ v, (b, v) ∉ selected := by
  have result := spec.1.2.2 (.slice a b) _ _ _ _ _ table
    ⟨lo, fun _ eq => nomatch eq⟩ ⟨hi, fun _ eq => nomatch eq⟩
  refine ⟨result.2.2.2, ?_⟩
  intro v member
  have bad : compareBytes b b = .less := ((result.2.2.1 b v).mp member).2.2
  rw [((ByteKeys.total c).equal b b).mpr rfl] at bad
  cases bad

theorem fullRange (spec : Production) {fixed c cmp s t xs}
    (table : Reads fixed c cmp s t xs) :
    Constructed (reader fixed c cmp s) t (.all fixed) xs := by
  have result := (spec.1.2.2 (.all fixed) _ _ _ _ _ table trivial trivial).2.2.2
  have full : ∀ ys, forward cmp .start .past ys = ys := by
    intro ys
    have kept (zs : List Entry) : zs.dropWhile (fun e => earlier cmp e .start) = zs := by
      cases zs <;> rfl
    rw [forward, kept]
    induction ys with
    | nil => rfl
    | cons e rest ih => exact congrArg (List.cons e) ih
  rw [← full xs]
  exact result

-- Even though the unbounded arm skips the callback, it must use
-- the closure selected for this encoder. A mapper for the same
-- key type on a half-open range is a different specialization.
theorem fullMapper (tb : Bool) :
    Scan.Typed.invoke (Scan.Typed.program tb) 165 3 96 [.fields []] = none ∧
    Scan.Typed.invoke (Scan.Typed.program tb) 167 3 98 [.fields []] = none ∧
    Scan.Typed.mapBound (fun _ _ => none) 166 166 [.tagged 2 [], .fields []] =
      some (.tagged 2 []) ∧
    Scan.Typed.mapBound (fun _ _ => none) 166 165 [.tagged 2 [], .fields []] = none := by
  cases tb <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- An application can choose a key encoding other than either of the
-- concrete instantiations. This four-byte key uses just two values.
private def flagBytes : Bool → Bytes
  | false => [0, 0, 0, 0]
  | true => [1, 0, 0, 0]

private def flags : Encoding Bool :=
  ⟨flagBytes, fun a b => a = false ∧ b = true⟩

private def four : Config := ⟨64, some 4, some 4, fun _ _ => False⟩

private theorem flagCodec : Faithful (byteKeys four) flags := by
  constructor
  · intro x
    cases x <;> exact ⟨(by decide : 4 < 2 ^ 63), fun w eq => (Option.some.inj eq)⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · rfl
  · intro a b
    change compareBytes (flagBytes a) (flagBytes b) = .less ↔ a = false ∧ b = true
    cases a <;> cases b
    · exact ⟨(fun h => nomatch h), fun h => nomatch h.2⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · exact ⟨(fun h => nomatch h), fun h => nomatch h.1⟩
    · exact ⟨(fun h => nomatch h), fun h => nomatch h.1⟩

theorem flagQuery (all : General) {s h t}
    (valid : Update.Valid (byteKeys four) s h t)
    (size : (Update.rows t).length < 2 ^ 64) :
    Get false (byteKeys four) compareBytes s [1, 0, 0, 0]
      (atKey flags t true) t :=
  ((all _ _ (ByteKeys.total four) rfl).2.1 Bool flags flagCodec).get
    s h t valid size true

-- The order law alone cannot rule out this intermediate byte string.
-- An empty map meets the stronger premise even for the two-key codec.
theorem flagDomain :
    Represents flags none ∧ (∀ x, flags.bytes x ≠ [0, 1, 0, 0]) := by
  constructor
  · intro k v empty
    cases empty
  · intro x wrong
    cases x <;> cases wrong

theorem flagScan (all : General) {s h t}
    (valid : Update.Valid (byteKeys four) s h t)
    (size : (Update.rows t).length < 2 ^ 64)
    (domain : Represents flags t) {k v}
    (found : (k, v) ∈ interval flags compareBytes false true t) :
    k = flags.bytes false := by
  have api := (all _ _ (ByteKeys.total four) rfl).2.1 Bool flags flagCodec
  have exactKeys := (api.scan s h t valid size false true).2.2 domain
  obtain ⟨x, image, _, _, below⟩ := (exactKeys k v).mp found
  exact image.symm.trans (congrArg flags.bytes below.1)

-- An inclusive upper endpoint admits the last key. Both iterations
-- must encode the same typed rows, in opposite orders.
theorem flagRows (all : General) {s h t}
    (valid : Update.Valid (byteKeys four) s h t)
    (size : (Update.rows t).length < 2 ^ 64)
    (domain : Represents flags t) :
    ∃ ys : List (Bool × Bytes),
      ys.Pairwise (fun p q => p.1 = false ∧ q.1 = true) ∧
      Range (reader false (byteKeys four) compareBytes s) t
        .unbounded (.included (flags.bytes true)) (ys.map flags.entry) ∧
      ys.map flags.entry =
        forward compareBytes .start (.afterKey (flags.bytes true)) (Update.rows t) ∧
      ys.reverse.map flags.entry =
        backward compareBytes .start (.afterKey (flags.bytes true)) (Update.rows t) ∧
      ∀ x v, (x, v) ∈ ys ↔ atKey flags t x = some v := by
  have api := (all _ _ (ByteKeys.total four) rfl).2.1 Bool flags flagCodec
  have window := api.bounds s h t valid size .unbounded (.included true)
  obtain ⟨ys, sorted, image, rev, hits⟩ := window.2.2 domain
  refine ⟨ys, sorted, ?_, image, rev, ?_⟩
  · rw [image]
    exact window.1
  · intro x v
    rw [hits]
    refine ⟨And.left, fun found => ⟨found, trivial, ?_⟩⟩
    cases x with
    | false => exact Or.inr ⟨rfl, rfl⟩
    | true => exact Or.inl rfl

-- Excluding the first key and leaving the upper end unbounded must
-- retain exactly the typed hits for true, even on a wider byte domain.
theorem afterFalse (all : General) {s h t}
    (valid : Update.Valid (byteKeys four) s h t)
    (size : (Update.rows t).length < 2 ^ 64) (x : Bool) (v : Bytes) :
    (flags.bytes x, v) ∈ forward compareBytes (.afterKey (flags.bytes false))
      .past (Update.rows t) ↔ atKey flags t x = some v ∧ x = true := by
  have api := (all _ _ (ByteKeys.total four) rfl).2.1 Bool flags flagCodec
  have window := api.bounds s h t valid size (.excluded false) .unbounded
  exact (window.2.1 x v).trans
    ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨rfl, h.2⟩, trivial⟩⟩

-- This fixed width exercises the trait model. Its call projection is
-- an assumption for a new Rust implementation of the key trait.
theorem flagEdit (all : General) :
    Update.Law false (byteKeys four) compareBytes (byteSeparator four.keyWidth)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes ∧
    Applied false (byteKeys four) compareBytes (byteSeparator four.keyWidth)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes :=
  (all _ _ (ByteKeys.total four) rfl).2.2 _ (ByteKeys.separates four) _ _ rfl rfl

-- The same application can instead pass the four bytes as a slice.
-- Here both the edits and the comparator use the captured slice instance.
theorem sliceFlags (api : Native) (all : General) :
    Client flags (Direct.slices four) compareBytes ∧
    Applied false (Direct.slices four) compareBytes (byteSeparator none)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes := by
  have encoded : Faithful (Direct.slices four) flags :=
    ⟨fun x => ⟨(flagCodec.size x).1, fun _ h => nomatch h⟩,
      flagCodec.unique, flagCodec.order⟩
  have order := ByteKeys.total { four with keyWidth := none, valueWidth := none }
  exact ⟨(all _ _ order rfl).2.1 Bool flags encoded, api.2 four⟩

theorem rejectConstant :
    ¬Faithful (byteKeys four) { flags with bytes := fun _ => flagBytes false } :=
  fun bad => Bool.false_ne_true (bad.unique false true rfl)

end Ordered
