-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySpec
import LookupEntry
import OrderedHistory
import Init.Data.List.Lemmas
import Init.RCases

namespace TableApi.Entry
open Spec Point
open Dispatch (Data unit)

private def encoded (f : Bool) (k : Bytes) := if f then little 8 (readNat 8 k) else k

private theorem actual {f k} (fits : typed f k) : encoded f k = k := by
  cases f
  · rfl
  · exact Point.roundTrip (fits rfl)

private theorem keys : Keys :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem openEntry (f k tree guard e) :
    let a := asValue f k
    let args := [receiver tree, a]
    let n := (encoded f k).length
    (maxValue < n → Returns .tableEntry args [] (tooLarge n)) ∧
    (n ≤ maxValue →
      Returns .tableEntry args [lookupAt tree a (ok absent)] (ok (vacant tree a)) ∧
      Returns .tableEntry args [lookupAt tree a (ok (present guard))] (ok (occupied tree a)) ∧
      Returns .tableEntry args [lookupAt tree a (err e)] (err e)) := by
  cases f <;> refine ⟨fun large => ⟨rfl, .yes 5 rfl large (.done 3 rfl)⟩, fun fits =>
    ⟨⟨rfl, .no 5 rfl (Nat.not_lt_of_ge fits) (.done 24 rfl)⟩,
     ⟨rfl, .no 5 rfl (Nat.not_lt_of_ge fits) (.done 24 rfl)⟩,
     ⟨rfl, .no 5 rfl (Nat.not_lt_of_ge fits) (.done 24 rfl)⟩⟩⟩

private theorem opening : Opening := by
  intro f k fits tree guard e
  have result := openEntry f k tree guard e
  rw [actual fits] at result
  exact ⟨result.1, result.2, fun _ => rfl⟩

private theorem access : Access :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem insertExec (f k v tree old guard e) :
    Inserts (asValue f k) (asValue f v) (encoded f k) (encoded f v) tree old guard e := by
  cases f <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem insertingLaw : Inserting := by
  intro f k v kOk vOk tree old guard e
  simpa only [actual kOk, actual vOk] using insertExec f k v tree old guard e

private theorem callbackExec (f k v tree guard default modify e) :
    let a := asValue f k
    let b := asValue f v
    let key := encoded f k
    let value := encoded f v
    CallsDefault a b key value tree guard default modify e ∧
    DefaultFailures .entryOrInsert tree a b b e key value [] ∧
    DefaultFailures .entryOrInsertWith tree a b default e key value
      [⟨.entryDefault, [default, unit], b⟩] ∧
    DefaultFailures .entryOrInsertWithKey tree a b default e key value
      [⟨.entryDefaultAtKey, [default, .fields [a]], b⟩] := by
  cases f <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem callbacks : CallbackCalls := by
  intro f k v kOk vOk tree guard default modify e
  simpa only [actual kOk, actual vOk] using callbackExec f k v tree guard default modify e

private theorem reserveExec (f k n tree reply e) :
    let a := asValue f k
    let b := encoded f k
    let args := [receiver tree, a, .word n]
    Run .tableReserve args [checkReserve b n (err e)] (err e) ∧
    Run .tableReserve args [checkReserve b n (ok unit), ⟨.entryReserve, [tree, a, .word n], reply⟩]
      reply := by
  cases f <;> exact ⟨rfl, rfl⟩

private theorem reserve : Reservation := by
  intro f k fits n tree reply e
  simpa only [actual fits] using reserveExec f k n tree reply e

private theorem initialized : Initialized := fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

private theorem slice : ReservedSlice := by
  intro page image lo n contained width
  have size := Nat.le_sub_of_add_le' contained
  have noOverflow := Nat.not_le_of_gt (Nat.lt_of_le_of_lt contained width)
  refine ⟨?_, rfl, .no 2 rfl noOverflow (.done 3 rfl)⟩
  rw [List.length_take, List.length_drop, Nat.min_eq_left size]

private theorem retryExec (f k old value tree width lease idx e)
    (fits : Admitted k (encoded f value)) :
    let args := [detached tree width k old, asValue f value]
    let v := encoded f value
    let good := guardLimit v
    let made := ok (.fields [lease, .word idx])
    GuardWrites args (good :: rebuildCall tree k old v made)
      (ok unit) (attached tree width lease idx) ∧
    GuardWrites args (good :: rebuildCall tree k old v (err e))
      (err e) (detached tree width k old) := by
  have small := Nat.not_lt_of_ge fits.1
  have pair := Nat.not_lt_of_ge fits.2
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt fits.2 (by decide : maxPair < 2 ^ 64))
  cases f <;> constructor <;>
    exact ⟨rfl, .no 6 rfl small (.no 3 rfl add (.no 1 rfl pair
      (.more 7 rfl (.done 12 rfl rfl))))⟩

private theorem retry : Retry := by
  intro f k old value typedValue fits tree width lease idx e
  have bytes := actual typedValue
  have legal : Admitted k (encoded f value) := by simpa only [bytes]
  simpa only [bytes] using retryExec f k old value tree width lease idx e legal

private theorem detachedValue : DetachedValue := by
  intro f tree width k old _
  rfl

private theorem detachedSlices : DetachedSlices :=
  fun _ _ => ⟨List.take_left, List.drop_left⟩

private theorem attachedValue : AttachedValue := by
  intro f tree width page image lo n idx payload _ contained size
  have safe := Nat.not_le_of_gt (Nat.lt_of_le_of_lt contained size)
  exact ⟨rfl, .no 3 rfl safe (.done 4 rfl)⟩

private theorem growExec (f k old value tree page width valWidth leaf entry image lo idx lease next e)
    (fits : Admitted k (encoded f value)) :
    let prior := Data.fields [page, .word lo, .word old.length, unit]
    let args := [attached tree width prior idx, asValue f value]
    let v := encoded f value
    let checks := growthChecks page image width valWidth leaf entry idx k
    let flow := [guardLimit v] ++ checks ++
      [⟨.fixed, [], valWidth⟩,
       ⟨.canReplace, [page, .word idx, width, valWidth, .bytes v], .word 0⟩] ++
      checks ++ [⟨.valueRef, [entry], .bytes old⟩]
    let made := ok (.fields [lease, .word next])
    GuardWrites args (flow ++ rebuildCall tree k old v made)
      (ok unit) (attached tree width lease next) ∧
    GuardWrites args (flow ++ rebuildCall tree k old v (err e))
      (err e) (detached tree width k old) := by
  have small := Nat.not_lt_of_ge fits.1
  have pair := Nat.not_lt_of_ge fits.2
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt fits.2 (by decide : maxPair < 2 ^ 64))
  cases f <;> constructor <;>
    exact ⟨rfl, .no 6 rfl small (.more 4 rfl (.no 6 rfl add (.no 1 rfl pair
      (.more 8 rfl (.more 5 rfl (.more 5 rfl (.done 12 rfl rfl)))))))⟩

private theorem grow : Grow := by
  intro f k old value typedValue fits tree page width valWidth leaf entry image lo idx lease next e
  have bytes := actual typedValue
  have legal : Admitted k (encoded f value) := by simpa only [bytes]
  simpa only [bytes] using
    growExec f k old value tree page width valWidth leaf entry image lo idx lease next e legal

private theorem inPlaceExec (f k value tree page width valWidth leaf entry editor nextLeaf
    before after lo n idx offset) (fits : Admitted k (encoded f value)) :
    let lease := Data.fields [page, .word lo, .word n, unit]
    let v := encoded f value
    let next := Data.fields [page, .word offset, .word v.length, unit]
    GuardWrites [attached tree width lease idx, asValue f value]
      ([guardLimit v] ++ growthChecks page before width valWidth leaf entry idx k ++
       replacementEvents page width valWidth editor nextLeaf before after idx offset v)
      (ok unit) (attached tree width next idx) := by
  have small := Nat.not_lt_of_ge fits.1
  have pair := Nat.not_lt_of_ge fits.2
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt fits.2 (by decide : maxPair < 2 ^ 64))
  cases f <;> exact ⟨rfl, .no 6 rfl small (.more 4 rfl (.no 6 rfl add (.no 1 rfl pair
    (.more 7 rfl (.more 5 rfl (.done 7 rfl rfl))))))⟩

private theorem inPlace : InPlace := by
  intro f k value typedValue fits tree page width valWidth leaf entry editor nextLeaf
    before after lo n idx offset
  have bytes := actual typedValue
  have legal : Admitted k (encoded f value) := by simpa only [bytes]
  refine ⟨?_, ?_⟩
  · simpa only [bytes] using
      inPlaceExec f k value tree page width valWidth leaf entry editor nextLeaf
        before after lo n idx offset legal
  · intro contained size read
    have result := attachedValue f tree width page after offset value.length idx
    have typedSpan : typed f ((after.drop offset).take value.length) := by
      rw [read]
      exact typedValue
    have returned := result typedSpan contained size
    rwa [read] at returned

private theorem release : Release := by
  intro image value lo n count contained
  let first := image.take lo
  let rest := image.drop (lo + n)
  have inside := Nat.le_trans (Nat.le_add_right lo n) contained
  have prefixLen : first.length = lo := by
    rw [List.length_take, Nat.min_eq_left inside]
  have prefixValueLen : (first ++ value).length = lo + n := by
    rw [List.length_append, prefixLen, count]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (first ++ value ++ rest).length = image.length
    rw [List.length_append, prefixValueLen, List.length_drop]
    exact Nat.add_sub_of_le contained
  · change ((first ++ value ++ rest).take lo) = first
    rw [List.append_assoc, ← prefixLen, List.take_left]
  · change ((first ++ value ++ rest).drop lo).take n = value
    rw [List.append_assoc, ← prefixLen, List.drop_left, ← count, List.take_left]
  · change (first ++ value ++ rest).drop (lo + n) = rest
    rw [← prefixValueLen, List.drop_left]

private theorem reservationUse : ReservationUse := by
  intro f c root k n old page image lo keyOk contained size initializedSpan
  have view := (slice page image lo n contained size).2
  rw [initializedSpan] at view
  exact ⟨(reserve f k keyOk n _ _ unit).2, (initialized c root _ n old _ unit).1, view⟩

private theorem currentBinding : CurrentBinding := by
  intro f c cmp key s old values t last steps
  induction steps with
  | done =>
    intro hit
    exact ⟨hit, rfl, fun _ _ => rfl⟩
  | next edit _ ih =>
    intro _
    obtain ⟨change, _⟩ := Ordered.History.changed edit
    have length := change.length
    change (_ + 1 = _ + 1) at length
    have ⟨value, count, others⟩ := ih change.current
    exact ⟨value, count.trans (Nat.add_right_cancel length),
      fun q different => (others q different).trans (change.others q different)⟩

private theorem examples : Examples := by
  intro f
  cases f <;> exact ⟨rfl, rfl⟩

theorem law : Law :=
  ⟨keys, opening, access, insertingLaw, callbacks, reserve, initialized, slice, reservationUse,
    ⟨inPlace, grow, retry⟩, ⟨attachedValue, detachedValue, detachedSlices⟩, release,
    currentBinding, examples⟩

end TableApi.Entry
