-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiEditSpec
import LookupEntry

namespace TableApi
open Spec Dispatch Point

theorem checked (k v : Nat) : Checked k v := by
  refine ⟨rfl, ?_⟩
  unfold checkedSize
  by_cases largeV : maxValue < v
  · rw [ite_eq_left largeV]
    exact .yes 3 rfl largeV (.done 2 rfl)
  rw [ite_eq_right largeV]
  refine .no 3 rfl largeV ?_
  by_cases largeK : maxValue < k
  · rw [ite_eq_left largeK]
    exact .yes 1 rfl largeK (.done 2 rfl)
  rw [ite_eq_right largeK]
  have bounded : ¬2 ^ 64 ≤ v + k := Nat.not_le_of_gt (Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.le_of_not_gt largeV) (Nat.le_of_not_gt largeK)) (by decide))
  refine .no 1 rfl largeK (.no 1 rfl bounded ?_)
  by_cases large : maxPair < v + k
  · rw [ite_eq_left large]
    exact .yes 1 rfl large (.no 1 rfl bounded (.done 2 rfl))
  rw [ite_eq_right large]
  exact .no 1 rfl large (.done 2 rfl)

private def encoded (f : Bool) (k : Bytes) := if f then little 8 (readNat 8 k) else k

private theorem actual {f k} (fits : typed f k) : encoded f k = k := by
  cases f
  · rfl
  · exact Point.roundTrip (fits rfl)

private theorem reject (f c before k v name e) :
    Run .writeInsert [writeTable name c before, asValue f k, asValue f v]
      [validate (encoded f k) (encoded f v) (err e)] (err e) := by
  cases f <;> rfl

private theorem admit (f c before k v name old e) :
    let a := asValue f k
    let b := asValue f v
    let args := [writeTable name c before, a, b]
    let test := validate (encoded f k) (encoded f v) (ok unit)
    let save := inserting c before a b
    Run .writeInsert args
      [test, setup c before, save (ok (.fields [old, TreeFlow.guard 0])), merge] (ok old) ∧
    Run .writeInsert args [test, setup c before, save (err e), merge] (err e) := by
  cases f <;> exact ⟨rfl, rfl⟩

theorem remove (f c before k old) : Remove f c before k old := by
  intro name
  exact ⟨rfl, fun _ => rfl⟩

private theorem errors {f k v} (key : typed f k) (value : typed f v) (c before) :
    WriteErrors f c before k v := by
  refine ⟨checked _ _, ?_⟩
  intro name e
  have bad := reject f c before k v name e
  have io := (admit f c before k v name absent e).2
  rw [actual key, actual value] at bad io
  exact ⟨bad, io, (remove f c before k absent name).2 e⟩

theorem insert {f k v} (key : typed f k) (value : typed f v) (c before old) :
    Insert f c before k v old := by
  refine ⟨errors key value _ _, ?_⟩
  intro name a b reply sizes
  constructor
  · intro fits
    rw [fits]
    have success := (admit f c before k v name old unit).1
    rw [actual key, actual value] at success
    exact success
  · intro e failed
    rw [failed]
    exact (errors key value c before).2 name e |>.1

theorem editLaw : EditLaw := ⟨checked, fun _ _ _ key value => errors key value⟩

end TableApi
