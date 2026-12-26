-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall

namespace ReaderBounds
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open Fields

variable {d : Data} {s : StateTb} {i : Nat}

theorem count (h : Ready d s) :
    Call s 3 body_3 none usize (word d.rows.length) .none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => nomatch e), Plain.word h.read.small, ?_⟩
  intro root x t live stack post next
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (readCount h.read live.valid live.self rfl rfl rfl)
    (word_ok h.read.small) rfl rfl ?_
  intro y ok grows _
  exact next y ok grows 0 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theorem keySection (h : Ready d s) :
    Call s 7 body_7 none usize (word (keyStart d.c d.rows.length)) .none :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => nomatch e), Plain.word (KeySection.start_bound d.c h.len),
    fun root _ _ live => KeySection.run root h.read live.valid live.self⟩

abbrev key (d : Data) :=
  boundary d.page d.c.keyWidth 4 (keyStart d.c d.rows.length)

abbrev value (d : Data) :=
  boundary d.page d.c.valueWidth (valueTable d.c d.rows.length)
    (valueStart d.c d.page d.rows.length)

variable {w : Option Nat} {table start : Nat} {xs : List Bytes} {page : Bytes}

theorem endBound (column : Column page w table start xs)
    (small : page.length < 9223372036854775808) (hi : i < xs.length) :
    boundary page w table start (i + 1) < 18446744073709551616 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (column.field i hi).bound small) (by decide)

theorem field (column : Column page w table start xs) (absent : w = none)
    (hi : i < xs.length) : WordAt page (table + 4 * i) 4
      (boundary page w table start (i + 1)) := by
  rw [column.locate _ hi]
  exact column.offset absent i hi

theorem keys (hi : i < d.rows.length) : i < (d.rows.map Prod.fst).length := by
  rw [List.length_map]
  exact hi

theorem values (hi : i < d.rows.length) :
    i < (d.rows.map Prod.snd).length := by
  rw [List.length_map]
  exact hi

theorem fits (hi : i < 18446744073709551616) : PageInput.fits (some i) := by
  intro j e
  cases e
  exact hi

end ReaderBounds
