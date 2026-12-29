-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocRun
import Decode

namespace Reloc
open Spec

-- The count, checksum and page number offsets fit even at the maximum
-- u16 key count. The separate Slice and Overwrite proofs below will
-- establish bounds within the actual allocation.
structure Fits (n i : Nat) : Prop where
  count : n + 1 < 2^64
  sums : 16 * (n + 1) < 2^64
  base : 8 + 16 * (n + 1) < 2^64
  numbers : 8 * i < 2^64
  number : numberAt (n + 1) i < 2^64
  endNumber : numberAt (n + 1) i + 8 < 2^64
  skip : 16 * i < 2^64
  sum : checksumAt i < 2^64
  endSum : checksumAt i + 16 < 2^64

theorem fits {n i : Nat} (bound : n < 65536) (pos : i < n + 1) : Fits n i := by
  have lo : i ≤ 65536 := Nat.le_trans (Nat.le_of_lt pos) bound
  have h := Nat.mul_le_mul_left 16 (show n + 1 ≤ 65536 from bound)
  have a := Nat.add_le_add_left h 8
  have b := Nat.mul_le_mul_left 8 lo
  have d := Nat.add_le_add a b
  have j := Nat.mul_le_mul_left 16 lo
  have e := Nat.add_le_add_left j 8
  exact ⟨Nat.lt_of_le_of_lt bound (by decide),
    Nat.lt_of_le_of_lt h (by decide), Nat.lt_of_le_of_lt a (by decide),
    Nat.lt_of_le_of_lt b (by decide), Nat.lt_of_le_of_lt d (by decide),
    Nat.lt_of_le_of_lt (Nat.add_le_add_right d 8) (by decide),
    Nat.lt_of_le_of_lt j (by decide), Nat.lt_of_le_of_lt e (by decide),
    Nat.lt_of_le_of_lt (Nat.add_le_add_right e 16) (by decide)⟩

def reader (p : Page) (bs : Bytes) (n : Nat) (w : Option Nat) : Data :=
  .fields [.input p bs, .num n, width w]

def writer := Data.fields [.output]

theorem readKeys {n : Nat} (h : n < 65536) : readNat 2 (little 2 n) = n := by
  have eq := Decode.number (w := 2) h []
  rw [List.append_nil] at eq
  exact eq

theorem pageBytes (p : Page) : p.encode.length = 8 := Tree.little_length _ _

theorem decodePage {p : Page} (h : p.valid) : readNumber p.encode = p := by
  have eq := Decode.page h []
  rw [List.append_nil] at eq
  exact eq

variable {k : Kind} {r : Plan} {p q : Page} {bs : Bytes} {m : Memory}
    {w : Option Nat} {n i : Nat} {f : Frame}

theorem openReader (keys : Slice bs 2 4 (little 2 n)) (bound : n < 65536) :
    Run k r Input.openReader (reader p bs n w) (.input p bs) f 0
      (init [.input p bs, width w]) f := by
  refine .jump rfl (.jump rfl (.call rfl .memory ?_))
  refine .call rfl (.index keys) (.call rfl (.array2 (Tree.little_length _ _)) ?_)
  refine .call rfl .unwrap2 ?_
  cases w <;>
    exact .call rfl (.read16 (Tree.little_length _ _) (readKeys bound))
      (.done rfl)

theorem childCount (bound : n < 65536) :
    Run k r Input.childCount (.num (n + 1)) (reader p bs n w) f 0
      (init [reader p bs n w]) f := by
  refine .enter rfl rfl rfl rfl (.done rfl) ?_
  exact .check rfl (Nat.not_le_of_lt (fits bound (Nat.succ_pos n)).count)
    (.done rfl)

theorem childPage (bound : n < 65536) (pos : i < n + 1) (valid : q.valid)
    (bytes : Slice bs (numberAt (n + 1) i) (numberAt (n + 1) i + 8) q.encode) :
    Run k r Input.childPage (present (.page q)) (reader p bs n w) f 0
      (init [reader p bs n w, .num i]) f := by
  have ok := fits bound pos
  refine .enter rfl rfl rfl rfl (childCount bound) ?_
  refine .no rfl (Nat.not_le_of_lt pos) (.call rfl .sumSize ?_)
  refine .enter rfl rfl rfl rfl (childCount bound) ?_
  refine .check rfl (Nat.not_le_of_lt ok.sums) ?_
  refine .check rfl (Nat.not_le_of_lt ok.base) (.call rfl .pageSize ?_)
  refine .check rfl (Nat.not_le_of_lt ok.numbers) ?_
  refine .check rfl (Nat.not_le_of_lt ok.number) (.call rfl .memory ?_)
  refine .call rfl .pageSize (.check rfl (Nat.not_le_of_lt ok.endNumber) ?_)
  refine .call rfl (.index bytes) (.call rfl (.array8 (pageBytes q)) ?_)
  refine .call rfl .unwrap8 (.call rfl (.decode (pageBytes q) (decodePage valid)) ?_)
  exact .jump rfl (.done rfl)

theorem openWriter {rest : Bytes} :
    Run k r Input.openWriter writer .output (opened m q (2 :: rest)) 0
      (init [.output]) (opened m q (2 :: rest)) := by
  exact .check rfl (Nat.succ_pos _) (.yes rfl rfl (.done rfl))

theorem writeCount (keys : Slice bs 2 4 (little 2 n)) (bound : n < 65536) :
    Run k r Input.writeCount (.num n) writer (opened m q bs) 0
      (init [writer]) (opened m q bs) := by
  refine .call rfl (.readBack keys) (.call rfl (.array2 (Tree.little_length _ _)) ?_)
  refine .call rfl .unwrap2 ?_
  exact .call rfl (.read16 (Tree.little_length _ _) (readKeys bound)) (.done rfl)

theorem Overwrite.fits {lo hi : Nat} {part out : Bytes}
    (h : Overwrite bs lo hi part out) : hi ≤ bs.length := by
  obtain ⟨pre, old, post, e, a, b, _⟩ := h
  rw [e, List.length_append, List.length_append, a, b]
  exact Nat.le_add_right _ _

-- The key count for the second range comes from rereading the buffer
-- *after* the first copy. Both writes refer to the caller's PageMut.
theorem writeChild {mid out : Bytes} (bound : n < 65536) (pos : i < n + 1)
    (valid : p.valid)
    (first : Overwrite bs (checksumAt i) (checksumAt i + 16) deferred mid)
    (keys : Slice mid 2 4 (little 2 n))
    (last : Overwrite mid (numberAt (n + 1) i) (numberAt (n + 1) i + 8)
      p.encode out) :
    Run k r Input.writeChild unitVal writer (opened m q out) 0
      (init [writer, .num i, .page p, .num 999]) (opened m q bs) := by
  have ok := fits bound pos
  refine .jump rfl (.jump rfl (.call rfl .sumSize ?_))
  refine .check rfl (Nat.not_le_of_lt ok.skip) ?_
  refine .check rfl (Nat.not_le_of_lt ok.sum) (.call rfl .sumSize ?_)
  refine .check rfl (Nat.not_le_of_lt ok.endSum) ?_
  refine .call rfl (.indexMut (Nat.le_add_right _ _) first.fits) ?_
  refine .call rfl (.write128 (by decide)) (.call rfl (.write first) ?_)
  refine .call rfl .sumSize (.enter rfl rfl rfl rfl (writeCount keys bound) ?_)
  refine .check rfl (Nat.not_le_of_lt ok.count) ?_
  refine .check rfl (Nat.not_le_of_lt ok.sums) ?_
  refine .check rfl (Nat.not_le_of_lt ok.base) (.call rfl .pageSize ?_)
  refine .check rfl (Nat.not_le_of_lt ok.numbers) ?_
  refine .check rfl (Nat.not_le_of_lt ok.number) (.call rfl .pageSize ?_)
  refine .check rfl (Nat.not_le_of_lt ok.endNumber) ?_
  refine .call rfl (.indexMut (Nat.le_add_right _ _) last.fits) ?_
  exact .call rfl (.encode valid) (.call rfl (.write last) (.done rfl))

end Reloc
