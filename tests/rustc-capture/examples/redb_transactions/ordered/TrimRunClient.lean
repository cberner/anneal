-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRun
import TrimTurnsClient
import TrimWithdrawClient
import BitmapPoolProof

namespace MVCC.TrimRun.Client
open TrimPolicy TrimCut BitmapOps BitmapPool Pages
open TrimWithdraw.Client (fourth)

-- Two four-page regions. Only the first position holds live bytes.
-- The rest of the first region can include allocated holes. Precisely
-- one page at its end and the whole second region have unset bits.
def whole : M1.Page := ⟨1, 0, 2⟩
def empty := MergePlan.Client.closed
def grid := BitmapOps.put (BitmapOps.put empty fourth false) whole false
def shorter := BitmapOps.put grid whole true
def finalBits := BitmapOps.put shorter fourth true
def head : Layout := ⟨1, 4, 4, 2⟩
def endAt : Layout := ⟨0, 3, 4, 2⟩
def store : Store := Pages.put (fun _ => none) 0 (some [8])
def disk : Reclaim.Disk := ⟨⟨store, [whole, fourth]⟩, fun _ => none⟩
def initial : ServiceOps.State :=
  ⟨⟨grid, [whole, fourth], Shards.empty, .closed, [], [], []⟩, Unpersisted.clear⟩
def finishAt := initial.resized finalBits []

theorem listed : Lists grid [whole, fourth] := by
  have clean : Lists empty [] := by
    intro p
    exact ⟨(fun h => by cases h), fun h => by cases h⟩
  exact (clean.clear fourth).clear whole

theorem mark {a : Grid} {p : M1.Page} {xs}
    (ls : Lists a (p :: xs)) (absent : p ∉ xs) :
    Lists (BitmapOps.put a p true) xs := by
  intro q
  rcases comparePage q p with rfl | ne
  · rw [same]
    exact ⟨(fun h => by cases h), fun mem => False.elim (absent mem)⟩
  · rw [different _ _ _ _ ne, ls q, List.mem_cons]
    exact ⟨fun h => h.resolve_left ne, Or.inr⟩

theorem only (n) (live : Live store n) : n = 0 := by
  obtain ⟨raw, hit⟩ := live
  cases Nat.decEq n 0 with
  | isTrue yes => exact yes
  | isFalse no =>
    unfold store at hit
    rw [Pages.away _ _ no] at hit
    cases hit

theorem ready : TrimCut.Ready disk initial head := by
  have diff : whole.region ≠ fourth.region := Nat.succ_ne_zero 0
  have sep : M1.separate whole fourth := .inl diff
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_, ?_, listed, ?_⟩
  · intro n live
    rw [only n live]
    exact ⟨by decide, .inl (by decide)⟩
  · intro p mem
    change p ∈ [whole, fourth] at mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact ⟨by decide, .inr ⟨rfl, by decide⟩⟩
    cases List.eq_of_mem_singleton other
    exact ⟨by decide, .inl (by decide)⟩
  · refine ⟨.cons (fun q h => (List.eq_of_mem_singleton h).symm ▸ sep)
      (.cons (fun _ h => by cases h) .nil), ?_⟩
    intro p mem n live
    rw [only n live]
    change p ∈ [whole, fourth] at mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact .inl diff
    cases List.eq_of_mem_singleton other
    exact .inr (.inr (by decide))

theorem shrink : Run true initial head finishAt endAt TrimTurns.Client.twice := by
  have one : Lists shorter [fourth] := mark listed (by
    intro mem
    exact Nat.succ_ne_zero 0 (congrArg M1.Page.region (List.eq_of_mem_singleton mem)))
  have two : Lists finalBits [] := mark one (by intro h; cases h)
  have first : Resize initial head (reduction true initial head) shorter [fourth] :=
    ⟨.more (p := whole) rfl (.mark rfl) .endAt,
      one, .cons (fun _ h => by cases h) .nil⟩
  have second : Resize (initial.resized shorter [fourth]) (after true initial head)
      (reduction true (initial.resized shorter [fourth]) (after true initial head)) finalBits [] :=
    ⟨.more (p := fourth) rfl (.mark rfl) .endAt, two, .nil⟩
  exact .more (Nat.succ_ne_zero 3) first
    (.more (Nat.succ_ne_zero 0) second (.stop rfl))

end MVCC.TrimRun.Client
