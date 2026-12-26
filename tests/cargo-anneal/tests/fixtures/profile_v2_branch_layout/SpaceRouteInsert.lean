-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpaceRouteSpec
import LeafEditProofs

namespace SpaceRoute
open Spec Dispatch LeafEdit EditRoute

theorem cache (p : Page) (page : Bytes) : Cache p page := by
  refine ⟨.done rfl rfl, .call rfl (.done rfl rfl), ?_⟩
  exact .jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl (.done rfl rfl))))))

theorem diff {a b : Nat} (lo : a < 2 ^ 63) (hi : b < 2 ^ 63) :
    representable (delta a b) :=
  ⟨Int.le_trans (Int.neg_le_neg (Int.le_of_lt (Int.ofNat_lt.mpr lo)))
    (Int.le_add_of_nonneg_left (Int.natCast_nonneg _)),
   Int.lt_of_le_of_lt (Int.sub_le_self _ (Int.natCast_nonneg _)) (Int.ofNat_lt.mpr hi)⟩

theorem replace : SpaceRoute.ReplaceLaw := by
  intro c s p xs page i v h hp index small new r len
  have hi : i < count page := by rw [(positions h hp).1]; exact index
  let ⟨_, _, lo, stop, cap⟩ := cuts_le h hp (Nat.le_succ _) hi
  have enough : len ≤ total c page := Nat.le_trans (Nat.sub_le _ _) stop
  have bytes := Nat.lt_of_le_of_lt cap small
  have oldFit := Nat.lt_of_le_of_lt enough bytes
  have base := Nat.lt_of_le_of_lt (Nat.sub_le (total c page) len) bytes
  have add : ¬2 ^ 64 ≤ total c page - len + v.length :=
    Nat.not_le_of_gt (Nat.add_lt_add base new)
  have free := Nat.lt_of_le_of_lt (Nat.sub_le page.length (total c page)) small
  refine ⟨cache p page, ?_, .check rfl (Nat.not_lt_of_ge lo) (.done rfl rfl)⟩
  refine .call rfl (.call rfl (.call rfl (.jump rfl (.call rfl ?_))))
  refine .check rfl (Nat.not_lt_of_ge cap) (.call rfl (.mapped rfl ?_))
  refine .jump rfl (.jump rfl (.check rfl new (.jump rfl ?_)))
  refine .check rfl oldFit (.jump rfl (.check rfl (fun bad => bad (diff oldFit new)) ?_))
  refine .call rfl (.trim [5, 12, 20, 26, 38] ?_)
  change Check _ _ 16 (pack [(5, .bytes v), (12, .word (page.length - total c page)),
    (20, .word len), (26, .signed (delta len v.length)),
    (38, .word (total c page))]) _
  refine .check rfl (Nat.not_lt_of_ge enough) (.jump rfl (.check rfl add (.jump rfl ?_)))
  by_cases ok : total c page - len + v.length < 4294967296
  · refine .no rfl (Nat.not_lt_of_ge (Nat.le_of_lt_succ ok))
      (.check rfl free (.jump rfl (.jump rfl (.done rfl ?_))))
    exact ⟨fun h => ⟨ok, h⟩, fun h => h.2⟩
  · refine .yes rfl (Nat.le_of_not_lt ok) (.jump rfl (.done rfl ?_))
    exact fun h => ok h.1

def slots (c : Config) (page : Bytes) (pair : Nat) :=
  pack [(3, width c.keyWidth), (4, width c.valueWidth), (7, reader c page),
    (29, .word (page.length - total c page)),
    (42, .fields [.word pair, .test (2 ^ 64 ≤ pair)])]

def grown (c : Config) (page : Bytes) (d : Nat) :=
  pack [(7, reader c page), (29, .word (page.length - total c page)), (37, .word d)]

theorem grow (c : Config) (page : Bytes) (pair : Nat)
    (bound : pair + extra c < 2 ^ 64) (ok : Prop)
    (rest : Check SpaceMir.body_0 ok 32 (grown c page (pair + extra c)) [used c page]) :
    Check SpaceMir.body_0 ok 20 (slots c page pair) [used c page] := by
  unfold extra at bound rest
  rw [← Nat.add_assoc] at bound rest
  have one := Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound)
  have both := Nat.not_le_of_gt bound
  cases c with
  | mk size kw vw lt =>
    cases kw <;> cases vw
    · refine .jump rfl (.jump rfl (.jump rfl (.check rfl one ?_)))
      refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      exact .check rfl both (.jump rfl (.trim [7, 29, 37] rest))
    · refine .jump rfl (.jump rfl (.jump rfl (.check rfl one ?_)))
      exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.trim [7, 29, 37] rest))))
    · refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))
      exact .jump rfl (.check rfl both (.jump rfl (.trim [7, 29, 37] rest)))
    · refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      exact .jump rfl (.jump rfl (.trim [7, 29, 37] rest))

def resume (p : Page) (c : Config) (page k v : Bytes) :=
  pack [(1, host p page), (3, width c.keyWidth), (4, width c.valueWidth),
    (5, .bytes k), (6, .bytes v), (7, reader c page)]

theorem bytes (c : Config) (p : Page) (page k v : Bytes) (i : Nat)
    (cap : total c page ≤ page.length) (small : page.length < 2 ^ 63)
    (limit : k.length + v.length ≤ 4026531840)
    (n : count page < 65535) (order : 0 < p.order → count page ≤ i) :
    Check SpaceMir.body_0 (sufficientInsert c p i k v page) 13
      (resume p c page k v) [query p page, used c page, used c page] := by
  let pair := k.length + v.length
  have ext : extra c ≤ 8 := by
    unfold extra
    have slot4 (w : Option Nat) : offsetBytes 1 w.isSome ≤ 4 := by
      cases w with
      | none => exact Nat.le_refl _
      | some _ => exact Nat.zero_le _
    exact Nat.add_le_add (slot4 _) (slot4 _)
  have fit : pair + extra c < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add limit ext) (by decide)
  have bound := Nat.lt_trans fit (by decide : 2 ^ 63 < 2 ^ 64)
  have pairOk := Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound)
  have add : ¬2 ^ 64 ≤ total c page + (pair + extra c) :=
    Nat.not_le_of_gt (Nat.add_lt_add (Nat.lt_of_le_of_lt cap small) fit)
  refine .call rfl (.jump rfl (.call rfl (.check rfl (Nat.not_lt_of_ge cap) ?_)))
  refine .jump rfl (.jump rfl (.check rfl pairOk
    (.trim [3, 4, 7, 29, 42] (grow c page pair bound _ ?_))))
  refine .call rfl (.check rfl add (.jump rfl ?_))
  by_cases ok : total c page + (pair + extra c) < 4294967296
  · refine .no rfl (Nat.not_lt_of_ge (Nat.le_of_lt_succ ok)) (.jump rfl (.done rfl ?_))
    exact ⟨fun h => ⟨n, order, ok, h⟩, fun h => h.2.2.2⟩
  · refine .yes rfl (Nat.le_of_not_lt ok) (.jump rfl (.jump rfl (.done rfl ?_)))
    exact fun h => ok h.2.2.1

theorem insert : SpaceRoute.InsertLaw := by
  intro c s p xs page i k v h hp _ small limit
  let ⟨_, last, cap, _⟩ := positions h hp
  have tail := bytes c p page k v i (Nat.le_trans (Nat.le_of_eq last) cap) small limit
  refine ⟨cache p page, ?_⟩
  unfold guard
  refine .call rfl (.call rfl (.call rfl (.jump rfl ?_)))
  by_cases n : count page < 65535
  · rw [ite_eq_left n]
    refine .no rfl (Nat.not_le_of_gt n) (.call rfl ?_)
    by_cases big : 0 < p.order
    · rw [ite_eq_left big]
      refine .yes rfl big (.call rfl ?_)
      by_cases before : i < count page
      · rw [ite_eq_left before]
        refine .yes rfl before (.jump rfl (.jump rfl (.done rfl ?_)))
        exact fun h => Nat.not_le_of_gt before (h.2.1 big)
      · rw [ite_eq_right before]
        exact .no rfl before (.jump rfl (.trim [1, 3, 4, 5, 6, 7]
          (tail n (fun _ => Nat.le_of_not_lt before))))
    · rw [ite_eq_right big]
      exact .no rfl big (.jump rfl (.trim [1, 3, 4, 5, 6, 7]
        (tail n (fun h => False.elim (big h)))))
  · rw [ite_eq_right n]
    refine .yes rfl (Nat.le_of_not_lt n) (.jump rfl (.jump rfl (.done rfl ?_)))
    exact fun h => n h.1

end SpaceRoute
