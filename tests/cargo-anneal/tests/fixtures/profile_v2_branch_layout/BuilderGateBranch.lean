-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderGateSpec
import DispatchRequest
import DispatchChildren

namespace Dispatch.Gate
open Spec GateMir BranchBuild

theorem code : Code :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem count (c : Config) (n bytes : Nat) :
    let data := args c n bytes
    Test body_7 (data ++ [.word c.pageSize])
      [.call 9 data (.word (keyStart c n + bytes))] (fits c n bytes) := by
  refine .call rfl ?_
  by_cases ok : keyStart c n + bytes ≤ c.pageSize
  · refine .yes rfl ok (.jump rfl (.trim [15] ?_))
    change Path body_7 _ _ 4
      (pack [(15, if n ≤ 65535 then Data.tagged 0 [.word n] else .tagged 1 [.fields []])]) []
    by_cases fits : n ≤ 65535
    · rw [ite_eq_left fits]
      exact .jump rfl (.jump rfl (.done rfl ⟨ok, fits⟩))
    · rw [ite_eq_right fits]
      exact .jump rfl (.jump rfl (.done rfl (fun yes => fits yes.2)))
  · exact .no rfl ok (.jump rfl (.done rfl (fun yes => ok yes.1)))

theorem leafTest (c : Config) (n bytes : Nat) (word : n < 2^64)
    (fit : keyStart c n + bytes < 2^64) : LeafTest c n bytes := by
  refine ⟨measureLeaf _ _ _ word fit, count _ _ _, .call rfl ?_⟩
  by_cases size : keyStart c n + bytes ≤ c.pageSize
  · by_cases few : n ≤ 65535
    · have no : ¬split c n bytes :=
        fun yes => yes.2.elim (Nat.not_lt_of_ge size) (Nat.not_lt_of_ge few)
      exact .yes rfl ⟨size, few⟩ (.jump rfl (.done rfl no))
    have wide := Nat.lt_of_not_le few
    exact .no rfl (fun yes => few yes.2) (.jump rfl
      (.done rfl ⟨fun many => ⟨many, .inr wide⟩, fun both => both.1⟩))
  have large := Nat.lt_of_not_le size
  exact .no rfl (fun yes => size yes.1) (.jump rfl
    (.done rfl ⟨fun many => ⟨many, .inl large⟩, fun both => both.1⟩))

theorem leaf (c : Config) (xs : List Entry) (_word : xs.length < 2^64)
    (fit : leafSize c xs < 2^64) : Leaf c xs := by
  have h := Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit)
  unfold Leaf Trace
  have len : (xs.map pair).length = xs.length := List.length_map _
  rw [← len]
  exact .jump rfl (.check rfl h (.call rfl (.call rfl (.done rfl rfl))))

theorem capacity (c : Config) (a : BranchArgs) (width : a.w = c.keyWidth) :
    Test body_3 [a.input] [request a, pageSize c]
      (splitBranch c a.ks.length a.ks.flatten.length) := by
  unfold splitBranch request size Test
  rw [← width, ← a.sizes.2]
  refine .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl ?_))))
  by_cases large : c.pageSize < branchSize a.keys.length a.ks.flatten.length a.w.isSome
  · refine .yes rfl large (.jump rfl (.jump rfl (.jump rfl (.done rfl ?_))))
    exact ⟨fun n => ⟨n, .inl large⟩, fun h => h.1⟩
  refine .no rfl large ?_
  by_cases many : 65535 < a.keys.length
  · refine .yes rfl many (.jump rfl (.jump rfl (.done rfl ?_)))
    exact ⟨fun n => ⟨n, .inr many⟩, fun h => h.1⟩
  exact .no rfl many (.jump rfl (.done rfl (fun h => h.2.elim large many)))

theorem branch (c : Config) (a : BranchArgs) (width : a.w = c.keyWidth)
    (fit : size a < 2^64) : Branch c a := by
  refine ⟨branchRequest _ _ _ fit, ?_, capacity c a width, ?_, ?_⟩
  · unfold Trace request size
    rw [← a.sizes.2]
    exact .jump rfl (.call rfl (.done rfl rfl))
  · intro p eq
    have one := a.sizes.1.trans (congrArg List.length eq)
    have first : a.nodes[0]? = some (child p (a.sums 0)) := by
      rw [BranchArgs.nodes, eq]
      rfl
    have stop : ¬1 < a.nodes.length := by rw [one, List.length_singleton]; decide
    exact .jump rfl (.no rfl stop (.index rfl first (.jump rfl (.done rfl rfl))))
  · intro more
    rw [← a.sizes.1] at more
    exact .jump rfl (.yes rfl more (.jump rfl (.done rfl rfl)))

theorem law : Law := ⟨code, fun _ => .done rfl rfl, leafTest, leaf, branch⟩

end Dispatch.Gate
