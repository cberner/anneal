-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SearchPathSpec

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

variable {c : Config} {p : Page} {page key value : Bytes} {n : Nat}
  {allow hit : Bool}

theorem insert (c : Config) (key value : Bytes) (old placed : Data) :
    Insert c key value old placed := by
  exact .call rfl (.done rfl rfl)

theorem remove (c : Config) (key : Bytes) (out : Data) : Delete c key out := by
  exact .call rfl (.done rfl rfl)

theorem empty (c : Config) (key : Bytes) (allow : Bool) : Empty c key allow := by
  exact .jump rfl (.jump rfl (.cut ⟨rfl, _, rfl, rfl⟩))

theorem changeRoot (c : Config) (p : Page) (key v : Bytes) (sum n : Nat) :
    Change c p key v sum n := by
  exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
    (.jump rfl (.call rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))

theorem root (sum : Nat) (ok : hit = true → 0 < n) (tag : Nat) (args : List Data) :
    Root c p page key sum n allow hit (.tagged tag args) := by
  cases hit with
  | false =>
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.cut ⟨rfl, rfl, _, rfl, rfl⟩)))))))))))))))
  | true =>
    have sub := Nat.not_lt_of_ge (ok rfl)
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl sub
      (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl ⟨rfl, rfl⟩)))))))))))))))

end TreeFlow.Driver

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

variable {c : Config} {p : Page} {page key : Bytes} {i : Nat} {d : Directory}
  {allow hit : Bool} {result : Data}

theorem forward (leaf : Bool)
    (kind : page.head? = some (if leaf then 1 else 2)) :
    Forward c p page key allow hit result leaf := by
  cases page with
  | nil => contradiction
  | cons x xs =>
    cases kind
    have pos := Nat.succ_pos xs.length
    cases leaf
    · exact .call rfl (.check rfl pos (.jump rfl (.call rfl
        (.jump rfl (.done rfl rfl)))))
    · exact .call rfl (.check rfl pos (.jump rfl (.call rfl
        (.jump rfl (.done rfl rfl)))))

theorem handle (a : Branch) (out : Data) (tagged : Returned result) :
    Handle a i p page key allow hit result out := by
  let ⟨tag, args, eq⟩ := tagged
  subst result
  cases hit with
  | false =>
    exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))))))))
  | true =>
    exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))))))))

theorem cutResult (a : Cut) (allow own : Bool) (sel : Data) (d : Disposition) :
    Returned (a.completed sel allow own d) := by
  unfold Cut.completed
  cases Cut.fast allow own d
  · cases d <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

end TreeFlow.Driver
