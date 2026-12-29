-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.


prelude
import GuardRemoveSpec
import GuardExit
import Public
import EntryPath
import EntryUnique

namespace Update.Guard
open Spec Dispatch TreeFlow Driver PlanDelete

variable {c : Config} {p : Page} {page key : Bytes} {i : Nat}
  {own : Bool} {result g : Data}

theorem pass (b leaf : Bool)
    (kind : page.head? = some (if leaf then 1 else 2)) :
    Pass b leaf c p page key result g := by
  cases page with
  | nil => contradiction
  | cons x xs =>
    cases kind
    have pos := Nat.succ_pos xs.length
    cases leaf <;> cases b <;>
      exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.jump rfl
        (.done rfl rfl)))))

theorem branch (b : Bool) (a : Branch) (out : Data)
    (tagged : Driver.Returned result) :
    AtBranch b a i p page key result out g := by
    obtain ⟨tag, args, eq⟩ := tagged
    subst result
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))))))))))))

theorem atTip (b : Bool) (s : Single) :
    AtTip b s key own g := by
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))))))))

theorem bubble (b : Bool) (t : Search) {d : PageLog.Directory} {s : Store}
    (opened : t.Open d s true) (calls : t.Calls c key true true) :
    Bubble b c key g t := by
  induction t with
  | stop p bs xs i q holds =>
    obtain ⟨_, read, _, _⟩ := calls
    exact ⟨pass b true read.header.kind, atTip b _⟩
  | frame p bs ps ks i t after ih =>
    obtain ⟨_, access, _, _, next⟩ := calls
    obtain ⟨_, _, _, read, _⟩ := access
    have child := opened.2.2.2.1
    have tag := (Direct.Path.descend b t child next).2.1
    exact ⟨pass b false read.fields.header.kind, branch b _ after tag, ih child next⟩

theorem forwarded {b : Direct.Instance} (code : b.code = Direct.Calls.deleteCode)
    (t : Search) (sum n : Nat) (res root : Data) (positive : ¬n < 1)
    (wrote : ∃ events, Finish.Write c res (n - 1) events root) :
    Forwarded b c t key sum n res root g := by
  apply Direct.returns
  rw [code]
  exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
    .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
    .check rfl positive (.finish rfl rfl wrote (.jump rfl (.jump rfl (
    .jump rfl (.jump rfl (.done rfl)))))))))))))))))

theorem drops {j : RemovePath.Job} (slot : j.a.ids = [i])
    (fixed : Bool) (c : Config) (v : Bytes) :
    Drops fixed c (payload c j.a.p j.a.page i v (source j)) j i := by
  unfold Drops source RemovePath.Job.pending
  cases ready : j.delayed with
  | true =>
    refine ⟨delayed _ _ _ _ _ _, ?_⟩
    rw [slot, ite_eq_left rfl]
  | false =>
    refine ⟨quiet fixed c j.a.p j.a.page i v _ ?_, rfl⟩
    cases j.own <;> intro h <;> cases h

end Update.Guard
