-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPathSpec
import SearchCall

namespace Direct.Path
open Spec Dispatch TreeFlow
open TreeFlow.Driver PlanDelete

variable {c : Config} {p : Page} {page key : Bytes} {i : Nat}
  {allow hit : Bool} {result : Data}

theorem forward (b leaf : Bool)
    (kind : page.head? = some (if leaf then 1 else 2)) :
    Forward b c p page key allow hit result leaf := by
  cases page with
  | nil => contradiction
  | cons x xs =>
    cases kind
    have pos := Nat.succ_pos xs.length
    cases leaf <;> cases b <;>
      exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.jump rfl
        (.done rfl rfl)))))

theorem repair (b : Bool) (a : Branch) (out : Data)
    (tagged : Returned result) (miss : hit = false → result = subtree p) :
    Handle b a i p page key allow hit result out := by
  cases hit with
  | false =>
    have eq := miss rfl
    subst result
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .call rfl (.done rfl rfl)))))))))))))))))))))
  | true =>
    obtain ⟨tag, args, eq⟩ := tagged
    subst result
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))))))))))))

theorem lookup (b : Bool) (s : Single) (own : Bool) :
    Lookup b s key allow own hit := by
  cases hit with
  | false =>
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.done rfl rfl))))))))))
  | true =>
    cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))))))))

open PageLog

theorem descend (b : Bool) (t : Search) {d : Directory} {s : Store}
    (opened : t.Open d s hit) (calls : t.Calls c key allow hit) :
    Walk b c key allow hit t ∧ Returned (t.report c allow hit) ∧
      (hit = false → t.report c allow hit = subtree t.p) := by
  induction t with
  | stop p bs xs i q own =>
    obtain ⟨_, read, _, _⟩ := calls
    refine ⟨⟨forward b true read.header.kind, lookup b _ own⟩, ?_, ?_⟩
    · cases hit
      · exact ⟨_, _, rfl⟩
      · exact cutResult ⟨c, p, bs, [i], q⟩ allow own (one i) _
    · intro miss
      subst hit
      rfl
  | frame p bs ps ks i t after ih =>
    obtain ⟨_, access, _, _, next⟩ := calls
    obtain ⟨_, _, _, read, _⟩ := access
    obtain ⟨_, _, _, child, reply⟩ := opened
    obtain ⟨lower, tag, keep⟩ := ih child next
    refine ⟨⟨forward b false read.fields.header.kind,
      repair b _ after tag keep, lower⟩, ?_, ?_⟩
    · cases hit
      · exact ⟨_, _, rfl⟩
      · exact reply rfl
    · intro miss
      subst hit
      rfl

end Direct.Path
