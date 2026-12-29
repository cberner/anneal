-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesSpec
import Init.Data.List.Lemmas

namespace Update.Descent.Charges
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {k : Bytes} {d : Subcall}
    {ys : List Data} {bills : List (List Request)}

-- Each transition contributes exactly once, even when two empty
-- groups are adjacent or one transition publishes several writes.
theorem order {e : Engine σ} {a : Adapter σ τ} {path : List (σ × σ)} :
    (groups fixed e a path).flatten = path.flatMap a.published := by
  induction path with
  | nil => rfl
  | cons x xs ih =>
    rw [groups, List.flatMap_cons, ← ih]
    split
    · rfl
    · cases groups fixed e a xs with
      | nil => rfl
      | cons y ys =>
        rw [prepend, List.flatten_cons, List.flatten_cons, List.append_assoc]

theorem later {bill : List Request} :
    total (bill :: bills) = total bills ++ bill := by
  rw [total, total, List.reverse_cons, List.flatten_append, List.flatten_cons]
  rw [List.flatten_nil, List.append_nil]

theorem noWrites (n : Nat) : total (List.replicate n []) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, later, ih]
    rfl

theorem all {e : Engine σ} {a : Adapter σ τ} {path : List (σ × σ)}
    (h : (groups fixed e a path).reverse = [] :: bills) :
    path.flatMap a.published = total bills := by
  rw [← order (fixed := fixed) (e := e)]
  have eq := congrArg List.reverse h
  rw [List.reverse_reverse] at eq
  rw [eq]
  exact (later (bill := [])).trans (List.append_nil _)

end Update.Descent.Charges
