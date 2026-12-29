-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceCollect
import Init.Data.List.Lemmas

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

-- Observe returns while following the original interpreter. An
-- unfinished group crosses checkpoints without being closed.
structure Ledger where
  slots : Row
  due : List Request
  closed : List (List Request)

def Ledger.start : Ledger := ⟨[], [], []⟩

def Ledger.sample (r : Ledger) (v : Option Data) : Sample :=
  ⟨r.slots, v, r.due :: r.closed⟩

def record (fixed : Bool) (e : Engine σ) (a : Adapter σ τ)
    (r : Ledger) (edge : σ × σ) : Ledger :=
  let due := r.due ++ a.published edge
  match capture fixed e a.abi edge with
  | some slot => ⟨slot :: r.slots, [], due :: r.closed⟩
  | none => ⟨r.slots, due, r.closed⟩

variable {fixed : Bool} {e : Engine σ} {a : Adapter σ τ}

private theorem counted (path : List (σ × σ)) (r : Ledger) (v : Option Data) :
    ∃ x xs, Charges.groups fixed e a path = x :: xs ∧
      (path.foldl (record fixed e a) r).sample v =
        ⟨(path.filterMap (capture fixed e a.abi)).reverse ++ r.slots,
          v, xs.reverse ++ (r.due ++ x) :: r.closed⟩ := by
  induction path generalizing r with
  | nil => exact ⟨[], [], rfl, by simp only [List.foldl_nil, List.filterMap_nil,
      List.reverse_nil, List.nil_append, List.append_nil, Ledger.sample]⟩
  | cons edge rest ih =>
    obtain ⟨x, xs, groups, done⟩ := ih (record fixed e a r edge)
    rw [List.foldl_cons, done, Charges.groups, groups, List.filterMap_cons]
    cases slot : capture fixed e a.abi edge with
    | none =>
      refine ⟨a.published edge ++ x, xs, rfl, ?_⟩
      simp only [record, slot, List.append_assoc]
    | some answer =>
      refine ⟨a.published edge, x :: xs, rfl, ?_⟩
      simp only [record, slot, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append]

-- The online record is the same reading of the completed path
-- as the pre-pop slot filter and the independent group splitter.
theorem observes {d : Subcall} {c : Config} {k : Bytes} {path : List (σ × σ)}
    {y : σ} {dst : Nat} {r : Ledger}
    (computed : path.foldl (record fixed e a) Ledger.start = r)
    (good : Sample.Valid fixed c k d (r.sample (a.abi.reg y dst))) :
    Charges.Observed fixed c k e a d path dst y := by
  obtain ⟨x, xs, groups, done⟩ := counted (fixed := fixed) (e := e) (a := a)
    path Ledger.start (a.abi.reg y dst)
  rw [computed] at done
  simp only [Ledger.start, List.append_nil, List.nil_append] at done
  rw [done] at good
  obtain ⟨ys, bs, slots, returned, windows, each⟩ := good
  refine ⟨ys, bs, slots, returned, ?_, each⟩
  rw [groups, List.reverse_cons]
  exact windows

end Update.Descent.Client
