-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec
import Decode
import EntryRelease

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {s : Snapshot τ} {f : Feed.Supply}
    {k : Bytes} {v : Option Bytes} {root : Option Child} {n : Nat}

theorem Ready.start (ok : Ready db c s) {t} (tree : s.tree = some t) :
    Starts c s.directory (db.read s.version) s.height t ∧ Reach.Limits s.directory t := by
  have valid := ok.valid
  rw [tree] at valid
  have bound := ok.budget t tree
  exact ⟨⟨ok.pages, valid, bound.1⟩, bound.2⟩

theorem unchanged (ok : Ready db c s) :
    Reach.Ready c s.directory (db.read s.version) [] s.root := by
  refine ⟨db.read s.version, rfl, ?_, ok.pages, ?_⟩
  · intro τ a _ x input tracked
    refine ⟨⟨x, .nil x⟩, ?_⟩
    intro y run
    cases run
    exact ⟨input, tracked⟩
  intro x page
  unfold Snapshot.root at page
  cases t : s.tree with
  | none => rw [t] at page; cases page
  | some v =>
    rw [t] at page
    cases page
    obtain ⟨start, limits⟩ := ok.start t
    refine ⟨s.height, v, rfl, ?_, start, limits⟩
    rw [(Decode.law.2.2 _ _ _ _ start.2.1).1, ite_eq_left (Nat.lt_succ_self _)]

-- Directory readiness and map correctness may name different views.
-- Both must reconstruct the same page bytes at the returned root.
theorem continued {rs pending : List Request} {held y : τ} {owed}
    (contract : db.Contract c) (ok : Ready db c s)
    (written : Direct.Run db c s.version rs held)
    (prepared : Reach.Ready c s.directory (db.read s.version) (rs ++ pending) root)
    (charge : Deferred k (lookup k (rows s.tree)) owed pending)
    (paid : Direct.Run db c held pending y)
    (effect : Output fixed c cmp (db.read s.version) s.height s.tree k v
      (lookup k (rows s.tree)) (db.read y) root n) :
    Next fixed c cmp db s k v root n rs held owed y := by
  obtain ⟨store, _, settles, input, available⟩ := prepared
  obtain ⟨rfl, live⟩ := (settles _ db contract _ rfl ok.live).2 y (written.append paid)
  have ⟨height, tree, same, len, bound, _, change⟩ := effect
  let sum := match root with | none => 0 | some x => x.2
  let state : Snapshot τ :=
    ⟨y, final s.directory (rs ++ pending), height, tree, sum⟩
  refine ⟨pending, state, charge, paid, rfl, rfl, ?_, ?_, len, change.exactRows,
    effect⟩
  · change tree.map (fun t => (t.root, sum)) = root
    unfold sum
    cases tree <;> cases root <;> try cases same
    · rfl
    · exact congrArg some (Prod.ext (Option.some.inj same) rfl)
  refine ⟨live, input, change.valid, ?_, ?_⟩
  · rw [← len] at bound
    exact bound
  intro t atRoot
  change tree = some t at atRoot
  subst tree
  cases root with
  | none => cases same
  | some x =>
    obtain ⟨j, u, page, _, start, limits⟩ := available x rfl
    have eq : t.root = u.root := (Option.some.inj same).trans page.symm
    have decoded := (Decode.law.2.2 c (db.read y) height t change.valid).2
      j u start.2.1 eq
    cases decoded.2
    exact ⟨start.2.2, limits⟩

end Update.Table
