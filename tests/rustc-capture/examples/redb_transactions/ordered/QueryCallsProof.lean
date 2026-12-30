-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueryCallsClient
import OrderedTreesProof

namespace MVCC.QueryCalls
open Isolation PublicMap OrderedCalls OrderedTrees TreeStorage

variable {f : File} {s : Store} {r table : Root} {q : Query} {a : Answer}

theorem lookup (reader : Reader f) {out : Option Root} (seen : Lookup f s r out) :
    (api f).resolve s r = out := by
  obtain ⟨n, dir, req, raw, held, run, result⟩ := seen
  exact (((reader.directory s r n dir held).2 req).2 raw run).symm.trans result

theorem complete (xs ys : List Entry)
    (out : (consume xs (List.replicate (ys.length + 1) false)).map some =
      (ys.map some ++ [none]).map some) : ys = xs := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases out
  | cons y ys ih =>
    cases xs with
    | nil => rw [List.replicate_succ, consume, List.map_cons] at out; cases out
    | cons x xs =>
      rw [List.replicate_succ, consume, List.map_cons] at out
      have pair : some (some x) = some (some y) ∧
          (consume xs (List.replicate (ys.length + 1) false)).map some =
            (ys.map some ++ [none]).map some := List.cons.inj out
      rw [ih xs pair.2, Option.some.inj (Option.some.inj pair.1)]

theorem actual (reader : Reader f) (result : Returned f s table q a) :
    ∃ xs, Tree f s table xs ∧ a = (api f).expected xs q := by
  cases result with
  | @point n v req k raw reply stored get seen =>
    obtain ⟨_, correct, only⟩ := (reader.table s table n v _ stored rfl).calls.point k req
    rw [(only raw).mp get] at seen
    exact ⟨_, ⟨n, v, stored, rfl⟩, congrArg Answer.point (Option.some.inj
      (seen.symm.trans correct))⟩
  | @scan n v lo hi rev raw xs stored lower upper range seen =>
    obtain ⟨_, correct, only⟩ := (reader.table s table n v _ stored rfl).calls.bounds
      lo hi lower upper rev (List.replicate (xs.length + 1) false)
    rw [(only raw).mp range] at seen
    exact ⟨_, ⟨n, v, stored, rfl⟩, congrArg Answer.rows
      (complete _ xs (correct.symm.trans seen))⟩

theorem answerOf (reader : Reader f) (openTable : Lookup f s r (some table))
    {xs : Rows} (tree : Tree f s table xs) (q : Query) :
    (api f).read s r q ((api f).expected xs q) := by
  have atRoot := lookup reader openTable
  refine ⟨by rw [Api.present, atRoot]; rfl, ?_⟩
  rw [atRoot]
  exact (laws f).observe s table xs tree q

theorem reply (reader : Reader f) (call : Reply f s r q a) : (api f).read s r q a := by
  obtain ⟨_, found, result⟩ := call
  obtain ⟨_, tree, eq⟩ := actual reader result
  rw [eq]
  exact answerOf reader found tree q

theorem yielded (reader : Reader f) (op : Take) (call : Yield f s r op) :
    op.observed ((api f).read s r) := by
  cases op with
  | otherGet | otherRow | group | item => exact trivial
  | get k v => exact reply reader call
  | row lo hi rev bs back item =>
    obtain ⟨u, n, v, raw, found, held, lower, upper, range, seen⟩ := call
    obtain ⟨_, correct, only⟩ := (reader.table s u n v _ held rfl).calls.bounds
      lo hi lower upper rev (bs ++ [back])
    rw [(only _).mp range, correct, consume_snoc, List.map_append,
      List.map_singleton, List.getLast?_concat] at seen
    exact ⟨scan (DirectoryMap.rows v) lo hi rev,
      answerOf reader found ⟨_, _, held, rfl⟩ (.scan lo hi rev),
      Option.some.inj (Option.some.inj seen)⟩

theorem law (readers : OrderedTrees.Law) : Law := by
  intro f s r
  have known := readers.2 f
  refine ⟨fun _ => lookup known, ?_, fun _ _ => reply known, yielded known⟩
  intro table xs q a tree call
  obtain ⟨_, other, seen⟩ := actual known call
  rw [unique tree other]
  exact seen

end MVCC.QueryCalls
