-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawLeafOne

namespace RedbWriters.One
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.Redb Anneal.Redb.Encode Captured

private def readByte : Bytes → Nat → UInt8
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => readByte xs i

private def window : Nat → (Nat → UInt8) → Bytes
  | 0, _ => []
  | n+1, f => f 0 :: window n (fun i => f (i+1))

private theorem splitWindow {xs : Bytes} {n : Nat} (size : n ≤ xs.length) :
    xs = window n (readByte xs) ++ xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => cases size
    | cons x xs =>
      exact congrArg (List.cons x) (ih (xs := xs) (Nat.le_of_succ_le_succ size))

private theorem split {xs : Bytes} (size : 14 ≤ xs.length) :
    ∃ (s : Image) (tail : Bytes), xs = fresh s ++ tail :=
  ⟨fun i => readByte xs i.val, xs.drop 14, splitWindow size⟩

private theorem input (k v : UInt8) : LeafInput variableWidth [([k],[v])] := by
  refine ⟨(by intro h; cases h), (by decide : 1 ≤ 65535), fun _ _ => ⟨True.intro, True.intro⟩, ?_⟩
  exact ⟨fun _ => (by decide : 13 < 4294967296), fun _ => (by decide : 14 < 4294967296)⟩

private theorem gap (ord : KeyOrder) (k : UInt8) : Gap ord [k] [] [] :=
  ⟨.nil, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem emptyTree (ord : KeyOrder) (source : Store) : ValidTree variableWidth ord source none [] :=
  rfl

/--
At the Rust boundary the writable allocation is exactly the fourteen
bytes the row needs. At the page-store boundary the rest of the page
is a disjoint suffix. No assumption on any byte of the allocated page.
The allocator and the copying of the builder into its caller slot are
outside the two MIR calls.
-/
theorem insert {source allocated p}
    (store : PhysicalStore variableWidth source)
    (alloc : PhysicalAllocation variableWidth source allocated p 14)
    (ord : KeyOrder) (k v : UInt8) :
    ∃ (s : Image) (tail : Bytes) (raw : Bytes) (final : Store),
      allocated p = some (fresh s ++ tail) ∧
      ValidEntryArgsTb body_1 (openPage s) ∧
      Returns create (openPage s) (builder 0) ⟨[placed 2 (initial s)]⟩ ∧
      ValidEntryArgsTb body_5 (push s k v) ∧
      Returns append (push s k v) .unit (frame 1 raw k v) ∧
      Written allocated final p (raw ++ tail) ∧
      decodePage variableWidth (raw ++ tail) = some (.leaf [([k],[v])]) ∧
      PhysicalStore variableWidth final ∧
      Rebuild variableWidth ord source final 0 [p] [] [p] [([k],[v])] ∧
      ∃ after : Mutation.Counted variableWidth ord final (some p) 1 [([k],[v])],
        Update (contents (emptyTree ord source)) (contents after.tree) [k] (some [v]) none := by
  let ⟨orig, live, len⟩ := alloc.1.2.2
  let ⟨s, tail, shape⟩ := split len
  have page : allocated p = some (fresh s ++ tail) := Eq.trans live (congrArg some shape)
  have write := wrote_prefix (next := complete s k v) page rfl
  have row := input k v
  refine ⟨s, tail, complete s k v, _, page, accepts_new s, created s, accepts_append s k v,
    appended s k v, write, read_leaf (s 1) tail row.count row.widths row.limits,
    (store.allocate alloc).write write, build_leaf alloc write row ?_, ?_⟩
  · exact .cons (fun _ h => by cases h) .nil
  · let ⟨tree, change⟩ := update_leaf (old := none) (new := some [v])
      (emptyTree ord allocated) (gap ord k) write row
    exact ⟨⟨tree, rfl, by decide⟩, change⟩

#print axioms insert

end RedbWriters.One
