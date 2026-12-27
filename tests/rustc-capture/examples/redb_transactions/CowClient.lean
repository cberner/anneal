-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryProof
import PackingProof
import PageClient
import PublicationProof

namespace MVCC.Cow
open Pages Gates

-- After a non-durable commit the old writer's ledger does not
-- accompany the installed root into the next transaction. Even if
-- nobody has registered on it yet, its entire graph is read-only.
theorem pending {Map} (db : Database Map) (v : Version Map)
    (c : Scope) (s : Store) (h : Heap) (p : Nat)
    (includes : Includes { db with header := publish db.header v .deferred } c.roots)
    (phys : Physical c.size s) (covered : Covered c.links s c.roots)
    (run : Run c (begin c s) h) (reach : Reach c.links s (seed v.user.root) p) :
    h.store p = s p ∧ choose c h p .insertParent true = some .copy ∧
    choose c h p .descend true = some .copy ∧
    h.ledger.retire p = some .deferred := by
  have installed := (Publication.visible _ db.header v .deferred).1
  have result := snapshots _ _ _ _ _ includes phys covered run v.user
    (.inl (congrArg Version.user installed).symm)
  let ⟨defer, select⟩ := result.2 _ reach
  exact ⟨result.1.1 _ reach, select .insertParent true, select .descend true, defer⟩

-- A root and child both need copies. The child is also reachable
-- directly from another snapshot. The ancestor rewrite targets the
-- new parent, with no requirement that snapshots be disjoint.
theorem redirect {c : Scope} {s : Store} (phys : Physical c.size s)
    (cover : Covered c.links s c.roots) {root child a b : Nat}
    {old x y raw : Blob} (r : c.roots root) (shared : c.roots child)
    (read : s root = some old) {role : Role} (pointer : c.links 0 root old role child)
    (first : Fresh s a) (ax : Shape c.size a x)
    (second : Fresh (put s a (some x)) b) (by' : Shape c.size b y)
    (size : capacity c.size a = raw.length) :
    let i := reserve c (begin c s) a x
    let j := reserve c i b y
    let h := overwrite j a raw
    Safe c h ∧ Writable c h b ∧ h.store a = some raw ∧
    h.store root = some old ∧ h.store child = s child ∧
    Reach c.links h.store c.roots child := by
  intro i j h
  have initial := start c s phys cover
  have rootPath : Reach c.links s c.roots root := .root r
  have childPath : Reach c.links s c.roots child :=
    ⟨role, .child (.root r) read pointer⟩
  have one : Obtain c (begin c s) root .root true i a :=
    .copy ((decisions initial _ .root true).2.2 rootPath) a x first ax
  let ⟨run, ok, _⟩ := initial.obtain one
  have two : Obtain c i child .descend true j b :=
    .copy ((decisions ok _ .descend true).2.2 (.root shared)) b y second by'
  have all := initial.descend (.down (.root one) two raw size)
  have frame := (initial.run all.1).2
  exact ⟨all.2.1, all.2.2 _ (.head _), atPut _ _ _,
    (frame _ rootPath).trans read, frame _ childPath, frame.forward childPath⟩

-- Copying and then rewriting a packed leaf or branch cannot make
-- the old shared node immediately freeable. This holds even for a
-- single-entry subtree that is also the root of a retained reader.
theorem packShared {c : Scope} {h : Heap} {page grant : Nat}
    {buf copy changed : Blob} (s : Packing.Site) (ok : Safe c h)
    (shared : Reach c.links h.store c.roots page)
    (fresh : Fresh h.store grant) (shape : Shape c.size grant buf)
    (len : capacity c.size grant = copy.length)
    (size : capacity c.size grant = changed.length) :
    let i := overwrite (reserve c h grant buf) grant copy
    let j := overwrite i grant changed
    Writable c j grant ∧ j.store page = h.store page ∧
      Packing.disposition j.ledger page = some .deferred ∧ Step c j j := by
  intro i j
  have op := Packing.targetGrant s grant
  have writes : Packing.Writes c s grant (reserve c h grant buf) j :=
    .next (.next .nil op copy len) op changed size
  let ⟨_, safe, writable, _, _, keep⟩ := Packing.copy ok s grant buf j fresh shape writes
  let ⟨_, same, _, pin⟩ := keep page (ok.covered page shared)
  exact ⟨writable, same, pin shared, (Packing.retire safe page).2.2 (pin shared)⟩

namespace Callback

-- One-byte projection of the routed child. The nested operation can
-- update a shared directory leaf, or place the reserved entry on the
-- new side of a split. In both cases flush traverses the updated bytes.
def next : Directory.Lookup := fun _ raw => if raw = [1] then some 1 else none
def scope : Scope := ⟨1, 1, fun _ => 0, fun _ _ raw _ p => next [] raw = some p,
  fun _ => False⟩
def empty := begin scope (fun _ => none)
def held := reserve scope empty 0 [5]
def changed := overwrite held 0 [6]
def sibling := reserve scope changed 1 [7]
def split := reserve scope sibling 2 [1]

theorem initial : Safe scope empty := by
  apply start
  · refine ⟨by decide, fun _ _ e => (by cases e), ?_⟩
    intro _ _ live
    let ⟨_, bad⟩ := live
    cases bad
  · intro _ path
    let ⟨_, visit⟩ := path
    induction visit with
    | root bad => cases bad
    | child _ read => cases read

theorem reserved : Directory.Edits scope empty held [0] :=
  .alloc .nil 0 [5] (fun _ live => by
    let ⟨_, e⟩ := live
    cases e) ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩

theorem copied : Directory.Edits scope held changed [0] :=
  .insert .nil 0 [6] .insert true (.inl rfl) rfl rfl

theorem sameLeaf : Directory.Permission scope changed 0 := by
  have path : Directory.Flush scope next [] empty held changed 0 0 [0] [0] :=
    ⟨.leaf (raw := [5]) rfl rfl, .leaf (raw := [6]) rfl rfl,
     [0], [0], reserved, copied, fun _ m => m, fun _ m => .inl m⟩
  exact (path.granted initial).2.2.2.2.1

theorem onlyPage {p} (live : Live changed.store p) : p = 0 := by
  cases Nat.decEq p 0 with
  | isTrue eq => exact eq
  | isFalse ne =>
    let ⟨_, hit⟩ := live
    change put (put (fun _ => none) 0 (some [5])) 0 (some [6]) p = _ at hit
    rw [away _ _ ne, away _ _ ne] at hit
    cases hit

theorem reselect : Directory.Permission scope split 2 ∧
    Directory.child next [] [1] = some 1 ∧ Directory.Permission scope split 1 := by
  have fresh : Fresh changed.store 1 := by
    intro p live
    rw [onlyPage live]
    unfold Separate M1.separate
    decide
  have grant : Fresh sibling.store 2 := by
    intro p live
    cases Nat.decEq p 1 with
    | isTrue eq => subst p; unfold Separate M1.separate; decide
    | isFalse ne =>
      let ⟨_, hit⟩ := live
      have old : Live changed.store p := ⟨_, (away _ _ ne).symm.trans hit⟩
      rw [onlyPage old]
      unfold Separate M1.separate
      decide
  have edits : Directory.Edits scope held split [2, 1, 0] :=
    .alloc (.alloc copied 1 [7] fresh
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
      2 [1] grant ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩
  have path : Directory.Flush scope next [] empty held split 0 2 [0] [2, 1] := by
    refine ⟨.leaf (raw := [5]) rfl rfl,
      .branch (raw := [1]) rfl rfl (.leaf (raw := [7]) rfl rfl),
      [0], [2, 1, 0], reserved, edits, fun _ m => m, ?_⟩
    intro n m
    exact .inr (List.mem_append_left [0] m)
  have result := (path.granted initial).2.2.2.2
  exact ⟨result.1, result.2.2 2 [1] 1 (.head _) rfl rfl⟩

end Callback

end MVCC.Cow
