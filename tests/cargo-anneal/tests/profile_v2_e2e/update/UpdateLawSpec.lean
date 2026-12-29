-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardInsertSpec
import GuardPublishSpec
import ReadbackSpec

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

-- The wrapper carries four values through the constructor. In the
-- controller projection the first is passed by mutable reference and
-- the zero-sized borrow witness is erased. Inspect the cell it names.
def Enter (op : Data) (s : Regs) :=
  ∃ before pages freed tracking,
    op = .fields [before, pages, freed, tracking, unit, unit, witness] ∧
    s 1 = some (.fields [.alias 1000, pages, freed, tracking, unit, unit, unit]) ∧
    Direct.load s ⟨1, [.field 0, .deref]⟩ = some before

def Output (fixed : Bool) (c : Config) (cmp : Compare)
    (s : Store) (h : Nat) (before : Option View)
    (k : Bytes) (value prior : Option Bytes)
    (db : Store) (after : Option Child) (n : Nat) :=
  ∃ level root,
    root.map View.root = after.map Prod.fst ∧ (rows root).length = n ∧
    n < 2 ^ 64 ∧ Count fixed (RemovePath.endRoot n after) n ∧
    Change c cmp s h before k value prior db level root

-- Empty and nonempty insertions have different controller paths.
-- The input supplies storage, ownership and separator decisions.
-- All old values and the contents of the new tree are conclusions.
def InsertLaw (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Spec.Separator) (b : Direct.Instance) :=
  (∀ d s q buf k v, RemovePath.Inputs c d s → Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    let rs := [Grow.singleton q buf k v]
    Enter (operation c absent) (initial c (.bytes k) (.bytes v) absent) ∧
    Direct.create b c q k v (written c buf k v) ∧
    Inserted fixed c absent k v absent ∧
    Public.Insert fixed c b absent (present (header q 999 1)) k v absent ∧
    Direct.Backed c d s rs [] fun db =>
      Output fixed c cmp s 0 none k (some v) none db
        (some (q, BitVec.ofNat 128 999)) 1) ∧
  ∀ d s h t (a : Source) (r : Result) rs ids x ts,
    Starts c d s h t → a.c = c → a.p = t.root →
    Put pick d s a true r rs ids → Cascade.Root c r (final d rs) x ts →
    let n := t.rows.length
    let before := present (header a.p a.sum.toNat n)
    let old := lookup a.k t.rows
    let writes := rs ++ ts
    Enter (operation c before) (initial c (.bytes a.k) (.bytes a.v) before) ∧
    Path fixed c cmp d s a.k old (Replacement c a.k a.v) a.p ids ∧
    Cascade.Traversed d s a true r rs ids ∧
    Direct.Path.Routed (!fixed) d s a true r rs ids ∧
    Direct.Rise.Written (!fixed) d s a true r rs ids ∧
    Direct.promote b { a with n := n } r x ∧
    r.saved = saved old ∧ r.inserted = guard 0 ∧
    Inserted fixed c before a.k a.v r.saved ∧
    (b.code = Direct.Calls.insertCode →
      Guard.Inserted fixed b d s a r rs ids x n old) ∧
    Direct.Backed c d s writes ids fun db =>
      Output fixed c cmp s h (some t) a.k (some a.v) old db
        (some x) (r.length n)

-- Body selection follows the caller's representation. A serialized
-- key can have fixed width without using the word ABI.
def Searched (fixed : Bool) (c : Config) (key : Bytes) (allow hit : Bool)
    (t : Driver.Search) (res : Data) :=
  t.Calls c key allow hit ∧ Direct.Path.Walk (!fixed) c key allow hit t ∧
    t.report c allow hit = res

def deletion (c : Config) (key : Bytes) (before : Data) :=
  Enter (operation c before) (Driver.initial c key true before)

-- A successful search that misses the key cannot change the page
-- store or root. A hit supplies a one-slot job and successful repair
-- grants. The last store in Output includes a pending edit on drop.
def DeleteLaw (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Spec.Separator) (b : Direct.Instance) :=
  (∀ k, Point.typed fixed k →
    deletion c k absent ∧ Direct.empty b c k true ∧
    Update.Removed fixed c absent k absent ∧
    Public.Remove fixed c b absent absent k absent ∧
    ∀ s, Output fixed c cmp s 0 none k none none s none 0) ∧
  (∀ d s h v (t : Driver.Search) k (sum : BitVec 128),
    Starts c d s h v → Point.typed fixed k → t.p = v.root →
    t.Open d s false → Selected cmp k false t →
    let n := v.rows.length
    let before := present (header t.p sum.toNat n)
    deletion c k before ∧
    Searched fixed c k true false t (subtree t.p) ∧
    Path fixed c cmp d s k none (releaseAt c t) t.p (visits t) ∧
    Direct.miss b c t.p t.image k sum.toNat n true ∧
    Update.Removed fixed c before k absent ∧
    Public.Remove fixed c b before before k absent ∧
    Output fixed c cmp s h (some v) k none none s (some (t.p, sum)) n) ∧
  ∀ (j : RemovePath.Job) d s h v (t : Driver.Search) hs r rs ids
    (sum : BitVec 128) root ts k,
    Starts c d s h v → Point.typed fixed k → j.a.c = c → t.p = v.root →
    j.single = true → j.allow = true → Selected cmp k true t →
    Erase pick j d s t hs r rs ids → RemovePath.Install c (final d rs) r root ts →
    let before := rs ++ ts
    let writes := before ++ j.pending
    let n := v.rows.length
    let start := present (header t.p sum.toNat n)
    let old := lookup k v.rows
    deletion c k start ∧ RemovePath.Checked j d s t hs r rs ids ∧
    Searched fixed c k true true t r.arg ∧
    Direct.CutPath.FoundFor (!fixed) c true t ∧
    Direct.Repair.Ascend (!fixed) j d s t hs r rs ids ∧
    Path fixed c cmp d s k old (Removal c j.a.q j.own) t.p (visits t) ∧
    Direct.remove b c t.p t.image k sum.toNat n true r.arg
      (RemovePath.endRoot (n - 1) root) ∧
    Direct.Publish.Writes (!fixed) c (n - 1) r root ∧
    Driver.found true = saved old ∧ Update.Removed fixed c start k (saved old) ∧
    Verified c d s before ∧ (j.delayed = true → Untouched before j.a.p) ∧
    Direct.Backed c d s writes ids fun db =>
      Guard.Published c j d s before db ∧
      (b.code = Direct.Calls.deleteCode → TreeCheck.Preserve c pick →
        Guard.Deleted fixed b c t k sum.toNat n r.arg (RemovePath.endRoot (n - 1) root)
          j old) ∧
      Output fixed c cmp s h (some v) k none old db root (n - 1)

-- The search precondition above always has a witness. No edit,
-- allocator or assumption on the value of lookup is needed.
def Selection (c : Config) (cmp : Compare) :=
  ∀ d s h v, Starts c d s h v → ∀ k, ∃ (t : Driver.Search) (hit : Bool),
    t.p = v.root ∧ t.Open d s hit ∧ Selected cmp k hit t ∧
    (lookup k v.rows).isSome = hit

def Law (fixed : Bool) (c : Config) (cmp : Compare) (pick : Spec.Separator)
    (ins del : Direct.Instance) :=
  (Selection c cmp ∧ OldReads fixed c cmp ∧ Readback.Law fixed c cmp) ∧
  InsertLaw fixed c cmp pick ins ∧ DeleteLaw fixed c cmp pick del

end Update
