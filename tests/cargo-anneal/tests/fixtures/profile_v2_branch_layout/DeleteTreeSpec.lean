-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEditSpec

namespace TreeEdit
open Spec TreeFlow PageLog TreeFlow.Repair TreeFlow.RemovePath
open BuilderBudget

-- Only repacking leaves can call the key separator during deletion.
-- Joining branches uses the intervening key from the old parent.
def JoinedKeys (pick : Separator) (xs : List Entry) : Joined → Prop
  | .one _ => True
  | .two _ k _ => Boundary pick (left xs) (right xs) k

inductive Repack (pick : Separator) (l : Leaves) (e : Directory)
    (xs ys : List Entry) : Reply → List Request → List Page → Prop where
  | spare (large : l.large) (buf : Bytes)
      (space : Storage l.c e l.q buf (keyStart l.c l.cut.kept + l.cut.bytes))
      {u ts} (finish : Finalize l.c (PageLog.advance e
        ⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩) l.exchanged u ts) :
    Repack pick l e xs ys u
      (⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩ ::
        (ts ++ releases [l.p.parent])) [l.p.parent]
  | merge (small : ¬l.large) (first : Pairs xs) (second : Pairs ys)
      (order : ordered l.c (l.union xs ys)) {z rs u ts}
      (grants : LeafGrants l.c e (together l xs ys) z rs)
      (key : JoinedKeys pick (together l xs ys) z)
      (finish : Finalize l.c (final e rs) (l.p.rebuilt z) u ts) :
    Repack pick l e xs ys u (completed l.p rs ts) (replaced l.p)

inductive Apply (pick : Separator) (w : Parent) (p : Page)
    (d : Directory) (s : Store) (e : Directory) :
    Reply → Reply → List Request → List Page → Prop where
  | simple {r u ts} (act : Local w p e r u ts) :
    Apply pick w p d s e r u ts [w.parent]
  | inner (page : Bytes) (ps : List Page) (ks : List Bytes)
      (whereAt : d (peer w) = some (.branch ps ks))
      (saved : s (peer w) = some page) (keys : Keys ks)
      {r u ts} (act : Inner ⟨w, page, ps, ks⟩ e r u ts) :
    Apply pick w p d s e r u ts (replaced w)
  | near (j : Job) (page : Bytes) (ys : List Entry)
      (whereAt : d (peer w) = some (.leaf ys)) (saved : s (peer w) = some page)
      {u ts ps} (act : Repack pick (neighbors w j page) e j.xs ys u ts ps) :
    Apply pick w p d s e (.leaf j) u ts ps

inductive Erase (pick : Separator) (j : Job) (d : Directory) (s : Store) :
    Driver.Search → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start (op : j.Open d s) :
    Erase pick j d s j.start [] j.reply j.immediate [j.a.p]
  | step (w : Parent) {t hs r rs ids u ts ps}
      (config : w.c = j.a.c) (openPage : Frame w d s t.p ids)
      (lower : Erase pick j d s t hs r rs ids)
      (action : Apply pick w t.p d s (final d rs) r u ts ps) :
    Erase pick j d s (above w t u) (hs ++ [save w u]) u (rs ++ ts) (ids ++ ps)

-- The search callback supplies the leaf and indices. Removing a key is
-- the singleton case. A bulk removal has the same parent return types.
def Removed (j : Job) (xs ys : List Entry) :=
  ∃ l r, xs = l ++ j.xs ++ r ∧ ys = l ++ j.a.survivorsOf j.xs ++ r

def After (c : Config) (d : Directory) (s : Store) (h : Nat)
    (ys : List Entry) : Option Child → Prop
  | none => h = 0 ∧ ys = []
  | some x => ∃ k, (k = h ∨ k + 1 = h) ∧ Stored c d s k x.1 ys

-- The old value must survive every parent update and root install
-- while its guard is live. Apply the pending erase on guard drop.
def Delete (c : Config) (pick : Separator) : Prop :=
  ∀ (j : Job) d s h v (t : Driver.Search) hs r rs ids sum root ts,
    Starts c d s h v → j.a.c = c → t.p = v.root →
    h < 2 ^ 64 →
    Erase pick j d s t hs r rs ids → Install c (final d rs) r root ts →
    let before := rs ++ ts
    let writes := before ++ j.pending
    Checked j d s t hs r rs ids ∧ Calls j t hs v.rows.length sum r ∧
    (∀ p, p ∈ ids → p ∈ v.pages) ∧
    (∃ es, Finish.Write c r.arg (v.rows.length - j.n) es
      (endRoot (v.rows.length - j.n) root)) ∧
    Verified c d s before ∧ (j.delayed = true → Untouched before j.a.p) ∧
    Commit c d s writes ids fun db =>
      ∃ ys, Removed j v.rows ys ∧ ys.length + j.n = v.rows.length ∧
        After c (final d writes) db h ys root

-- An absent root and a failed search both return without a write.
def Miss (c : Config) : Prop :=
  (∀ key allow, Driver.Empty c key allow) ∧
  ∀ d s h v (t : Driver.Search) key allow sum,
    Starts c d s h v → t.p = v.root → t.Open d s false →
    t.Calls c key allow false ∧
    Driver.Root c t.p t.image key sum v.rows.length allow false
      (TreeFlow.subtree t.p) ∧ Stored c d s h t.p v.rows

end TreeEdit
