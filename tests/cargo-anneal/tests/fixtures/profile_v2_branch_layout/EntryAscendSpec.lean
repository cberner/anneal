-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryInnerSpec
import EntryNearSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

-- Bind the captured paths to the same grants and finalization
-- requests as the recursive deletion. In particular the sibling
-- view must come from the original directory and page bytes.
inductive InsideRun (b : Bool) (a : Pair) (e : Directory) :
    Reply → Reply → List Request → Prop where
  | child (x : Child) {z rs u ts}
      (grants : BranchGrants a.p.c e (a.join (Pair.root x)) z rs)
      (finalize : Finalize a.p.c (final e rs) (a.p.rebuilt z) u ts)
      (run : Inside b a (a.start x) (Pair.root x) (singleton b a x) z u) :
    InsideRun b a e (.child x) u (completed a.p rs ts)
  | branch (v : Parts) {z rs u ts}
      (grants : BranchGrants a.p.c e (a.join v) z rs)
      (finalize : Finalize a.p.c (final e rs) (a.p.rebuilt z) u ts)
      (run : Inside b a (a.partialGroup v) v (group b a v) z u) :
    InsideRun b a e (.branch v) u (completed a.p rs ts)

inductive NearRun (b : Bool) (l : Leaves) (e : Directory)
    (xs ys : List Entry) : Reply → List Request → List Page → Prop where
  | spare (large : l.large) (buf : Bytes) {u ts}
      (finalize : Finalize l.c (PageLog.advance e
        ⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩) l.exchanged u ts)
      (run : Spared b l u) :
    NearRun b l e xs ys u
      (⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩ ::
        (ts ++ releases [l.p.parent])) [l.p.parent]
  | merge (small : ¬l.large) {z rs u ts}
      (grants : LeafGrants l.c e (together l xs ys) z rs)
      (finalize : Finalize l.c (final e rs) (l.p.rebuilt z) u ts)
      (run : Combined b l xs ys z u) :
    NearRun b l e xs ys u (completed l.p rs ts) (replaced l.p)

inductive Applied (b : Bool) (w : Parent) (p : Page)
    (d : Directory) (s : Store) (e : Directory) :
    Reply → Reply → List Request → List Page → Prop where
  | redirect (q : Page) (g : Rebuild.Grant) (own : Bool)
      (run : Updated b (patch w p q g) own) :
    Applied b w p d s e (.tree q) (.tree ((patch w p q g).returned own))
      (updates (patch w p q g) own g.buf) [w.parent]
  | drop {u ts} (finalize : Finalize w.c e w.without u ts)
      (run : Dropped b w u) :
    Applied b w p d s e .empty u (ts ++ releases [w.parent]) [w.parent]
  | inner (page : Bytes) (ps : List Page) (ks : List Bytes)
      (found : d (peer w) = some (.branch ps ks)) (saved : s (peer w) = some page)
      {r u ts} (run : InsideRun b ⟨w, page, ps, ks⟩ e r u ts) :
    Applied b w p d s e r u ts (replaced w)
  | near (j : Job) (page : Bytes) (ys : List Entry)
      (found : d (peer w) = some (.leaf ys)) (saved : s (peer w) = some page)
      (sel : (neighbors w j page).sel = j.sel)
      {u ts ps} (run : NearRun b (neighbors w j page) e j.xs ys u ts ps) :
    Applied b w p d s e (.leaf j) u ts ps

inductive Ascend (b : Bool) (j : Job) (d : Directory) (s : Store) :
    Driver.Search → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start : Ascend b j d s j.start [] j.reply j.immediate [j.a.p]
  | step (w : Parent) {t hs r rs ids u ts ps}
      (config : w.c = j.a.c) (openPage : Frame w d s t.p ids)
      (lower : Ascend b j d s t hs r rs ids)
      (ran : Applied b w t.p d s (final d rs) r u ts ps) :
    Ascend b j d s (above w t u) (hs ++ [save w u]) u (rs ++ ts) (ids ++ ps)

end Direct.Repair
