-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachKeys

namespace Update.Reach
open Spec TreeFlow TreeFlow.Repair TreeFlow.RemovePath TreeEdit PageLog BuilderBudget

def Saved : Reply → Prop
  | .branch b => Keys b.keys
  | _ => True

variable {c : Config} {d e : Directory} {s : Store} {w : Parent}
    {p : Page} {pick : Spec.Separator} {r u : Reply} {rs ts : List Request}
    {a : Parts} {z : Joined} {ps : List Page} {xs ys : List Entry}

private theorem finish (sub : Includes d e) (ok : Keys a.keys)
    (done : Finalize c d a u ts) :
    Finalize c e a u ts ∧ Writes ts ∧ Saved u := by
  cases done with
  | child x only => exact ⟨.child x only, trivial, trivial⟩
  | save under => exact ⟨.save under, trivial, ok⟩
  | build multi big g grant =>
    exact ⟨.build multi big g (sub.branch grant), ⟨oneBranch ok, trivial⟩, trivial⟩

private theorem keptKeys {ks : List Bytes} (j i : Nat) (ok : Keys ks) :
    Keys (exceptAt (fun _ k => k) j i ks) := by
  induction ks generalizing i with
  | nil => intro _ bad; cases bad
  | cons k ks ih =>
    have tail := ih (i + 1) fun _ mem => ok _ (.tail _ mem)
    rw [exceptAt]
    split
    · exact tail
    · exact cons (ok _ (.head _)) tail

private theorem redirects (a : Redirect) (ok : Keys a.a.ks) (own : Bool) (buf) :
    Writes (updates a own buf) := by
  apply Writes.append
  · unfold Redirect.requests
    split
    · exact trivial
    · split <;> exact ⟨oneBranch ok, trivial⟩
  · split
    · exact ⟨noPage, trivial⟩
    · exact trivial

private theorem dropChild (sub : Includes d e) (ok : Keys w.a.ks)
    (step : Local w p d r u ts) : Local w p e r u ts ∧ Writes ts ∧ Saved u := by
  cases step with
  | redirect q g own grant =>
    exact ⟨.redirect q g own (fun h => sub.storage (grant h)),
      redirects (patch w p q g) ok own _, trivial⟩
  | drop act =>
    have rest : Keys w.without.keys := keptKeys _ _ (first ok w.endKey)
    obtain ⟨next, writes, good⟩ := finish sub rest act
    exact ⟨.drop next, writes.append ⟨noPage, trivial⟩, good⟩

private theorem pair (b : Pair) (old : Keys b.p.a.ks) (peer : Keys b.ks)
    (new : Keys a.keys) : Keys (b.join a).keys := by
  have link : Small b.link := selected old b.p.low
  unfold Pair.join
  split
  · exact join new (cons link peer)
  · exact join peer (cons link new)

private theorem branches (sub : Includes d e) (ok : Keys a.keys)
    (grants : BranchGrants c d a z rs) :
    BranchGrants c e a z rs ∧ Writes rs ∧ Keys z.keys := by
  cases grants with
  | one small g grant =>
    exact ⟨.one small g (sub.branch grant), ⟨oneBranch ok, trivial⟩,
      fun _ h => by cases h⟩
  | two big g h left right =>
    exact ⟨.two big g h (sub.branch left) ((sub.add _).branch right),
      ⟨oneBranch (first ok _), oneBranch (rest ok _), trivial⟩,
      single (selected ok _)⟩

private theorem leaves (sub : Includes d e) (grants : LeafGrants c d xs z rs) :
    LeafGrants c e xs z rs ∧ Writes rs ∧ Keys z.keys := by
  cases grants with
  | one small g grant =>
    exact ⟨.one small g (sub.leaf grant), ⟨oneLeaf, trivial⟩, fun _ h => by cases h⟩
  | two big g h left right k ok =>
    exact ⟨.two big g h (sub.leaf left) ((sub.add _).leaf right) k ok,
      ⟨oneLeaf, oneLeaf, trivial⟩, single ok.2⟩

private theorem completedWrites (w : Parent) (build : Writes rs) (tail : Writes ts) :
    Writes (completed w rs ts) :=
  build.append (tail.append ⟨noPage, noPage, trivial⟩)

private theorem inner {b : Pair} (sub : Includes d e) (old : Keys b.p.a.ks)
    (peer : Keys b.ks) (carried : Saved r) (act : Inner b d r u ts) :
    Inner b e r u ts ∧ Writes ts ∧ Saved u := by
  cases act with
  | child x grants done =>
    have all := pair (a := Pair.root x) b old peer fun _ h => by cases h
    obtain ⟨fresh, writes, promoted⟩ := branches sub all grants
    obtain ⟨next, tail, out⟩ :=
      finish (sub.batch _) (newKeys (p := b.p) old promoted) done
    exact ⟨.child x fresh next, completedWrites b.p writes tail, out⟩
  | branch v grants done =>
    have all := pair (a := v) b old peer carried
    obtain ⟨fresh, writes, promoted⟩ := branches sub all grants
    obtain ⟨next, tail, out⟩ :=
      finish (sub.batch _) (newKeys (p := b.p) old promoted) done
    exact ⟨.branch v fresh next, completedWrites b.p writes tail, out⟩

private theorem near {l : Leaves} (sub : Includes d e) (old : Keys l.p.a.ks)
    (act : Repack pick l d xs ys u ts ps) :
    Repack pick l e xs ys u ts ps ∧ Writes ts ∧ Saved u := by
  cases act with
  | spare large buf space done =>
    obtain ⟨next, tail, out⟩ := finish (sub.add _) (a := l.exchanged) old done
    exact ⟨.spare large buf (sub.storage space) next,
      ⟨oneLeaf, tail.append ⟨noPage, trivial⟩⟩, out⟩
  | merge small first second order grants key done =>
    obtain ⟨fresh, writes, promoted⟩ := leaves sub grants
    obtain ⟨next, tail, out⟩ :=
      finish (sub.batch _) (newKeys (p := l.p) old promoted) done
    exact ⟨.merge small first second order fresh key next,
      completedWrites l.p writes tail, out⟩

theorem repair {base} (sub : Includes d e) (old : Keys w.a.ks)
    (carried : Saved r) (act : Apply pick w p base s d r u ts ps) :
    Apply pick w p (restrict base) s e r u ts ps ∧ Writes ts ∧ Saved u := by
  cases act with
  | simple localAct =>
    obtain ⟨simple, writes, out⟩ := dropChild sub old localAct
    exact ⟨.simple simple, writes, out⟩
  | inner page qs ks whereAt stored keys join =>
    obtain ⟨combined, writes, out⟩ :=
      inner (b := ⟨w, page, qs, ks⟩) sub old keys carried join
    exact ⟨.inner page qs ks (retained whereAt keys) stored keys combined, writes, out⟩
  | near j page entries whereAt stored neighbor =>
    obtain ⟨combined, writes, out⟩ :=
      near (l := neighbors w j page) sub old neighbor
    exact ⟨.near j page entries (retainedLeaf whereAt) stored combined, writes, out⟩

end Update.Reach
