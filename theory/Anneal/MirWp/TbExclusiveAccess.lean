-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveRoute

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

variable {tree : Tree} {r t : Nat} {F : Nat → Prop} {es : List MiriTagEntry}
  {P Q : MiriTagEntry → Prop}

structure Group (tree : Tree) (P : MiriTagEntry → Prop) (es : List MiriTagEntry) : Prop where
  tags : es.map MiriTagEntry.tag = tree.map MiriTopoNode.tag
  good : Every P es

theorem Group.present (g : Group tree P es) (live : Known tree t) :
    ∃ loc, miriFindTagEntry? t es = some ⟨t,loc⟩ ∧ P ⟨t,loc⟩ := by
  let ⟨e,found⟩ := find_present (key := MiriTagEntry.tag) (xs := es) (t := t)
    (by rw [g.tags]; exact live)
  let ⟨mem,same⟩ := find_sound found
  cases e with
  | mk k loc =>
    change k = t at same
    subst k
    exact ⟨loc,found,g.good _ mem⟩

theorem Group.replace (g : Group tree P es) (e : MiriTagEntry)
    (known : Known tree e.tag) (good : Q e) (rest : ∀ x, x.tag ≠ e.tag → P x → Q x) :
    Group tree Q (miriUpsertTagEntry e es) := by
  have item : e.tag ∈ es.map MiriTagEntry.tag := by rw [g.tags]; exact known
  refine ⟨(upsertTags e item).trans g.tags,?_⟩
  rw [upsert e item]
  refine g.good.map ?_
  intro x ok
  unfold update
  cases test : Nat.beq x.tag e.tag with
  | false =>
    refine rest x ?_ ok
    intro eq
    rw [eq,nat_beq_refl] at test
    cases test
  | true => exact good

def Unique (F : Nat → Prop) (e : MiriTagEntry) := F e.tag → e.loc.perm = .unique

def Pending (r p : Nat) (e : MiriTagEntry) :=
  (e.tag = r → e.loc.perm = .unique) ∧ (e.tag = p → e.loc.perm = .reservedFrz false)

private theorem local_access (t : Nat) (l : MiriLocState) (kind : MiriAccessKind)
    (prot : Bool)
    (good : l.perm = .unique ∨ kind = .write ∧ l.perm = .reservedFrz false) :
    ∃ next, miriPerformLocAccess t l kind .localAccess prot = .ok next ∧ next.perm = .unique := by
  cases l with
  | mk p seen cache =>
    cases good with
    | inl eq =>
      change p = .unique at eq
      subst p
      cases kind <;> cases prot <;> cases seen <;> exact ⟨_,rfl,rfl⟩
    | inr w =>
      let ⟨eq,init⟩ := w
      change p = .reservedFrz false at init
      subst p kind
      cases prot <;> cases seen <;> exact ⟨_,rfl,rfl⟩

private theorem external_access (t : Nat) (l : MiriLocState) (kind : MiriAccessKind) :
    ∃ next, miriPerformLocAccess t l kind .foreignAccess false = .ok next := by
  cases l with
  | mk p seen cache =>
    cases p <;> cases kind <;> exact ⟨_,rfl⟩

def Free (tree : Tree) (F : Nat → Prop) (prot : List Nat) :=
  ∀ t, Known tree t → ¬F t → miriNatListMem t prot = false

theorem free_none (tr : Tree) (focus : Nat → Prop) : Free tr focus [] :=
  fun _ _ _ => rfl

theorem free_one {q : Nat} (ok : Known tree q → F q) : Free tree F [q] := by
  intro t h out
  have ne : t ≠ q := by
    intro eq
    subst t
    exact out (ok h)
  change (false || Nat.beq t q) = false
  rw [no_beq ne]
  rfl

private theorem access {prot : List Nat} {ev : MiriTraversalEvent} {l : MiriLocState}
    (free : Free tree F prot) (item : Permit tree F ev)
    (ok : Unique F ⟨ev.tag,l⟩) (kind : MiriAccessKind) :
    ∃ next, miriPerformLocAccess ev.tag l kind ev.rel (miriNatListMem ev.tag prot) =
      .ok next ∧ Unique F ⟨ev.tag,next⟩ := by
  cases ev with
  | mk t rel =>
    cases rel with
    | localAccess =>
      let ⟨next,done,valid⟩ := local_access t l kind (miriNatListMem t prot)
        (.inl (ok (item.2.1 rfl)))
      exact ⟨next,done,fun _ => valid⟩
    | foreignAccess =>
      have out := item.2.2 rfl
      let ⟨next,done⟩ := external_access t l kind
      refine ⟨next,?_,fun bad => False.elim (out bad)⟩
      rw [free _ item.1 out]
      exact done

private theorem process {events : List MiriTraversalEvent} {prot : List Nat}
    (g : Group tree (Unique F) es) (free : Free tree F prot)
    (items : Every (Permit tree F) events) (kind : MiriAccessKind) (i n : Nat) :
    ∃ ys, miriProcessSegmentEvents prot kind ⟨i,n,es⟩ events = .ok ⟨i,n,ys⟩ ∧
      Group tree (Unique F) ys := by
  let inv := fun res : MiriTbResult MiriSegment =>
    ∃ ys, res = .ok ⟨i,n,ys⟩ ∧ Group tree (Unique F) ys
  unfold miriProcessSegmentEvents
  refine items.fold (inv := inv) ⟨_,rfl,g⟩ ?_
  intro s ev hs allowed
  let ⟨ys,ok,valid⟩ := hs
  subst s
  let ⟨loc,found,safe⟩ := valid.present allowed.1
  let ⟨next,done,good⟩ := access free allowed safe kind
  dsimp only
  rw [found]
  dsimp only
  rw [done]
  exact ⟨_,rfl,valid.replace _ allowed.1 good (fun _ _ h => h)⟩

theorem Group.activate {prot : List Nat} (g : Group tree P es) (top : Topology r tree)
    (known : Known tree t) (route : Route tree t F) (free : Free tree F prot)
    (kind : MiriAccessKind) (mode : MiriVisitMode) (i n : Nat)
    (self : ∀ l, P ⟨t,l⟩ → l.perm = .unique ∨ kind = .write ∧ l.perm = .reservedFrz false)
    (rest : ∀ e, e.tag ≠ t → P e → Unique F e) :
    ∃ ys, miriPerformSegmentAccess tree prot t kind mode ⟨i,n,es⟩ = .ok ⟨i,n,ys⟩ ∧
      Group tree (Unique F) ys := by
  let ⟨node,get⟩ := known.found
  let ⟨loc,found,own⟩ := g.present known
  let ⟨next,performed,safe⟩ := local_access t loc kind (miriNatListMem t prot) (self loc own)
  have after := g.replace ⟨t,next⟩ known (Q := Unique F) (fun _ => safe) rest
  let ⟨ys,done,valid⟩ := process after free (route ⟨i,n,es⟩ kind mode) kind i n
  refine ⟨ys,?_,valid⟩
  unfold miriPerformSegmentAccess
  dsimp only
  rw [get,found]
  dsimp only
  rw [performed]
  dsimp only
  rw [done,top.single]
  rfl

theorem Group.perform {prot : List Nat} (g : Group tree (Unique F) es)
    (top : Topology r tree) (known : Known tree t) (active : F t)
    (route : Route tree t F) (free : Free tree F prot)
    (kind : MiriAccessKind) (mode : MiriVisitMode) (i n : Nat) :
    ∃ ys, miriPerformSegmentAccess tree prot t kind mode ⟨i,n,es⟩ = .ok ⟨i,n,ys⟩ ∧
      Group tree (Unique F) ys :=
  g.activate top known route free kind mode i n (fun _ ok => .inl (ok active)) (fun _ _ h => h)

theorem Group.attach {p c : Nat} (g : Group tree (Unique F) es)
    (fresh : ¬Known tree c) (path : List Nat) (lim : MiriSifa) (loc : MiriLocState)
    (own : P ⟨c,loc⟩) (rest : ∀ x, x.tag ≠ c → Unique F x → P x) :
    Group (miriInsertChildTopo tree p c) P
      ((miriWeakenSegmentAncestors path lim ⟨0,8,es⟩).entries ++ [⟨c,loc⟩]) := by
  let weaken := fun e : MiriTagEntry =>
    if miriNatListMem e.tag path then { e with loc := { e.loc with
      sifa := miriSifaEnsureNoStrongerThan e.loc.sifa lim } } else e
  change Group _ P (es.map weaken ++ [⟨c,loc⟩])
  constructor
  · have same : ∀ xs : List MiriTagEntry,
        (xs.map weaken).map MiriTagEntry.tag = xs.map MiriTagEntry.tag := by
      intro es
      induction es with
      | nil => rfl
      | cons e xs ih =>
        rw [List.map_cons,List.map_cons,List.map_cons,ih]
        unfold weaken
        cases miriNatListMem e.tag path <;> rfl
    rw [map_append,insert_domain,same es,g.tags]
    rfl
  · refine Every.append ?_ (.cons own .nil)
    have old : Every (fun x : MiriTagEntry => x.tag ≠ c ∧ Unique F x) es := by
      intro x mem
      refine ⟨?_,g.good _ mem⟩
      intro eq
      apply fresh
      unfold Known
      rw [← g.tags,← eq]
      exact tag_member mem
    refine old.map ?_
    intro e h
    unfold weaken
    cases miriNatListMem e.tag path <;> exact rest _ h.1 h.2

end Exclusive
end Anneal.MirWp.ReadTree
