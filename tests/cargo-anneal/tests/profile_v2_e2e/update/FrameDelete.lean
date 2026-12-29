-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameDeleteSpec
import FrameStack
import DeleteTreeSpec

namespace Update.Frame
open Spec Dispatch TreeFlow Driver PlanDelete Direct.Path

variable {b : Bool} {c : Config} {g : Data} {s : Single} {own : Bool}
  {key : Bytes}

private theorem guards {i r out}
    (path : Direct.CutPath.guards g b s own out i r) :
    Determines (Direct.CutPath.erase b) i r (tailCalls g b s own) out := by
  cases own
  · exact skip path fun _ _ start => forward start fun _ _ saved =>
      primitive .retire saved fun _ _ rest => run rest
  · exact primitive .tracker path fun _ _ start => forward start fun _ _ saved =>
      skip saved fun _ _ rest => run rest

theorem cut (hit : Direct.CutPath.HitWith g b s true own) :
    (singleStart g b s own).serves (Direct.CutPath.erase b)
      (singleAnswer s own g) := by
  have path := hit.2.2
  unfold Direct.CutPath.Route at path
  unfold Start.serves singleStart
  dsimp only at path ⊢
  cases fast : Cut.fast true own s.a.choice with
  | false =>
    rw [fast] at path
    exact forward path fun _ _ rest => guards rest
  | true =>
    rw [fast] at path
    exact run path

variable {body : Trusted.MirAst.Body} {start : Start} {v : Data}
  {ps : List Code}

private theorem addFrame (trace : start.serves body v)
    (ran : ∃ xs, Reports ps xs) :
    ∃ frames, Stacked body start ps frames ∧ Answers frames v := by
  obtain ⟨acts, es, unique⟩ := trace
  exact ⟨_, rfl, answer (replay (start := start) es unique) ran⟩

private theorem via {leaf p bs}
    (trace : start.serves (if leaf then eraseLeaf b else eraseBranch b) v)
    (passage : (pass b leaf c p bs key v).serves (deletion b) v)
    (ran : ∃ xs, Reports ps xs) :
    ∃ chain, ReturnVia b leaf c p bs key start ps chain ∧ Answers chain v := by
  obtain ⟨layer, lower, done⟩ := addFrame trace ran
  obtain ⟨chain, top, outer⟩ := addFrame passage done.1
  exact ⟨chain, ⟨layer, v, lower, done, top⟩, outer⟩

theorem erased {pick d db j i t hs u rs ids}
    (path : TreeEdit.Erase pick j d db t hs u rs ids)
    (slot : j.a.ids = [i])
    (hit : Direct.CutPath.HitWith g b ⟨c, j.a.p, j.a.page, i, j.a.q⟩ true j.own)
    (bubble : Guard.Bubble b c key g t) :
    Deletion b true c key g t (t.report c true true) := by
  induction path with
  | start op =>
    unfold RemovePath.Job.start at bubble ⊢
    rw [slot] at bubble ⊢
    obtain ⟨child, inner, called⟩ := addFrame (cut hit) (ps := []) ⟨[], trivial⟩
    let s : Single := ⟨c, j.a.p, j.a.page, i, j.a.q⟩
    obtain ⟨chain, layers, result⟩ := via (b := b) (leaf := true) (c := c)
      (key := key) (p := s.p) (bs := s.page)
      (start := atLeaf b true s key (singleAnswer s j.own g))
      (v := Guard.reply (s.a.completed (one s.i) true j.own s.a.choice) g)
      (run bubble.2) (run bubble.1) called.1
    exact ⟨chain, ⟨child, And.intro inner called, layers⟩, result⟩
  | @step w t _ _ _ _ u _ _ _ _ _ _ ih =>
    obtain ⟨child, inner, called⟩ := ih bubble.2.2
    obtain ⟨chain, layers, result⟩ := via (b := b) (leaf := false)
      (c := c) (key := key) (p := w.parent) (bs := w.a.page)
      (start := atBranch b true ⟨c, w.parent, w.a.page, w.a.ps, w.a.ks⟩ w.i t
        key (Guard.reply (t.report c true true) g) u.arg)
      (v := Guard.reply u.arg g) (run bubble.2.1) (run bubble.1) called.1
    exact ⟨chain, ⟨child, inner, called, layers⟩, result⟩

theorem missed {t} (walk : Walk b c key true false t) :
    Deletion b false c key absent t (t.report c true false) := by
  induction t with
  | stop p bs xs i q holds =>
    let s : Single := ⟨c, p, bs, i, q⟩
    obtain ⟨chain, layers, result⟩ := via (b := b) (leaf := true) (c := c)
      (key := key) (p := p) (bs := bs) (ps := [])
      (start := atLeaf b false s key (singleAnswer s holds absent))
      (v := Driver.answer (subtree p) false)
      (run walk.2) (run walk.1) ⟨[], trivial⟩
    exact ⟨chain, ⟨[], rfl, layers⟩, result⟩
  | frame p bs ps ks i t after ih =>
    obtain ⟨child, inner, called⟩ := ih walk.2.2
    obtain ⟨chain, layers, result⟩ := via (b := b) (leaf := false)
      (c := c) (key := key) (p := p) (bs := bs)
      (start := atBranch b false ⟨c, p, bs, ps, ks⟩ i t key
        (Driver.answer (t.report c true false) false) after)
      (v := Driver.answer (subtree p) false)
      (run walk.2.1) (run walk.1) called.1
    exact ⟨chain, ⟨child, inner, called, layers⟩, result⟩

private theorem connect {leaf p bs chain} {build : Data → Start}
    {lower : List Data → Prop}
    (path : ReturnVia b leaf c p bs key start ps chain)
    (feeds : ∀ ys, Reports ps ys ↔ lower ys)
    (agree : ∀ ys, Reports ps ys → build (ys.head?.getD unit) = start) :
    ∀ zs, Reports chain zs ↔ pair b leaf c p bs key build lower zs := by
  obtain ⟨layer, out, head, answer, top⟩ := path
  subst chain
  subst layer
  intro zs
  cases zs with
  | nil => exact Iff.rfl
  | cons x rest =>
    cases rest with
    | nil =>
      constructor
      · exact fun h => False.elim h.2
      · exact fun h => False.elim h
    | cons y ys =>
      have delivered : Executes
          ⟨if leaf then eraseLeaf b else eraseBranch b, start⟩ y →
          Reports ps ys → y = out := fun ran below =>
        Option.some.inj (answer.2 (y :: ys) ⟨ran, below⟩)
      rw [Reports, Reports]
      rw [pair]
      constructor
      · rintro ⟨outer, inner, below⟩
        rw [agree ys below, delivered inner below]
        have same := delivered inner below
        subst y
        exact ⟨(feeds _).mp below, inner, outer⟩
      · rintro ⟨sent, inner, outer⟩
        have below := (feeds _).mpr sent
        rw [agree ys below] at inner
        have same := delivered inner below
        subst y
        exact ⟨outer, inner, below⟩

theorem connected {hit t} (path : CutCalls b hit c key g t ps) :
    ∀ ys, Reports ps ys ↔ forwarded b hit c key g t ys := by
  induction t generalizing ps with
  | stop p bs xs i q own =>
    obtain ⟨child, below, upper⟩ := path
    rw [forwarded]
    apply connect upper
    · cases hit with
      | false =>
        have eq : child = [] := below
        subst child
        intro ys
        cases ys with
        | nil => exact ⟨fun _ => rfl, fun _ => trivial⟩
        | cons _ _ => exact ⟨fun bad => False.elim bad, fun h => by cases h⟩
      | true =>
        obtain ⟨eq, _⟩ := below
        subst child
        intro ys
        cases ys with
        | nil => exact Iff.rfl
        | cons y ys =>
          cases ys with
          | nil => exact ⟨fun ran => ran.1, fun ran => ⟨ran, trivial⟩⟩
          | cons _ _ => exact ⟨fun ran => False.elim ran.2, fun bad => False.elim bad⟩
    · intro ys delivered
      cases hit with
      | false => rfl
      | true =>
        rw [below.2.2 ys delivered]
        rfl
  | frame p bs children ks i t after ih =>
    obtain ⟨child, down, answer, upper⟩ := path
    rw [forwarded]
    apply connect upper (ih down)
    intro ys ran
    rw [answer.2 ys ran]
    rfl

end Update.Frame
