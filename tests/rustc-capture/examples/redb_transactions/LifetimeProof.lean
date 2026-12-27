-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Lifetime
import HistoryProof

namespace MVCC.Isolation

variable {M : Type} {a : Api M} {x y z : World M}
  {e : Event M} {es fs : List (Event M)}
  {i : Nat} {h : Handle} {s : Snapshot M}

theorem History.append (first : History a x es y) (second : History a y fs z) :
    History a x (es ++ fs) z := by
  induction second with
  | nil => rw [List.append_nil]; exact first
  | snoc _ step ih =>
    rw [← List.append_assoc]
    exact .snoc ih step

theorem Step.present (step : Step a x e y) (held : y.owns i h s) : ¬closes i h e := by
  intro drop
  cases step with
  | start | admin | inspect | change | finish => cases drop
  | read op =>
    cases op with
    | begin | failed | reject | attach | owned | answer => cases drop
    | @drop j g k atJ live =>
      let ⟨reg, atI, mem, _⟩ := held
      have eq : i = j := drop.1
      subst i
      have remaining := Readers.after_release (r := x.db.readers)
        (i := j) (g := g) (h := k) atI
      rw [remaining.2.1] at mem
      exact (Readers.remaining.mp mem).2 drop.2

theorem Across.back (past : Across a x es y)
    (before : i < x.db.readers.next) (old : h.name < x.db.readers.next)
    (held : y.owns i h s) : x.owns i h s := by
  let ⟨g, atI, member, same⟩ := held
  let ⟨_, prev, eq, _, earlier⟩ := past.earlier i g before atI
  exact ⟨_, prev, earlier h member old, eq.trans same⟩

-- Work backwards from a surviving name. No step could have killed
-- it, since re-creation would require a fresh name above the counter.
theorem History.noReuse (path : History a x es y) (laws : Laws a) (ok : Valid a x)
    (has : x.owns i h s) (held : y.owns i h s) : Remains i h es := by
  let ⟨g, atI, mem, _⟩ := has
  let ⟨past, _, _, user⟩ := ok.readers i g atI
  induction path with
  | nil => exact fun _ m => by cases m
  | snoc before step ih =>
    have result := before.verify laws ok
    have inc := result.2.1.growth
    have prev := (step.valid laws result.1).2.back
      (Nat.lt_of_lt_of_le past inc) (Nat.lt_of_lt_of_le (user h mem) inc) held
    intro e m
    cases List.mem_append.mp m with
    | inl old => exact ih prev _ old
    | inr last =>
      rw [(List.mem_cons.mp last).resolve_right List.not_mem_nil]
      exact step.present held

theorem History.lifetime (path : History a x es y) (laws : Laws a) (ok : Valid a x) :
    Lifetime a x es y := by
  have result := path.verify laws ok
  have across := result.2.1
  intro i h s has
  refine ⟨⟨path.noReuse laws ok has, across.onward _ _ _ has⟩, ?_⟩
  intro k t held
  let ⟨g, atI, _, same⟩ := has
  let ⟨next, after, _, later⟩ := held
  let ⟨old, prev, eq, frame, _⟩ := across.earlier i next (ok.readers i g atI).1 after
  have unchanged := (congrArg Registration.snap (Option.some.inj (prev.symm.trans atI)))
  have origin := eq.symm.trans (unchanged.trans same)
  rw [origin] at frame
  have pin : x.holds s := .inl (Readers.Has.holds has)
  have left := result.2.2.2.2 _ _ _ held
  have ts := later.symm.trans origin
  exact ⟨ts, frame.preserves ((ok.pins _ pin).backed.image.covered ok.sound.inventory),
    ts ▸ left.2⟩

theorem consume_snoc (xs : List Entry) (bs : List Bool) (b : Bool) :
    consume xs (bs ++ [b]) = consume xs bs ++ [answer xs bs b] := by
  induction bs generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append, consume, ih, consume]
    rfl

theorem Walk.record {l u rev xs} {g : Registration M} (bs : List Bool)
    (back : Bool) (atI : x.db.readers.active i = some g)
    (live : h ∈ g.users) (kind : h.kind = .range ∨ h.kind = .ownedRange)
    (seen : a.read x.store g.snap.root (.scan l u rev) (.rows xs)) :
    ∃ es, History a x es (yielded x i g h.kind back (answer xs bs back)) := by
  cases kind with
  | inl borrowed => rw [borrowed]; exact ⟨[], .nil⟩
  | inr owned =>
    rw [owned]
    cases eq : answer xs bs back with
    | none => exact ⟨[], .nil⟩
    | some e =>
      exact ⟨_, .snoc .nil (.read (.owned h (.row l u rev bs back e) atI live
        owned ⟨xs, seen, eq⟩))⟩

-- Every clone records the actual parent and child in the history.
-- The two physical stores need only agree below the acquisition root.
theorem Walk.fixed {l u rev bs out handle} (walk : Walk a x i l u rev bs out y handle)
    (laws : Laws a) (ok : Valid a x) (held : x.owns i h s) :
    (∃ es, History a x es y) ∧ out = consume (a.scan s.data l u rev) bs := by
  induction walk with
  | begin before opened => exact ⟨⟨_, before.snoc (.read opened)⟩, rfl⟩
  | clone _ between _ cloned _ ih =>
    let ⟨⟨_, first⟩, used⟩ := ih
    exact ⟨⟨_, (first.append between).snoc (.read cloned)⟩, used⟩
  | @next bs out prev es z owner g xs back earlier between _ atI live kind seen ih =>
    let ⟨_, receipt⟩ := Walk.record bs back atI live kind seen
    have has : z.owns i owner g.snap := ⟨_, atI, live, rfl⟩
    let ⟨⟨_, first⟩, used⟩ := ih
    have path := first.append between
    let ⟨same, _, read⟩ := (path.lifetime laws ok i h s held).2 owner g.snap has
    rw [same] at seen
    have eq : Answer.rows xs = .rows (a.scan s.data l u rev) :=
      ((read.2.1 _ _).mp seen).2
    have answers := Answer.rows.inj eq
    refine ⟨⟨_, path.append receipt⟩, ?_⟩
    rw [used, answers, consume_snoc]

theorem Reading.child {table child : Handle}
    (opened : Reading a x (.attach i table child) y) : ∃ u, y.owns i child u := by
  cases opened with
  | attach => exact ⟨_, _, Readers.write_here _ _, .head _, rfl⟩

theorem Walk.owner {l u rev bs out}
    (walk : Walk a x i l u rev bs out y h) : ∃ t, y.owns i h t := by
  cases walk with
  | begin _ opened => exact opened.child
  | clone _ _ _ copy => exact copy.child
  | @next bs _ _ _ z _ g xs back _ _ _ atI live kind _ =>
    have present : ∃ t, z.owns i h t := ⟨_, g, atI, live, rfl⟩
    cases kind with
    | inl borrowed => rw [borrowed]; exact present
    | inr owned =>
      rw [owned]
      cases answer xs bs back with
      | none => exact present
      | some => exact ⟨_, _, Readers.write_here _ _, .tail _ (.tail _ live), rfl⟩

theorem Valid.isolated (ok : Valid a x) (laws : Laws a) :
    Isolated a x x.current.user := by
  have made := Readers.installed ok.readers x.current.user
  have fresh := made.2.2.1
  refine ⟨Readers.opened _ _, made, ?_, ?_⟩
  · intro es y path
    have live := path.lifetime laws ok.acquire _ _ _ fresh
    refine ⟨live.1, ?_⟩
    intro h u held
    let ⟨eq, same, read⟩ := live.2 _ _ held
    subst u
    have found : a.present y.store x.current.user.root =
        a.present x.store x.current.user.root :=
      congrArg (fun result : Option Root => result.isSome = true)
        (laws.stable _ _ _ same.1)
    refine ⟨rfl, same, read, ?_, ?_⟩
    · intro k v
      rw [read.2.1, found, Api.expected, Answer.point.injEq]
    · intro l r rev xs
      rw [read.2.1, found, Api.expected, Answer.rows.injEq]
  · intro l r rev bs out y owner walk
    let ⟨⟨_, history⟩, result⟩ := walk.fixed laws ok.acquire fresh
    let ⟨_, here⟩ := walk.owner
    have eq := ((history.lifetime laws ok.acquire _ _ _ fresh).2 _ _ here).1
    exact ⟨⟨_, history⟩, eq ▸ here, result⟩

theorem isolationLaw : IsolationLaw := by
  intro M a x es y laws ok path
  have result := path.verify laws ok
  refine ⟨path.lifetime laws ok, ?_⟩
  rw [← result.2.2.2.1.visible]
  exact result.1.isolated laws

end MVCC.Isolation
