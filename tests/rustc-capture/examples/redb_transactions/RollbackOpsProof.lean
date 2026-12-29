-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollbackOpsClient
import WriterAbortProof

namespace MVCC.RollbackOps
open Reclaim MemoryOps Pages FileSpace

variable {c : Config} {now id : Nat} {h : Work} {x y : State} {xs : List Nat}
  {r : Cancellation.Input}

theorem Free.aligned (path : Free h x xs y)
    (ok : Sound c now id h) (link : Aligned c h x)
    (empty : PageTracking.entries x.user = [])
    (once : xs.Nodup) (owned : ∀ p, p ∈ xs → p ∈ h.ledger.members) :
    Aligned c (undo h xs) y := by
  induction path with
  | nil => exact link
  | @cons h x p bits pool ps y give listed _ ih =>
    have mem := owned p (.head _)
    let ⟨bits', m⟩ := link.shards
    have hit : (Shards.remove x.privateSet p).1 = true :=
      (m.shardHas p).trans (List.contains_iff_mem.mpr mem)
    have op : Call c h x (h.free p) (x.freed p bits pool x.user) (some p) :=
      .free (data := false) p hit rfl (fun _ => empty ▸ List.not_mem_nil)
        ⟨give.walk .nil, listed⟩
    let ⟨next, action, _⟩ := op.refine ok link
    let ⟨away, rest⟩ := List.nodup_cons.mp once
    refine ih ((Actions.snoc .nil (action none)).effect ok).1 next empty rest ?_
    intro q found
    exact (remove_iff _).mpr ⟨owned q (.tail _ found), fun eq => away (eq ▸ found)⟩

theorem restored (op : Restore h x xs y) (ok : Sound c now id h)
    (link : Aligned c h x) :
    xs.Nodup ∧ (∀ p, p ∈ xs → p ∈ h.ledger.members) ∧
      RolledBack c now id h xs ∧ Aligned c (undo h xs) y := by
  let ⟨set, policy, z, reset, order, path, eq⟩ := op
  let ⟨_, unique, members, empty⟩ :=
    (PageTracking.law.2 _ _ link.tracker).1 (set, policy) (.inl reset)
  have once := order.nodup_iff.mpr unique
  have own : ∀ p, p ∈ xs → p ∈ h.ledger.members :=
    fun p mem => members p (order.mem_iff.mp mem)
  have zero : PageTracking.entries policy = [] := empty
  have tracks : PageTracking.Tracks policy h.ledger.members := by
    rw [PageTracking.Tracks, zero]
    exact ⟨.nil, fun _ h => by cases h⟩
  have next := path.aligned ok ⟨link.hash, link.blocks, link.contents,
    link.shards, tracks⟩ zero once own
  subst y
  exact ⟨once, own, ok.roll once own, next.hash, next.blocks, next.contents,
    next.shards, next.tracker⟩

theorem pools (h : Work) (xs : List Nat) :
    (undo h xs).disk.arena.pool = (xs.map page).reverse ++ h.disk.arena.pool := by
  induction xs generalizing h with
  | nil => rfl
  | cons p ps ih =>
    rw [undo, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

theorem exchange (h : Work) {xs ys : List Nat} (order : xs.Perm ys) :
    (undo h xs).disk.arena.store = (undo h ys).disk.arena.store ∧
    (undo h xs).disk.arena.pool.Perm (undo h ys).disk.arena.pool := by
  constructor
  · funext p
    by_cases hit : p ∈ xs
    · exact ((undo_pages h xs).2.1 p hit).1.trans
        ((undo_pages h ys).2.1 p (order.mem_iff.mp hit)).1.symm
    · exact ((undo_pages h xs).2.2.1 p hit).trans
        ((undo_pages h ys).2.2.1 p (fun he => hit (order.mem_iff.mpr he))).symm
  · rw [pools, pools]
    exact ((List.reverse_perm _).trans ((order.map page).trans
      (List.reverse_perm _).symm)).append_right _

theorem choice (h : Work) (r : Cancellation.Input) :
    result h r = if r.io then h.disk else (undo h h.ledger.members).disk := by
  cases r with
  | mk cause io resize =>
    cases io <;> cases cause <;> cases resize with
    | none => rfl
    | some v => cases v <;> rfl

theorem adjusted {z} (ok : Sound c now id h) (link : Aligned c h z)
    (move : Adjust r h.disk z y) :
    Buddy.Prepare h.disk.arena.store h.disk.arena.pool y.free ∧
    BitmapPool.Lists y.bitmap y.free := by
  have same (bits : y.bitmap = z.bitmap) (pool : y.free = z.free) :
      Buddy.Prepare h.disk.arena.store h.disk.arena.pool y.free ∧
        BitmapPool.Lists y.bitmap y.free := by
    rw [bits, pool]
    exact ⟨link.blocks, link.contents⟩
  unfold Adjust at move
  generalize r.resize = changeAt at move
  cases changeAt with
  | none => exact same move.1 move.2
  | some failed =>
    cases failed with
    | true => exact same move.1 move.2
    | false =>
      have valid := link.ready ok
      obtain ⟨_, _, cut⟩ := move.cut
      have path := cut.matching link.contents valid.2 move.bits
      exact ⟨.trans link.blocks path, move.bits.1⟩

theorem afterTake {z : State} (ok : Sound c now id h) (link : Aligned c h x)
    (order : xs.Perm (Shards.take x.privateSet).1)
    (release : Free h { x with user := .ignore } xs z) :
    Sound c now id (undo h xs) ∧ Aligned c (undo h xs) z := by
  have perm := order.trans (link.decisions ok).1
  have start : Aligned c h { x with user := .ignore } :=
    ⟨link.hash, link.blocks, link.contents, link.shards, PageTracking.ignored _⟩
  have unique := perm.nodup_iff.mpr ok.accurate.1
  have own : ∀ p, p ∈ xs → p ∈ h.ledger.members := fun _ => perm.mem_iff.mp
  exact ⟨(ok.roll unique own).2.1.1, release.aligned ok start rfl unique own⟩

theorem unwind (run : Unwind h x r xs y) (ok : Sound c now id h)
    (link : Aligned c h x) :
    Aligned c (Work.start (result h r) id) y := by
  have perm := run.1.trans (link.decisions ok).1
  have endState := run.2
  rw [choice]
  cases io : r.io <;> rw [io] at endState
  · let ⟨z, release, growth, eq⟩ := endState
    obtain ⟨final, next⟩ := afterTake ok link run.1 release
    let ⟨blocks, contents⟩ := adjusted final next growth
    let ⟨same, reorder⟩ := exchange h perm
    rw [same] at blocks
    rw [eq]
    exact ⟨link.hash, .trans (.reorder reorder.symm) blocks, contents,
      ⟨_, Shards.initial id⟩, PageTracking.ignored _⟩
  · change y = discard x at endState
    rw [endState]
    exact ⟨link.hash, link.blocks, link.contents, ⟨_, Shards.initial id⟩,
      PageTracking.ignored _⟩

-- A merge consumes exactly the buddy bit and contributes the parent.
-- Work in physical positions so neither block order nor list order
-- can create or hide a free page.
namespace SpaceProof
open Pages Buddy BitmapOps BitmapPool

variable {a b : Grid} {p : M1.Page} {r i : Nat}

theorem parts (g j d) :
    contains (whole g j d) r i ↔ contains (left g j d) r i ∨ contains (right g j d) r i := by
  have eq := start_eq g j d
  have last := stop_eq g j d
  have cut : (left g j d).stop = (right g j d).start := rfl
  constructor
  · rintro ⟨reg, lo, hi⟩
    cases Nat.lt_or_ge i (left g j d).stop with
    | inl h => exact .inl ⟨reg, eq.symm ▸ lo, h⟩
    | inr h => exact .inr ⟨reg, cut ▸ h, last.symm ▸ hi⟩
  · rintro (⟨reg, lo, hi⟩ | ⟨reg, lo, hi⟩)
    · have upper := Nat.lt_trans hi (show (left g j d).stop < (right g j d).stop from
        positive (right g j d))
      exact ⟨reg, eq ▸ lo, last ▸ upper⟩
    · have lower := Nat.le_trans (Nat.le_of_lt (positive (left g j d))) lo
      exact ⟨reg, eq ▸ lower, last ▸ hi⟩

theorem combined :
    contains (parent p) r i ↔ contains p r i ∨ contains (buddy p) r i := by
  have both := parts (r := r) (i := i) p.region (parent p).index p.order
  rcases pair p with h | h
  · rw [← h.1, ← h.2] at both
    exact both
  · rw [← h.1, ← h.2] at both
    exact both.trans or_comm

def openAt (a : Grid) (r i : Nat) :=
  ∃ q, used a q = false ∧ contains q r i

theorem recorded {pool} (ls : Lists a pool) :
    unused pool r i ↔ openAt a r i := by
  exact ⟨fun ⟨q, mem, inQ⟩ => ⟨q, (ls q).mpr mem, inQ⟩,
    fun ⟨q, bit, inQ⟩ => ⟨q, (ls q).mp bit, inQ⟩⟩

theorem cleared : openAt (BitmapOps.put a p false) r i ↔ openAt a r i ∨ contains p r i := by
  constructor
  · rintro ⟨q, bit, inQ⟩
    cases comparePage q p with
    | inl eq => exact .inr (eq ▸ inQ)
    | inr ne => rw [different _ _ _ _ ne] at bit; exact .inl ⟨q, bit, inQ⟩
  · rintro (⟨q, bit, inQ⟩ | here)
    · refine ⟨q, ?_, inQ⟩
      cases comparePage q p with
      | inl eq => subst q; exact same _ _ _
      | inr ne => exact (different _ _ _ _ ne).trans bit
    · exact ⟨p, same _ _ _, here⟩

theorem marked (free : used a p = false) :
    openAt (BitmapOps.put a p true) r i ∨ contains p r i ↔ openAt a r i := by
  constructor
  · rintro (⟨q, bit, inQ⟩ | here)
    · cases comparePage q p with
      | inl eq => subst q; rw [same] at bit; cases bit
      | inr ne => rw [different _ _ _ _ ne] at bit; exact ⟨q, bit, inQ⟩
    · exact ⟨p, free, here⟩
  · rintro ⟨q, bit, inQ⟩
    cases comparePage q p with
    | inl eq => exact .inr (eq ▸ inQ)
    | inr ne => exact .inl ⟨q, (different _ _ _ _ ne).trans bit, inQ⟩

theorem release (give : Give a p b) : openAt b r i ↔ openAt a r i ∨ contains p r i := by
  induction give with
  | clear => exact cleared
  | @merge a p b free _ ih =>
    have swap : contains p r i ∨ contains (buddy p) r i ↔
        contains (buddy p) r i ∨ contains p r i := or_comm
    rw [ih, combined, swap, ← or_assoc, marked free]

theorem drain (path : Free h x xs y) (listed : Lists x.bitmap x.free) (g j) :
    unused y.free g j ↔ returned x xs g j := by
  induction path with
  | nil => simp [returned]
  | @cons h x p bits pool ps y give out _ ih =>
    rw [ih out.1]
    change (unused pool g j ∨ _) ↔ _
    rw [recorded out.1, release give, ← recorded listed]
    unfold returned
    rw [or_assoc]
    exact or_congr Iff.rfl (by simp)

variable {s : Store} {pool : Pool} {region lo hi : Nat}

theorem touched (first : Reserve a p b) :
    openAt a r i ↔ openAt b r i ∨ contains p r i := by
  induction first with
  | mark free => exact (marked free).symm
  | @split _ q _ _ ih =>
    rw [ih, cleared, combined, or_assoc]
    exact or_congr Iff.rfl or_comm

theorem disjoint {q : M1.Page} (apart : M1.separate p q)
    (hp : contains p r i) (hq : contains q r i) : False := by
  rcases apart with ne | left | right
  · exact ne (hp.1.trans hq.1.symm)
  · exact Nat.not_le_of_lt hp.2.2 (Nat.le_trans left hq.2.1)
  · exact Nat.not_le_of_lt hq.2.2 (Nat.le_trans right hp.2.1)

theorem point (first : Reserve a p b) (listed : Lists a pool) (ok : Buddy.Available s pool) :
    openAt b r i ↔ openAt a r i ∧ ¬contains p r i := by
  obtain ⟨_, bits, path⟩ := first.prepare listed ok
  rw [touched first]
  constructor
  · rintro ⟨q, hit, inside⟩
    have apart := (Buddy.cons.mp (ok.prepare path)).2.1 q ((bits q).mp hit)
    exact ⟨.inl ⟨q, hit, inside⟩, fun h => disjoint apart h inside⟩
  · exact fun h => h.1.resolve_right h.2

theorem effect (run : Remove region lo hi a b) (listed : Lists a pool)
    (ok : Buddy.Available s pool) :
    lo ≤ hi ∧ (openAt b r i ↔ openAt a r i ∧ ¬FileSpace.removed region lo hi r i) := by
  induction run generalizing pool with
  | endAt =>
    exact ⟨Nat.le_refl _, fun h => ⟨h, fun bad => Nat.not_le_of_lt bad.2.2 bad.2.1⟩,
      fun h => h.1⟩
  | @more q _ _ _ _ same first _ ih =>
    obtain ⟨_, bits, path⟩ := first.prepare listed ok
    obtain ⟨le, later⟩ := ih bits (Buddy.cons.mp (ok.prepare path)).2.2
    have start := Nat.le_of_lt (Pages.positive q)
    refine ⟨Nat.le_trans start le, ?_⟩
    rw [later, point first listed ok]
    constructor
    · rintro ⟨⟨hit, head⟩, tail⟩
      refine ⟨hit, ?_⟩
      rintro ⟨eq, low, high⟩
      rcases Nat.lt_or_ge i q.stop with lt | ge
      · exact head ⟨same.trans eq, low, lt⟩
      · exact tail ⟨eq, ge, high⟩
    · rintro ⟨hit, no⟩
      exact ⟨⟨hit, fun h => no ⟨same.symm.trans h.1, h.2.1,
        Nat.lt_of_lt_of_le h.2.2 le⟩⟩,
        fun h => no ⟨h.1, Nat.le_trans start h.2.1, h.2.2⟩⟩

theorem retains {d : Disk} {last width : Nat} {out : Pool}
    (cut : Cut d a b last width) (listed : Lists a pool)
    (ok : Available d.arena.store pool) (bits : Lists b out) :
    unused out r i ↔ unused pool r i ∧ (r < last ∨ r = last ∧ i < width) := by
  obtain ⟨mid, high, drop, bound, path⟩ := cut.steps
  obtain ⟨_, ls, step⟩ := drop.prepare (s := d.arena.store) listed
  rw [recorded bits, recorded listed, (effect path ls (ok.prepare step)).2]
  constructor
  · rintro ⟨⟨q, free, loc⟩, keep⟩
    obtain ⟨hit, stop⟩ := (drop _).mp free
    refine ⟨⟨q, hit, loc⟩, ?_⟩
    rw [loc.1] at stop
    rcases Nat.lt_or_eq_of_le stop with earlier | here
    · exact .inl earlier
    have room := Nat.lt_of_lt_of_le loc.2.2 (bound q hit (loc.1.trans here))
    exact .inr ⟨here, Nat.lt_of_not_ge (fun low => keep ⟨here.symm, low, room⟩)⟩
  · rintro ⟨⟨q, free, loc⟩, keep⟩
    have small : r ≤ last := keep.elim Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)
    refine ⟨⟨q, (drop _).mpr ⟨free, loc.1.symm ▸ small⟩, loc⟩, ?_⟩
    rintro ⟨same, low, _⟩
    exact keep.elim (fun earlier => Nat.ne_of_lt earlier same.symm)
      (fun left => Nat.not_le_of_lt left.2 low)

end SpaceProof

theorem restoredSpace (op : Restore h x xs y) (link : Aligned c h x) (g j) :
    unused y.free g j ↔ returned x xs g j := by
  obtain ⟨_, _, z, _, _, path, rfl⟩ := op
  exact SpaceProof.drain path link.contents g j

theorem unwindSpace (ok : Sound c now id h) (op : Unwind h x r xs y) (link : Aligned c h x) :
    Space r (undo h xs).disk x xs y := by
  have effect := op.2
  unfold Space
  split
  next bad =>
    rw [bad] at effect
    change y = discard x at effect
    rw [effect]
    exact ⟨rfl, rfl⟩
  next good =>
    rw [ite_eq_right good] at effect
    obtain ⟨z, path, adjust, _⟩ := effect
    have freed := SpaceProof.drain path link.contents
    have same (eq : y.free = z.free) : ∀ g j, unused y.free g j ↔ returned x xs g j := by
      rw [eq]
      exact freed
    unfold Adjust at adjust
    generalize r.resize = changed at adjust ⊢
    cases changed with
    | none => exact same adjust.2
    | some failed =>
      cases failed with
      | true => exact same adjust.2
      | false =>
        obtain ⟨last, width, cut⟩ := adjust.cut
        obtain ⟨final, aligned⟩ := afterTake ok link op.1 path
        exact ⟨last, width, cut.live, fun g j =>
          (SpaceProof.retains cut aligned.contents (aligned.ready final).2 adjust.bits.1).trans
            (and_congr (freed g j) Iff.rfl)⟩

theorem law : Law := by
  intro c now id h x ok link
  refine ⟨?_, ?_⟩
  · intro ps z restore
    obtain ⟨once, own, roll, aligned⟩ := restored restore ok link
    exact ⟨once, own, roll, aligned, restoredSpace restore link⟩
  intro r xs y run
  have perm := run.1.trans (link.decisions ok).1
  refine ⟨perm, fun _ _ _ => WriterAbort.canceled _ _ _ _ r,
    unwind run ok link, unwindSpace ok run link, ?_, ?_⟩
  · intro io
    rw [choice, io]; rfl
  · intro io p mem
    rw [choice, io]
    exact ((undo_pages h _).2.1 p (perm.mem_iff.mp mem)).1

end MVCC.RollbackOps
