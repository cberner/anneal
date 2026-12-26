-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadSegments

@[expose] public section

namespace Anneal.MirWp.ReadTree

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.SharedBorrow

/-!
Splitting an interval preserves complete tiling. A ranged read can therefore
consume the requested number of bytes exactly, even when the start and end
fall in different segments left by earlier reborrows.
-/

variable {r t lo i hi off size n : Nat} {tree : Tree} {es : List MiriTagEntry}
  {xs ys : List MiriSegment}

theorem Cover.append (lhs : Cover r tree lo i xs) (rhs : Cover r tree i hi ys) :
    Cover r tree lo hi (xs ++ ys) := by
  induction lhs with
  | nil => exact rhs
  | cons pos valid _ ih => exact .cons pos valid (ih rhs)

theorem Cover.single (pos : 0 < n) (valid : Entries r tree es) :
    Cover r tree lo (lo+n) [⟨lo, n, es⟩] := .cons pos valid (.nil _)

private theorem part_cover (le : lo ≤ hi) (valid : Entries r tree es) :
    Cover r tree lo hi (part lo hi es) := by
  unfold part
  cases Nat.lt_or_eq_of_le le with
  | inl lt =>
    rw [ifTrue (nat_blt_true lt)]
    exact .cons (Nat.sub_pos_of_lt lt) valid (by rw [Nat.add_sub_of_le le]; exact .nil _)
  | inr eq =>
    subst hi
    rw [ifFalse (nat_blt_false (Nat.le_refl lo))]
    exact .nil _

def Aligned (off size : Nat) (s : MiriSegment) : Prop :=
  size = 0 ∨ misses off size s ∨ off ≤ s.offset ∧ s.offset + s.size ≤ off + size

private theorem aligned_part {p : MiriSegment → Prop} (h : Each p xs) : Every p xs := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx ih

private theorem split_one (pos : 0 < n) (valid : Entries r tree es) (off size : Nat) :
    let pieces := miriSplitOneSegment off (off + size) ⟨lo, n, es⟩
    Cover r tree lo (lo + n) pieces ∧ Every (Aligned off size) pieces := by
  have simple : Aligned off size ⟨lo, n, es⟩ →
      (Nat.ble (off + size) off || Nat.ble (lo + n) off || Nat.ble (off + size) lo) = true →
      Cover r tree lo (lo + n) (miriSplitOneSegment off (off + size) ⟨lo, n, es⟩) ∧
      Every (Aligned off size) (miriSplitOneSegment off (off + size) ⟨lo, n, es⟩) := by
    intro aligned skip
    dsimp only [miriSplitOneSegment]
    rw [ifTrue skip]
    exact ⟨.single pos valid, .cons aligned .nil⟩
  cases Nat.lt_or_ge off (off + size) with
  | inr back =>
    have zero : size = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left back)
    apply simple (.inl zero)
    rw [nat_ble_true back]
    rfl
  | inl cut =>
    cases Nat.lt_or_ge off (lo+n) with
    | inr left =>
      apply simple (.inr (.inl (.inl left)))
      rw [nat_ble_false cut, nat_ble_true left]
      rfl
    | inl endAfter =>
      cases Nat.lt_or_ge lo (off+size) with
      | inr right =>
        apply simple (.inr (.inl (.inr right)))
        rw [nat_ble_false cut, nat_ble_false endAfter, nat_ble_true right]
        rfl
      | inl startBefore =>
        dsimp only [miriSplitOneSegment]
        have noSkip : (Nat.ble (off + size) off || Nat.ble (lo + n) off ||
            Nat.ble (off + size) lo) = false := by
          rw [nat_ble_false cut, nat_ble_false endAfter, nat_ble_false startBefore]
          rfl
        rw [ifFalse noSkip]
        let a := if Nat.ble lo off then off else lo
        let b := if Nat.ble (off + size) (lo + n) then off + size else lo + n
        have ha : lo ≤ a ∧ off ≤ a ∧ (a = lo ∨ a = off) := by
          unfold a
          cases Nat.lt_or_ge off lo with
          | inl lt =>
            rw [ifFalse (nat_ble_false lt)]
            exact ⟨Nat.le_refl _, Nat.le_of_lt lt, .inl rfl⟩
          | inr le =>
            rw [ifTrue (nat_ble_true le)]
            exact ⟨le, Nat.le_refl _, .inr rfl⟩
        have hb : b ≤ lo+n ∧ b ≤ off+size ∧ (b = lo+n ∨ b = off+size) := by
          unfold b
          cases Nat.lt_or_ge (lo+n) (off+size) with
          | inl lt =>
            rw [ifFalse (nat_ble_false lt)]
            exact ⟨Nat.le_refl _, Nat.le_of_lt lt, .inl rfl⟩
          | inr le =>
            rw [ifTrue (nat_ble_true le)]
            exact ⟨le, Nat.le_refl _, .inr rfl⟩
        have mid : a ≤ b := by
          cases ha.2.2 with
          | inl left =>
            rw [left]
            cases hb.2.2 with
            | inl right => rw [right]; exact Nat.le_add_right _ _
            | inr right => rw [right]; exact Nat.le_of_lt startBefore
          | inr left =>
            rw [left]
            cases hb.2.2 with
            | inl right => rw [right]; exact Nat.le_of_lt endAfter
            | inr right => rw [right]; exact Nat.le_of_lt cut
        refine ⟨((part_cover ha.1 valid).append (part_cover mid valid)).append
          (part_cover hb.1 valid), ?_⟩
        refine Every.append (Every.append (aligned_part (each_part ?_))
          (aligned_part (each_part ?_))) (aligned_part (each_part ?_))
        · intro lt
          refine .inr (.inl (.inl ?_))
          change lo + (a - lo) ≤ off
          rw [Nat.add_sub_of_le ha.1]
          cases ha.2.2 with
          | inl eq => exact False.elim (Nat.ne_of_lt lt eq.symm)
          | inr eq => exact Nat.le_of_eq eq
        · intro _
          refine .inr (.inr ⟨ha.2.1, ?_⟩)
          change a + (b - a) ≤ off + size
          rw [Nat.add_sub_of_le mid]
          exact hb.2.1
        · intro lt
          refine .inr (.inl (.inr ?_))
          cases hb.2.2 with
          | inl eq => exact False.elim (Nat.ne_of_lt lt eq)
          | inr eq => exact Nat.le_of_eq eq.symm

theorem Cover.split (h : Cover r tree lo hi xs) (off size : Nat) :
    Cover r tree lo hi (miriSplitSegmentsAt off size xs) ∧
    Every (Aligned off size) (miriSplitSegmentsAt off size xs) := by
  let step := fun acc s => acc ++ miriSplitOneSegment off (off+size) s
  have go : ∀ {i j zs}, Cover r tree i j zs → ∀ acc, Cover r tree lo i acc →
      Every (Aligned off size) acc →
      Cover r tree lo j (zs.foldl step acc) ∧ Every (Aligned off size) (zs.foldl step acc) := by
    intro i j zs hz
    induction hz with
    | nil => intro acc valid aligned; exact ⟨valid, aligned⟩
    | @cons start _ _ _ _ pos valid _ ih =>
      intro acc prior aligned
      let ⟨one, ok⟩ := split_one (lo := start) pos valid off size
      exact ih _ (prior.append one) (aligned.append ok)
  exact go h [] (.nil _) .nil

-- At an aligned boundary i the counter n is exactly the number of bytes
-- already consumed from the requested interval.
private structure Cursor (off size i n : Nat) : Prop where
  before : i ≤ off → n = 0
  inside : off ≤ i → i ≤ off + size → i = off + n
  after : off + size ≤ i → n = size

private theorem le_zero_add {a b : Nat} (h : a + b ≤ a) : b = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left h)

private theorem Cursor.start (left : i ≤ off) : Cursor off size i 0 where
  before _ := rfl
  inside right _ := Nat.le_antisymm left right
  after right := (le_zero_add (Nat.le_trans right left)).symm

private theorem Cursor.endAt (right : off + size ≤ i) : Cursor off size i size where
  before left := le_zero_add (Nat.le_trans right left)
  inside _ left := Nat.le_antisymm left right
  after _ := rfl

private theorem Cursor.step {m : Nat} (h : Cursor off size i n) (pos : 0 < m)
    (left : off ≤ i) (right : i + m ≤ off+size) : Cursor off size (i+m) (n+m) := by
  have lt : i < i + m := Nat.lt_add_of_pos_right pos
  have eq : i+m = off+(n+m) := by
    rw [← Nat.add_assoc, ← h.inside left (Nat.le_trans (Nat.le_of_lt lt) right)]
  exact ⟨fun bad => False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt left lt) bad),
    fun _ _ => eq, fun past => Nat.add_left_cancel (eq.symm.trans (Nat.le_antisymm right past))⟩

private theorem Cursor.skip {s : MiriSegment} (h : Cursor off size s.offset n)
    (miss : size = 0 ∨ misses off size s) :
    miriSegmentOverlaps off size s = false ∧ Cursor off size (s.offset + s.size) n := by
  cases miss with
  | inl empty =>
    subst size
    have zero : n = 0 := by
      cases Nat.le_total s.offset off with
      | inl left => exact h.before left
      | inr right => exact h.after right
    subst n
    refine ⟨rfl, ?_⟩
    cases Nat.le_total (s.offset + s.size) off with
    | inl left => exact .start left
    | inr right => exact .endAt right
  | inr outside =>
    refine ⟨disjoint outside, ?_⟩
    cases outside with
    | inl left =>
      rw [h.before (Nat.le_trans (Nat.le_add_right _ _) left)]
      exact .start left
    | inr right =>
      rw [h.after right]
      exact .endAt (Nat.le_trans right (Nat.le_add_right _ _))

private theorem Cursor.part {m : Nat} (cursor : Cursor off size i n)
    (aligned : Aligned off size ⟨i,m,es⟩) (pos : 0 < m) :
    (miriSegmentOverlaps off size ⟨i,m,es⟩ = false ∧ Cursor off size (i+m) n) ∨
      (miriSegmentOverlaps off size ⟨i,m,es⟩ = true ∧ i = off+n ∧
        Cursor off size (i+m) (n+m)) := by
  have skip := Cursor.skip (s := ⟨i, m, es⟩) cursor
  cases aligned with
  | inl empty =>
    let ⟨no, next⟩ := skip (.inl empty)
    exact .inl ⟨no,next⟩
  | inr rest =>
    cases rest with
    | inl outside =>
      let ⟨no, next⟩ := skip (.inr outside)
      exact .inl ⟨no,next⟩
    | inr inside =>
      let ⟨left, right⟩ := inside
      have lt : i < i+m := Nat.lt_add_of_pos_right pos
      have ends := Nat.lt_of_le_of_lt left lt
      have starts := Nat.lt_of_lt_of_le lt right
      have someBytes : 0 < size := by
        cases size with
        | zero => exact False.elim (Nat.not_le_of_lt starts left)
        | succ _ => exact Nat.succ_pos _
      have yes : miriSegmentOverlaps off size ⟨i, m, es⟩ = true := by
        dsimp only [miriSegmentOverlaps]
        rw [nat_blt_true someBytes, nat_blt_true pos, nat_blt_true starts, nat_blt_true ends]
        rfl
      have eq := cursor.inside left (Nat.le_of_lt starts)
      exact .inr ⟨yes,eq,cursor.step pos left right⟩

private def measure (off size : Nat) (acc : Nat × Bool) (seg : MiriSegment) :=
  if !acc.2 then acc
  else if miriSegmentOverlaps off size seg then
    if Nat.beq seg.offset (off + acc.1) then (acc.1 + seg.size,true) else (acc.1,false)
  else acc

private theorem measure_all (cover : Cover r tree lo hi xs)
    (aligned : Every (Aligned off size) xs) (bound : off + size ≤ hi)
    (cursor : Cursor off size lo n) :
    xs.foldl (measure off size) (n,true) = (size,true) := by
  induction cover generalizing n with
  | nil => rw [cursor.after bound]; rfl
  | cons pos _ _ ih =>
    rw [List.foldl]
    dsimp only [measure]
    cases cursor.part (aligned _ (.head _)) pos with
    | inl skip =>
      rw [ifFalse skip.1]
      exact ih (fun y hy => aligned _ (.tail _ hy)) bound skip.2
    | inr inside =>
      let ⟨yes,eq,next⟩ := inside
      rw [ifTrue yes,ifTrue (show Nat.beq _ _ = true from eq ▸ nat_beq_refl _)]
      exact ih (fun y hy => aligned _ (.tail _ hy)) bound next

/-- Interior mutable spans require coverage even though they do not
trigger a parent read on creation of a shared reference. -/
theorem Cover.covered (h : Cover r tree 0 hi xs) (bound : off + size ≤ hi) :
    miriRangeIsCovered off size xs = true := by
  let ⟨cover,aligned⟩ := h.split off size
  let acc := (miriSplitSegmentsAt off size xs).foldl (measure off size) (0,true)
  have eq : acc = (size,true) := measure_all cover aligned bound (.start (Nat.zero_le _))
  change (acc.2 && Nat.beq acc.1 size) = true
  rw [eq]
  exact nat_beq_refl _

private abbrev Acc := List MiriSegment × Nat × Option MiriTbError

private def advance (tree : Tree) (prot : List Nat) (t aid off size : Nat)
    (acc : Acc) (seg : MiriSegment) : Acc :=
  match acc.2.2 with
  | some err => (acc.1 ++ [seg], acc.2.1, some err)
  | none =>
    if miriSegmentOverlaps off size seg then
      if !Nat.beq seg.offset (off + acc.2.1) then
        (acc.1 ++ [seg], acc.2.1, some (.uncoveredRange aid))
      else match miriPerformSegmentAccess tree prot t .read .visitChildrenOfAccessed seg with
        | .ok seg' => (acc.1 ++ [seg'], acc.2.1 + seg.size, none)
        | .err partialSeg err => (acc.1 ++ [partialSeg], acc.2.1, some err)
    else (acc.1 ++ [seg], acc.2.1, none)

private theorem advance_step {m : Nat} (top : Topology r tree) (tag : Known tree t)
    (prot : List Nat) (aid : Nat) (aligned : Aligned off size ⟨i, m, es⟩)
    (pos : 0 < m) (valid : Entries r tree es) (cursor : Cursor off size i n)
    (acc : List MiriSegment) :
    ∃ es' n', advance tree prot t aid off size (acc, n, none) ⟨i, m, es⟩ =
      (acc ++ [⟨i, m, es'⟩], n', none) ∧
      Entries r tree es' ∧ Cursor off size (i + m) n' := by
  dsimp only [advance]
  cases cursor.part aligned pos with
  | inl skip =>
    rw [ifFalse skip.1]
    exact ⟨_,_,rfl,valid,skip.2⟩
  | inr inside =>
    let ⟨yes,eq,next⟩ := inside
    have alignedStart : (!Nat.beq i (off+n)) = false := by rw [eq,nat_beq_refl]; rfl
    let ⟨es',ok,after⟩ := segment_read top valid tag prot .visitChildrenOfAccessed i m
    rw [ifTrue yes,ifFalse alignedStart,ok]
    exact ⟨_,_,rfl,after,next⟩

private theorem consume (top : Topology r tree) (tag : Known tree t)
    (prot : List Nat) (aid : Nat) (cover : Cover r tree lo hi xs)
    (aligned : Every (Aligned off size) xs) (bound : off + size ≤ hi)
    (prev : Cover r tree 0 lo ys) (cursor : Cursor off size lo n) :
    ∃ segs, xs.foldl (advance tree prot t aid off size) (ys, n, none) = (segs, size, none) ∧
      Cover r tree 0 hi segs := by
  induction cover generalizing ys n with
  | nil =>
    rw [cursor.after bound]
    exact ⟨_, rfl, prev⟩
  | cons pos valid _ ih =>
    let ⟨_, _, step, good, next⟩ := advance_step top tag prot aid (aligned _ (.head _))
      pos valid cursor ys
    rw [List.foldl, step]
    exact ih (fun y mem => aligned _ (.tail _ mem)) bound
      (prev.append (.single pos good)) next

variable {st : MiriTbState} {aid total : Nat}

theorem initial (h : miriFindAllocTree? aid st.allocTrees =
    some (initialTree aid r total)) : Live st aid r total [⟨r, none, []⟩] := by
  refine ⟨.root, _, h, ?_⟩
  cases total with
  | zero => exact .nil _
  | succ n =>
    have entries : Entries r [⟨r, none, []⟩] [unique r] :=
      ⟨rfl, .cons (.inr ⟨rfl, rfl⟩) .nil⟩

    exact .cons (Nat.succ_pos _) entries (by rw [Nat.zero_add]; exact .nil _)

/-- The concrete fold neither misses a byte nor fails a permission check. -/
theorem read (h : Live st aid r total tree) (tag : Known tree t) (bound : off + size ≤ total) :
    ∃ s, miriPerformRangedAccess st aid t off size .read .visitChildrenOfAccessed =
      .ok s ∧ Live s aid r total tree ∧ s.frames = st.frames := by
  let ⟨top, xs, present, cover⟩ := h
  let ⟨node, find⟩ := tag.found
  let ⟨aligned, items⟩ := cover.split off size
  let prot := miriProtectedTagsOnAlloc aid st.frames
  let ⟨ys, consumed, safe⟩ := consume top tag prot aid aligned items bound
    (.nil _) (.start (Nat.zero_le _))
  let atree : MiriAllocTree := ⟨aid, tree, ys⟩
  let next : MiriTbState := { frames := st.frames, allocTrees := miriReplaceAllocTree atree st.allocTrees }
  refine ⟨next, ?_, ⟨top, ys, find_replace present atree rfl, safe⟩, rfl⟩
  unfold miriPerformRangedAccess
  rw [present]
  dsimp only
  rw [find]
  dsimp only
  let finish := fun res : Acc =>
    let s : MiriTbState := { st with allocTrees := miriReplaceAllocTree ⟨aid, tree, res.1⟩ st.allocTrees }
    match res.2.2 with
    | some err => MiriTbResult.err s err
    | none => if Nat.beq res.2.1 size then .ok s else .err s (.uncoveredRange aid)
  change finish ((miriSplitSegmentsAt off size xs).foldl (advance tree prot t aid off size)
    ([], 0, none)) = .ok next
  rw [consumed]
  dsimp only [finish]
  rw [ifTrue (nat_beq_refl size)]

end Anneal.MirWp.ReadTree
