-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics.TreeBorrows
public import Anneal.InitLemmas
public import Anneal.MirWp.TbFraming

public section

/-!
What Tree Borrows does to each byte of an allocation.

The model keeps the states of the tags for segments of bytes, and an operation
on a range splits the segments. `TreeIs` describes a borrow tree by the states
of each byte instead. An access, a reborrow and the release of a protector then
need only what they do to each byte, wherever the segments are.
-/

namespace Anneal.MiriTreeBorrows.Segments

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- `segs` are consecutive nonempty ranges from `a` to `b`, and every range has
the entries that `f` gives for each of its bytes. -/
@[expose] def Tiles (f : Nat → List MiriTagEntry) :
    Nat → List MiriSegment → Nat → Prop
  | a, [], b => a = b
  | a, s :: rest, b =>
    s.offset = a ∧ 0 < s.size ∧
      (∀ x, a ≤ x → x < a + s.size → s.entries = f x) ∧
      Tiles f (a + s.size) rest b

theorem Tiles.le {f : Nat → List MiriTagEntry} :
    ∀ {segs : List MiriSegment} {a b : Nat}, Tiles f a segs b → a ≤ b
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, h => Nat.le_trans (Nat.le_add_right _ _) (Tiles.le h.2.2.2)

theorem Tiles.append {f : Nat → List MiriTagEntry} :
    ∀ {xs ys : List MiriSegment} {a b c : Nat},
      Tiles f a xs b → Tiles f b ys c → Tiles f a (xs ++ ys) c
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, h.2.1, h.2.2.1, Tiles.append h.2.2.2 h'⟩

theorem Tiles.congr {f g : Nat → List MiriTagEntry} :
    ∀ {segs : List MiriSegment} {a b : Nat},
      (∀ x, a ≤ x → x < b → f x = g x) → Tiles f a segs b → Tiles g a segs b
  | [], _, _, _, h => h
  | _ :: _, _, _, hfg, h =>
    have hle := Tiles.le h.2.2.2
    ⟨h.1, h.2.1,
      fun x h1 h2 => (h.2.2.1 x h1 h2).trans
        (hfg x h1 (Nat.lt_of_lt_of_le h2 hle)),
      Tiles.congr
        (fun x h1 h2 => hfg x (Nat.le_trans (Nat.le_add_right _ _) h1) h2)
        h.2.2.2⟩

/-- A segment that `[off, off + size)` overlaps lies inside of it. -/
@[expose] def Cut (off size : Nat) : List MiriSegment → Prop
  | [] => True
  | s :: rest =>
    (miriSegmentOverlaps off size s = true →
      off ≤ s.offset ∧ s.offset + s.size ≤ off + size) ∧ Cut off size rest

theorem Cut.append {off size : Nat} :
    ∀ {xs ys : List MiriSegment},
      Cut off size xs → Cut off size ys → Cut off size (xs ++ ys)
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, Cut.append h.2 h'⟩

/-- An access touches a segment if they have a byte in common. -/
theorem overlaps_iff {off size : Nat} {s : MiriSegment} :
    miriSegmentOverlaps off size s = true ↔
      0 < size ∧ 0 < s.size ∧ s.offset < off + size ∧
        off < s.offset + s.size := by
  unfold miriSegmentOverlaps
  constructor
  · intro h
    have h3 := bool_and_left h
    have h2 := bool_and_left h3
    exact ⟨(nat_blt_iff _ _).mp (bool_and_left h2),
      (nat_blt_iff _ _).mp (bool_and_right h2),
      (nat_blt_iff _ _).mp (bool_and_right h3),
      (nat_blt_iff _ _).mp (bool_and_right h)⟩
  · intro h
    rw [nat_blt_true h.1, nat_blt_true h.2.1, nat_blt_true h.2.2.1,
      nat_blt_true h.2.2.2]
    rfl

/-- The segment from `s` to `e`, if it is not empty. -/
private def piece (entries : List MiriTagEntry) (s e : Nat) :
    List MiriSegment :=
  if Nat.blt s e then [{ offset := s, size := e - s, entries := entries }]
  else []

private theorem piece_tiles {f : Nat → List MiriTagEntry}
    {entries : List MiriTagEntry} {s e : Nat} (hle : s ≤ e)
    (h : ∀ x, s ≤ x → x < e → entries = f x) :
    Tiles f s (piece entries s e) e := by
  unfold piece
  cases hb : Nat.blt s e with
  | true =>
    have hlt := (nat_blt_iff _ _).mp hb
    have he : s + (e - s) = e := Nat.add_sub_of_le hle
    refine ⟨rfl, Nat.sub_pos_of_lt hlt, fun x h1 h2 => h x h1 ?_, he⟩
    exact Nat.lt_of_lt_of_le h2 (Nat.le_of_eq he)
  | false => exact Nat.le_antisymm hle ((nat_blt_false_iff _ _).mp hb)

private theorem piece_cut {off size s e : Nat} {entries : List MiriTagEntry}
    (h : (off ≤ s ∧ e ≤ off + size) ∨ e ≤ off ∨ off + size ≤ s) :
    Cut off size (piece entries s e) := by
  unfold piece
  cases hb : Nat.blt s e with
  | true =>
    have hlt := (nat_blt_iff _ _).mp hb
    have he : s + (e - s) = e := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    refine ⟨fun ho => ?_, True.intro⟩
    have ho := overlaps_iff.mp ho
    dsimp only at ho
    dsimp only
    rw [he] at ho
    rw [he]
    cases h with
    | inl h => exact h
    | inr h => cases h with
      | inl h => exact absurd (Nat.lt_of_lt_of_le ho.2.2.2 h) (Nat.lt_irrefl _)
      | inr h => exact absurd (Nat.lt_of_lt_of_le ho.2.2.1 h) (Nat.lt_irrefl _)
  | false => exact True.intro

private theorem split_one {f : Nat → List MiriTagEntry} {off size a : Nat}
    {s : MiriSegment} (ha : s.offset = a) (hpos : 0 < s.size)
    (hf : ∀ x, a ≤ x → x < a + s.size → s.entries = f x) :
    Tiles f a (miriSplitOneSegment off (off + size) s) (a + s.size) ∧
      Cut off size (miriSplitOneSegment off (off + size) s) := by
  have hdef : miriSplitOneSegment off (off + size) s =
      if Nat.ble (off + size) off || Nat.ble (s.offset + s.size) off ||
          Nat.ble (off + size) s.offset then [s]
      else
        piece s.entries s.offset
            (if Nat.ble s.offset off then off else s.offset) ++
          piece s.entries (if Nat.ble s.offset off then off else s.offset)
            (if Nat.ble (off + size) (s.offset + s.size) then off + size
              else s.offset + s.size) ++
          piece s.entries
            (if Nat.ble (off + size) (s.offset + s.size) then off + size
              else s.offset + s.size) (s.offset + s.size) := rfl
  rw [hdef, ha]
  cases hc : (Nat.ble (off + size) off || Nat.ble (a + s.size) off ||
      Nat.ble (off + size) a) with
  | true =>
    refine ⟨⟨ha, hpos, hf, rfl⟩, ⟨fun ho => ?_, True.intro⟩⟩
    have ho := overlaps_iff.mp ho
    rw [ha] at ho
    cases (bool_or_eq_true_iff _ _).mp hc with
    | inl h => cases (bool_or_eq_true_iff _ _).mp h with
      | inl h =>
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ho.1)
          ((nat_ble_iff _ _).mp h)) (Nat.lt_irrefl _)
      | inr h =>
        exact absurd (Nat.lt_of_lt_of_le ho.2.2.2 ((nat_ble_iff _ _).mp h))
          (Nat.lt_irrefl _)
    | inr h =>
      exact absurd (Nat.lt_of_lt_of_le ho.2.2.1 ((nat_ble_iff _ _).mp h))
        (Nat.lt_irrefl _)
  | false =>
    have h12 := (bool_or_eq_false hc).1
    have h1 := (nat_ble_false_iff _ _).mp (bool_or_eq_false h12).1
    have h2 := (nat_ble_false_iff _ _).mp (bool_or_eq_false h12).2
    have h3 := (nat_ble_false_iff _ _).mp (bool_or_eq_false hc).2
    cases hs : Nat.ble a off with
    | true =>
      have hs := (nat_ble_iff _ _).mp hs
      cases he : Nat.ble (off + size) (a + s.size) with
      | true =>
        have he := (nat_ble_iff _ _).mp he
        exact ⟨((piece_tiles hs fun x l r => hf x l (Nat.lt_trans r h2)).append
            (piece_tiles (Nat.le_of_lt h1) fun x l r =>
              hf x (Nat.le_trans hs l) (Nat.lt_of_lt_of_le r he))).append
            (piece_tiles he fun x l r =>
              hf x (Nat.le_trans (Nat.le_of_lt h3) l) r),
          ((piece_cut (.inr (.inl (Nat.le_refl _)))).append
            (piece_cut (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))).append
            (piece_cut (.inr (.inr (Nat.le_refl _))))⟩
      | false =>
        have he := Nat.le_of_lt ((nat_ble_false_iff _ _).mp he)
        exact ⟨((piece_tiles hs fun x l r => hf x l (Nat.lt_trans r h2)).append
            (piece_tiles (Nat.le_of_lt h2) fun x l r =>
              hf x (Nat.le_trans hs l) r)).append
            (piece_tiles (Nat.le_refl _) fun x l r =>
              absurd (Nat.lt_of_lt_of_le r l) (Nat.lt_irrefl _)),
          ((piece_cut (.inr (.inl (Nat.le_refl _)))).append
            (piece_cut (.inl ⟨Nat.le_refl _, he⟩))).append
            (piece_cut (.inl ⟨Nat.le_of_lt h2, he⟩))⟩
    | false =>
      have hs := Nat.le_of_lt ((nat_ble_false_iff _ _).mp hs)
      cases he : Nat.ble (off + size) (a + s.size) with
      | true =>
        have he := (nat_ble_iff _ _).mp he
        exact ⟨((piece_tiles (Nat.le_refl _) fun x l r =>
              absurd (Nat.lt_of_lt_of_le r l) (Nat.lt_irrefl _)).append
            (piece_tiles (Nat.le_of_lt h3) fun x l r =>
              hf x l (Nat.lt_of_lt_of_le r he))).append
            (piece_tiles he fun x l r =>
              hf x (Nat.le_trans (Nat.le_of_lt h3) l) r),
          ((piece_cut (.inl ⟨hs, Nat.le_of_lt h3⟩)).append
            (piece_cut (.inl ⟨hs, Nat.le_refl _⟩))).append
            (piece_cut (.inr (.inr (Nat.le_refl _))))⟩
      | false =>
        have he := Nat.le_of_lt ((nat_ble_false_iff _ _).mp he)
        exact ⟨((piece_tiles (Nat.le_refl _) fun x l r =>
              absurd (Nat.lt_of_lt_of_le r l) (Nat.lt_irrefl _)).append
            (piece_tiles (Nat.le_add_right _ _) hf)).append
            (piece_tiles (Nat.le_refl _) fun x l r =>
              absurd (Nat.lt_of_lt_of_le r l) (Nat.lt_irrefl _)),
          ((piece_cut (.inl ⟨hs, Nat.le_of_lt h3⟩)).append
            (piece_cut (.inl ⟨hs, he⟩))).append
            (piece_cut (.inl ⟨Nat.le_of_lt h2, he⟩))⟩

/-- Splitting changes no byte, and leaves no segment that is partly inside. -/
theorem Tiles.split {f : Nat → List MiriTagEntry} (off size : Nat) :
    ∀ {segs acc : List MiriSegment} {o a b : Nat},
      Tiles f o acc a → Cut off size acc → Tiles f a segs b →
      let r := segs.foldl
        (fun acc seg => acc ++ miriSplitOneSegment off (off + size) seg) acc
      Tiles f o r b ∧ Cut off size r
  | [], _, _, _, _, h, hc, h' => by cases h'; exact ⟨h, hc⟩
  | s :: rest, acc, _, _, _, h, hc, h' =>
    have hs := split_one (off := off) (size := size) h'.1 h'.2.1 h'.2.2.1
    Tiles.split (segs := rest)
      (acc := acc ++ miriSplitOneSegment off (off + size) s) off size
      (h.append hs.1) (hc.append hs.2) h'.2.2.2

/-! ## Accesses -/

/-- Whether byte `x` is in `[off, off + size)`. -/
@[expose] def inside (off size x : Nat) : Bool :=
  Nat.ble off x && Nat.blt x (off + size)

theorem inside_iff {off size x : Nat} :
    inside off size x = true ↔ off ≤ x ∧ x < off + size := by
  unfold inside
  rw [bool_and_iff, nat_ble_iff, nat_blt_iff]

theorem inside_false {off size x : Nat} (h : ¬ (off ≤ x ∧ x < off + size)) :
    inside off size x = false :=
  bool_eq_false_of_ne_true fun hi => h (inside_iff.mp hi)

/-- `f`, but `g` for the bytes in `[off, off + size)`. -/
@[expose] def update (off size : Nat) (g f : Nat → List MiriTagEntry)
    (x : Nat) : List MiriTagEntry :=
  if inside off size x then g x else f x

theorem update_in {off size x : Nat} {g f : Nat → List MiriTagEntry}
    (h : off ≤ x ∧ x < off + size) : update off size g f x = g x := by
  unfold update
  rw [inside_iff.mpr h]
  rfl

theorem update_out {off size x : Nat} {g f : Nat → List MiriTagEntry}
    (h : ¬ (off ≤ x ∧ x < off + size)) : update off size g f x = f x := by
  unfold update
  rw [inside_false h]
  rfl

/-- The part of `[off, off + size)` below `a` has `cov` bytes. -/
private def Covered (off size a cov : Nat) : Prop :=
  (a ≤ off ∧ cov = 0) ∨ (off ≤ a ∧ a ≤ off + size ∧ off + cov = a) ∨
    (off + size ≤ a ∧ cov = size)

private theorem lt_absurd {p : Prop} {a b : Nat} (h : a < b) (h' : b ≤ a) :
    p :=
  absurd (Nat.lt_of_lt_of_le h h') (Nat.lt_irrefl _)

private theorem Covered.hit {off size a n cov : Nat}
    (h : Covered off size a cov) (hn : 0 < n) (h1 : off ≤ a)
    (h2 : a + n ≤ off + size) :
    a = off + cov ∧ Covered off size (a + n) (cov + n) := by
  have key : a = off + cov := by
    cases h with
    | inl h => rw [h.2]; exact Nat.le_antisymm h.1 h1
    | inr h => cases h with
      | inl h => exact h.2.2.symm
      | inr h =>
        exact lt_absurd (Nat.lt_add_of_pos_right hn) (Nat.le_trans h2 h.1)
  refine ⟨key, .inr (.inl ⟨Nat.le_trans h1 (Nat.le_add_right _ _), h2, ?_⟩)⟩
  rw [← Nat.add_assoc, ← key]

private theorem Covered.miss {off size a n cov : Nat}
    (h : Covered off size a cov) (hn : 0 < n)
    (hmiss : ¬ (0 < size ∧ a < off + size ∧ off < a + n)) :
    Covered off size (a + n) cov := by
  cases Nat.lt_or_ge off (a + n) with
  | inr hle =>
    cases h with
    | inl h => exact .inl ⟨hle, h.2⟩
    | inr h => cases h with
      | inl h =>
        exact lt_absurd (Nat.lt_add_of_pos_right hn) (Nat.le_trans hle h.1)
      | inr h =>
        exact lt_absurd (Nat.lt_add_of_pos_right hn)
          (Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ _) h.1))
  | inl hlt =>
    cases Nat.lt_or_ge a (off + size) with
    | inr hge =>
      refine .inr (.inr ⟨Nat.le_trans hge (Nat.le_add_right _ _), ?_⟩)
      cases h with
      | inl h =>
        have h0 : off + size ≤ off + 0 := Nat.le_trans hge h.1
        have h0 := Nat.le_zero.mp (Nat.le_of_add_le_add_left h0)
        rw [h.2, h0]
      | inr h => cases h with
        | inl h =>
          exact Nat.add_left_cancel (h.2.2.trans (Nat.le_antisymm h.2.1 hge))
        | inr h => exact h.2
    | inl hlt' =>
      have h0 : size = 0 := match Nat.eq_zero_or_pos size with
        | .inl h0 => h0
        | .inr hpos => absurd ⟨hpos, hlt', hlt⟩ hmiss
      subst h0
      refine .inr (.inr ⟨Nat.le_of_lt hlt, ?_⟩)
      cases h with
      | inl h => exact h.2
      | inr h => cases h with
        | inl h => exact lt_absurd hlt' h.1
        | inr h => exact h.2

private theorem Covered.done {off size b cov : Nat} (h : Covered off size b cov)
    (hb : off + size ≤ b) : cov = size := by
  cases h with
  | inl h =>
    have h0 : off + size ≤ off + 0 := Nat.le_trans hb h.1
    rw [h.2, Nat.le_zero.mp (Nat.le_of_add_le_add_left h0)]
  | inr h => cases h with
    | inl h =>
      exact Nat.add_left_cancel (h.2.2.trans (Nat.le_antisymm h.2.1 hb))
    | inr h => exact h.2

private theorem segment_eq : ∀ {s : MiriSegment} {a : Nat}
    {e : List MiriTagEntry}, s.offset = a → s.entries = e → s = ⟨a, s.size, e⟩
  | ⟨_, _, _⟩, _, _, rfl, rfl => rfl

/-- What an access does to one more segment. -/
private noncomputable def accessStep (T : List MiriTopoNode) (P : List Nat)
    (tag : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode)
    (aid off size : Nat) (acc : List MiriSegment × Nat × Option MiriTbError)
    (seg : MiriSegment) : List MiriSegment × Nat × Option MiriTbError :=
  match acc.2.2 with
  | some err => (acc.1 ++ [seg], acc.2.1, some err)
  | none =>
    if miriSegmentOverlaps off size seg then
      if !Nat.beq seg.offset (off + acc.2.1) then
        (acc.1 ++ [seg], acc.2.1, some (.uncoveredRange aid))
      else match miriPerformSegmentAccess T P tag kind mode seg with
        | .ok seg' => (acc.1 ++ [seg'], acc.2.1 + seg.size, none)
        | .err partialSeg err => (acc.1 ++ [partialSeg], acc.2.1, some err)
    else (acc.1 ++ [seg], acc.2.1, none)

private theorem access_fold {f g : Nat → List MiriTagEntry}
    {T : List MiriTopoNode} {P : List Nat} {tag : Nat} {kind : MiriAccessKind}
    {mode : MiriVisitMode} {aid off size : Nat}
    (hacc : ∀ x, off ≤ x → x < off + size → ∀ o n,
      miriPerformSegmentAccess T P tag kind mode ⟨o, n, f x⟩ =
        .ok ⟨o, n, g x⟩) :
    ∀ {segs acc : List MiriSegment} {o a b cov : Nat},
      Tiles f a segs b → Cut off size segs → Covered off size a cov →
      Tiles (update off size g f) o acc a →
      ∃ segs' cov', segs.foldl (accessStep T P tag kind mode aid off size)
          (acc, cov, none) = (segs', cov', none) ∧
        Covered off size b cov' ∧ Tiles (update off size g f) o segs' b
  | [], acc, _, _, _, cov, h, _, hc, ha => by
    cases h
    exact ⟨acc, cov, rfl, hc, ha⟩
  | s :: rest, acc, o, a, b, cov, h, hcut, hc, ha => by
    have hoff := h.1
    have hpos := h.2.1
    have hbytes := h.2.2.1
    have hself : s.entries = f a :=
      hbytes a (Nat.le_refl _) (Nat.lt_add_of_pos_right hpos)
    cases ho : miriSegmentOverlaps off size s with
    | true =>
      have hin := hcut.1 ho
      rw [hoff] at hin
      let ⟨hkey, hc'⟩ := hc.hit hpos hin.1 hin.2
      have hs : s = ⟨a, s.size, f a⟩ := segment_eq hoff hself
      have hx := hacc a hin.1
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hin.2) a s.size
      have hstep : accessStep T P tag kind mode aid off size (acc, cov, none)
          s = (acc ++ [⟨a, s.size, g a⟩], cov + s.size, none) := by
        unfold accessStep
        dsimp only
        rw [ho, hoff, ← hkey, nat_beq_refl]
        have hx' : miriPerformSegmentAccess T P tag kind mode s =
            .ok ⟨a, s.size, g a⟩ := by
          rw [hs]; exact hx
        rw [ite_true_of rfl, ite_false_of (fun h => nomatch h), hx']
      have hg : ∀ x, a ≤ x → x < a + s.size → g a = g x := by
        intro x h1 h2
        have he : f a = f x := hself.symm.trans (hbytes x h1 h2)
        have hy := hacc x (Nat.le_trans hin.1 h1)
          (Nat.lt_of_lt_of_le h2 hin.2) a s.size
        rw [← he, hx] at hy
        injection hy with hy
        injection hy with _ _ hy
      have hnew : Tiles (update off size g f) a [⟨a, s.size, g a⟩]
          (a + s.size) :=
        ⟨rfl, hpos, fun x h1 h2 => (hg x h1 h2).trans (update_in
          ⟨Nat.le_trans hin.1 h1, Nat.lt_of_lt_of_le h2 hin.2⟩).symm, rfl⟩
      let ⟨segs', cov', hr, hd, ht⟩ := access_fold hacc (aid := aid) (o := o)
        (acc := acc ++ [⟨a, s.size, g a⟩]) h.2.2.2 hcut.2 hc'
        (ha.append hnew)
      exact ⟨segs', cov', by
        rw [List.foldl_cons, hstep]
        exact hr, hd, ht⟩
    | false =>
      have hmiss : ¬ (0 < size ∧ a < off + size ∧ off < a + s.size) := by
        intro hh
        have : miriSegmentOverlaps off size s = true :=
          overlaps_iff.mpr ⟨hh.1, hpos, by rw [hoff]; exact hh.2.1,
            by rw [hoff]; exact hh.2.2⟩
        rw [ho] at this
        cases this
      have hstep : accessStep T P tag kind mode aid off size (acc, cov, none)
          s = (acc ++ [s], cov, none) := by
        unfold accessStep
        dsimp only
        rw [ho]
        rfl
      have hnew : Tiles (update off size g f) a [s] (a + s.size) := by
        refine ⟨hoff, hpos, fun x h1 h2 => ?_, rfl⟩
        rw [hbytes x h1 h2]
        refine (update_out fun hin => hmiss ⟨?_, ?_, ?_⟩).symm
        · exact Nat.pos_of_ne_zero fun h0 => by
            rw [h0] at hin
            exact lt_absurd hin.2 hin.1
        · exact Nat.lt_of_le_of_lt h1 hin.2
        · exact Nat.lt_of_le_of_lt hin.1 h2
      let ⟨segs', cov', hr, hd, ht⟩ := access_fold hacc (aid := aid) (o := o)
        (acc := acc ++ [s]) h.2.2.2 hcut.2 (hc.miss hpos hmiss)
        (ha.append hnew)
      exact ⟨segs', cov', by
        rw [List.foldl_cons, hstep]
        exact hr, hd, ht⟩

/-- Allocation `aid` has `len` bytes. Its borrow tree has the nodes `T`, and
the states that `f` gives for each byte. -/
@[expose] def TreeIs (st : MiriTbState) (aid : AllocId)
    (T : List MiriTopoNode) (f : Nat → List MiriTagEntry) (len : Nat) : Prop :=
  ∃ segs, miriFindAllocTree? aid st.allocTrees = some ⟨aid, T, segs⟩ ∧
    Tiles f 0 segs len

/-- The two states have the same tree for every allocation but `aid`. -/
@[expose] def SameElse (aid : AllocId) (st st' : MiriTbState) : Prop :=
  ∀ other, other ≠ aid → miriFindAllocTree? other st'.allocTrees =
    miriFindAllocTree? other st.allocTrees

theorem SameElse.trans {aid : AllocId} {st st' st'' : MiriTbState}
    (h : SameElse aid st st') (h' : SameElse aid st' st'') :
    SameElse aid st st'' :=
  fun other ho => (h' other ho).trans (h other ho)

theorem SameElse.replace {aid : AllocId} {st st' : MiriTbState}
    {t : MiriAllocTree} (ht : t.allocId = aid)
    (h : st'.allocTrees = miriReplaceAllocTree t st.allocTrees) :
    SameElse aid st st' := by
  intro other ho
  rw [h]
  exact Anneal.MirWp.miriFindAllocTree?_miriReplaceAllocTree_ne other t
    st.allocTrees (bool_eq_false_of_ne_true fun hb =>
      ho ((nat_eq_of_beq hb).symm.trans ht))

theorem SameElse.tree {aid other : AllocId} {st st' : MiriTbState}
    {T : List MiriTopoNode} {f : Nat → List MiriTagEntry} {len : Nat}
    (h : SameElse aid st st') (ho : other ≠ aid)
    (ht : TreeIs st other T f len) : TreeIs st' other T f len := by
  unfold TreeIs at ht
  unfold TreeIs
  rw [h other ho]
  exact ht

private theorem find_fold (aid : AllocId) (t : MiriAllocTree)
    (ht : t.allocId = aid) :
    ∀ (trees : List MiriAllocTree) (acc acc' : Option MiriAllocTree),
      (acc.isSome = true → acc' = some t) → (acc.isSome = false → acc' = none) →
      let r := trees.foldl
        (fun acc t => if Nat.beq t.allocId aid then some t else acc) acc
      let r' := (miriReplaceAllocTree t trees).foldl
        (fun acc t => if Nat.beq t.allocId aid then some t else acc) acc'
      (r.isSome = true → r' = some t) ∧ (r.isSome = false → r' = none)
  | [], _, _, h, h' => ⟨h, h'⟩
  | u :: rest, acc, acc', h, h' => by
    have hr := fun a a' h h' => find_fold aid t ht rest a a' h h'
    dsimp only [miriReplaceAllocTree, List.map, List.foldl] at hr
    dsimp only [miriReplaceAllocTree, List.map, List.foldl]
    rw [ht] at hr
    rw [ht]
    cases hb : Nat.beq u.allocId aid with
    | true =>
      rw [ite_true_of rfl, ite_true_of rfl, ht, nat_beq_refl, ite_true_of rfl]
      exact hr (some u) (some t) (fun _ => rfl) (fun h => nomatch h)
    | false =>
      have hu : (if false = true then t else u) = u := rfl
      rw [ite_false_of (fun h => nomatch h), hu, hb,
        ite_false_of (fun h => nomatch h)]
      exact hr acc acc' h h'

theorem find_replace_self {aid : AllocId} {t t' : MiriAllocTree}
    {trees : List MiriAllocTree} (ht : t'.allocId = aid)
    (h : miriFindAllocTree? aid trees = some t) :
    miriFindAllocTree? aid (miriReplaceAllocTree t' trees) = some t' := by
  have hf := (find_fold aid t' ht trees none none (fun h => nomatch h)
    (fun _ => rfl)).1
  unfold miriFindAllocTree? at h
  unfold miriFindAllocTree?
  exact hf (by rw [h]; rfl)

/-- What an access does once it has been through the segments. -/
private noncomputable def accessResult (st : MiriTbState) (aid : AllocId)
    (T : List MiriTopoNode) (size : Nat)
    (r : List MiriSegment × Nat × Option MiriTbError) :
    MiriTbResult MiriTbState :=
  let st' : MiriTbState :=
    ⟨st.frames, miriReplaceAllocTree ⟨aid, T, r.1⟩ st.allocTrees⟩
  match r.2.2 with
  | some err => .err st' err
  | none =>
    if Nat.beq r.2.1 size then .ok st' else .err st' (.uncoveredRange aid)

private theorem ranged_eq (st : MiriTbState) (aid : AllocId)
    (tag off size : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode) :
    miriPerformRangedAccess st aid tag off size kind mode =
      match miriFindAllocTree? aid st.allocTrees with
      | none => .err st (.uncoveredRange aid)
      | some t =>
        match miriFindTopoNode? tag t.tree with
        | none => .err st (.missingTag tag)
        | some _ =>
          accessResult st aid t.tree size
            ((miriSplitSegmentsAt off size t.segments).foldl
              (accessStep t.tree (miriProtectedTagsOnAlloc aid st.frames) tag
                kind mode aid off size) ([], 0, none)) := rfl

/-- An access that is permitted for every byte of the range succeeds, and
changes the states of those bytes only. -/
theorem TreeIs.access {st : MiriTbState} {aid : AllocId}
    {T : List MiriTopoNode} {f g : Nat → List MiriTagEntry} {len : Nat}
    (h : TreeIs st aid T f len) {P : List Nat} {tag off size : Nat}
    {kind : MiriAccessKind} {mode : MiriVisitMode}
    (hP : miriProtectedTagsOnAlloc aid st.frames = P)
    (htag : (miriFindTopoNode? tag T).isSome = true) (hb : off + size ≤ len)
    (hacc : ∀ x, off ≤ x → x < off + size → ∀ o n,
      miriPerformSegmentAccess T P tag kind mode ⟨o, n, f x⟩ =
        .ok ⟨o, n, g x⟩) :
    ∃ st', miriPerformRangedAccess st aid tag off size kind mode = .ok st' ∧
      st'.frames = st.frames ∧ TreeIs st' aid T (update off size g f) len ∧
      SameElse aid st st' := by
  let ⟨segs, hfind, ht⟩ := h
  have hsplit := Tiles.split off size (acc := []) (o := 0) (a := 0) rfl
    True.intro ht
  let ⟨segs', cov', hr, hc, ht'⟩ := access_fold (P := P) (tag := tag)
    (kind := kind) (mode := mode) (aid := aid) (T := T) hacc (acc := [])
    (o := 0) (cov := 0) hsplit.1 hsplit.2 (.inl ⟨Nat.zero_le _, rfl⟩) rfl
  refine ⟨⟨st.frames, miriReplaceAllocTree ⟨aid, T, segs'⟩ st.allocTrees⟩, ?_,
    rfl, ⟨segs', find_replace_self rfl hfind, ht'⟩, .replace rfl rfl⟩
  rw [ranged_eq, hfind]
  dsimp only
  cases hn : miriFindTopoNode? tag T with
  | none => rw [hn] at htag; cases htag
  | some _ =>
    have hr' : List.foldl (accessStep T P tag kind mode aid off size)
        ([], 0, none) (miriSplitSegmentsAt off size segs) =
          (segs', cov', none) := hr
    dsimp only
    rw [hP, hr', hc.done hb]
    unfold accessResult
    dsimp only
    rw [nat_beq_refl, ite_true_of rfl]

/-! ## Reborrows -/

private theorem overlaps_eq_inside {off size a x : Nat} {s : MiriSegment}
    (hcut : miriSegmentOverlaps off size s = true →
      off ≤ s.offset ∧ s.offset + s.size ≤ off + size)
    (ha : s.offset = a) (hpos : 0 < s.size) (h1 : a ≤ x) (h2 : x < a + s.size) :
    miriSegmentOverlaps off size s = inside off size x := by
  cases ho : miriSegmentOverlaps off size s with
  | true =>
    have hin := hcut ho
    rw [ha] at hin
    exact (inside_iff.mpr ⟨Nat.le_trans hin.1 h1,
      Nat.lt_of_lt_of_le h2 hin.2⟩).symm
  | false =>
    refine (inside_false fun hin => ?_).symm
    have : miriSegmentOverlaps off size s = true := by
      refine overlaps_iff.mpr ⟨?_, hpos, ?_, ?_⟩
      · exact Nat.pos_of_ne_zero fun h0 => by
          rw [h0] at hin
          exact lt_absurd hin.2 hin.1
      · rw [ha]
        exact Nat.lt_of_le_of_lt h1 hin.2
      · rw [ha]
        exact Nat.lt_of_le_of_lt hin.1 h2
    rw [ho] at this
    cases this

/-- The states of the tags of one byte after a reborrow through `parent`, where
the state of the new tag is `loc`. The ancestors keep no stronger record of
foreign accesses than `sifa`. -/
@[expose] def reborrowed (T : List MiriTopoNode) (parent new : Nat)
    (sifa : MiriSifa) (loc : MiriLocState) (entries : List MiriTagEntry) :
    List MiriTagEntry :=
  entries.map (fun e =>
    if miriNatListMem e.tag (miriAncestorPath T parent) then
      { e with loc := { e.loc with
          sifa := miriSifaEnsureNoStrongerThan e.loc.sifa sifa } }
    else e) ++ [{ tag := new, loc := loc }]

/-- A segment after a reborrow. -/
private def childSegment (T : List MiriTopoNode) (parent new : Nat)
    (sifa : MiriSifa) (spans : List MiriPreparedSpan) (outLoc : MiriLocState)
    (seg : MiriSegment) : MiriSegment :=
  ⟨seg.offset, seg.size, reborrowed T parent new sifa
    (miriSelectChildLocForSeg seg outLoc spans) seg.entries⟩

private theorem Tiles.child {f : Nat → List MiriTagEntry}
    {T : List MiriTopoNode} {parent new off size : Nat} {sifa : MiriSifa}
    {spans : List MiriPreparedSpan} {inLoc outLoc : MiriLocState}
    (hsel : ∀ seg, miriSelectChildLocForSeg seg outLoc spans =
      if miriSegmentOverlaps off size seg then inLoc else outLoc) :
    ∀ {segs : List MiriSegment} {a b : Nat},
      Tiles f a segs b → Cut off size segs →
      Tiles (fun x => reborrowed T parent new sifa
        (if inside off size x then inLoc else outLoc) (f x)) a
        (segs.map (childSegment T parent new sifa spans outLoc)) b
  | [], _, _, h, _ => h
  | s :: rest, a, b, h, hc => by
    refine ⟨h.1, h.2.1, fun x h1 h2 => ?_, Tiles.child hsel h.2.2.2 hc.2⟩
    unfold childSegment
    dsimp only
    rw [hsel, overlaps_eq_inside hc.1 h.1 h.2.1 h1 h2, h.2.2.1 x h1 h2]

/-- What a reborrow does once its spans are known. -/
private noncomputable def reborrowResult (mem : MemoryState) (st : MiriTbState)
    (fid : Option Nat) (aid : AllocId) (new parent : Nat)
    (spans : List MiriPreparedSpan) (outLoc : MiriLocState) (size : Nat) :
    MiriTbResult MiriTbState :=
  match miriCheckFrameOpt fid st.frames with
  | .error err => .err st err
  | .ok () =>
    let stReg := miriRegisterProtectorOpt st fid aid new
    match miriIsAllocLiveIn aid mem.allocations with
    | false => .err stReg (.deadOrMissingAlloc aid)
    | true =>
      match miriFindAllocation aid mem.allocations with
      | none => .err stReg (.deadOrMissingAlloc aid)
      | some a =>
        match miriFindAllocTree? aid st.allocTrees with
        | none => .err stReg (.uncoveredRange aid)
        | some t =>
          match miriFindTopoNode? new t.tree with
          | some _ => .err stReg (.duplicateTag new)
          | none =>
            match miriFindTopoNode? parent t.tree with
            | none => .err stReg (.missingTag parent)
            | some _ =>
              match miriRunInsideParentAccesses stReg aid parent
                (match a.mutability with | .shared => true | .mut => false)
                spans with
              | .err partialSt err => .err partialSt err
              | .ok st1 =>
                match miriFindAllocTree? aid st1.allocTrees with
                | none => .err st1 (.uncoveredRange aid)
                | some t1 =>
                  .ok ⟨st1.frames, miriReplaceAllocTree
                    ⟨aid, miriInsertChildTopo t1.tree parent new,
                      (miriSplitSegmentsAll spans t1.segments).map
                        (childSegment t1.tree parent new
                          (if Nat.beq size 0 then outLoc.sifa
                            else miriMinInsideOutsideSifa outLoc.sifa spans)
                          spans outLoc)⟩ st1.allocTrees⟩

private theorem prepared_eq (mem : MemoryState) (st : MiriTbState)
    (fid : Option Nat) (aid : AllocId) (new parent : Nat)
    (spans : List MiriPreparedSpan) (outLoc : MiriLocState) (size : Nat) :
    miriReborrowPrepared mem st fid aid new parent spans outLoc size =
      reborrowResult mem st fid aid new parent spans outLoc size := rfl

/-- A reborrow of `size` bytes through `parent`, if every byte permits the
access that it makes. -/
theorem TreeIs.reborrow {mem : MemoryState} {st : MiriTbState} {aid : AllocId}
    {T : List MiriTopoNode} {f g : Nat → List MiriTagEntry} {len : Nat}
    (h : TreeIs st aid T f len) {a : Allocation} {fid : Option Nat}
    {new parent off size : Nat} {kind : MiriRefKind} {mode : MiriRetagMode}
    {impl : Bool} {P : List Nat} {inLoc outLoc : MiriLocState}
    {access : MiriAccessKind}
    (hmem : miriFindAllocation aid mem.allocations = some a)
    (hlive : a.live = true)
    (hmut : miriKindIsRead access = false → a.mutability = .mut)
    (hfid : miriCheckFrameOpt fid st.frames = .ok ())
    (hP : miriProtectedTagsOnAlloc aid
      (miriRegisterProtectorOpt st fid aid new).frames = P)
    (hshould : miriShouldRetag kind false mode { isFreeze := true } = true)
    (hmode : miriModeMatchesProt mode (miriIsProtectedOpt fid) = true)
    (hin : miriInitialInsideLoc new
      (miriSelectRetagPerm kind true true (miriIsProtectedOpt fid)
        (miriIsProtectedOpt fid && impl)) (miriIsProtectedOpt fid) = .ok inLoc)
    (hout : miriInitialOutsideLoc new
      (miriSelectRetagPerm kind false true (miriIsProtectedOpt fid)
        (miriIsProtectedOpt fid && impl)) (miriIsProtectedOpt fid) =
          .ok outLoc)
    (haccess : miriAssociatedAccess (miriSelectRetagPerm kind true true
      (miriIsProtectedOpt fid) (miriIsProtectedOpt fid && impl)) = some access)
    (hnew : miriFindTopoNode? new T = none)
    (hparent : (miriFindTopoNode? parent T).isSome = true)
    (hsize : 0 < size) (hb : off + size ≤ len)
    (hacc : ∀ x, off ≤ x → x < off + size → ∀ o n,
      miriPerformSegmentAccess T P parent access .visitChildrenOfAccessed
        ⟨o, n, f x⟩ = .ok ⟨o, n, g x⟩) :
    ∃ st', miriReborrowTagRanged mem st fid aid new parent kind false mode impl
        { isFreeze := true } off size = .ok (st', new) ∧
      st'.frames = (miriRegisterProtectorOpt st fid aid new).frames ∧
      TreeIs st' aid (miriInsertChildTopo T parent new)
        (fun x => reborrowed T parent new
          (miriSifaEnsureNoStrongerThan outLoc.sifa inLoc.sifa)
          (if inside off size x then inLoc else outLoc)
          (update off size g f x)) len ∧
      SameElse aid st st' := by
  have hs0 : Nat.beq size 0 = false := by
    cases hz : Nat.beq size 0 with
    | false => rfl
    | true => rw [nat_eq_of_beq hz] at hsize; cases hsize
  have hregTrees : (miriRegisterProtectorOpt st fid aid new).allocTrees =
      st.allocTrees := by cases fid <;> rfl
  have hreg : TreeIs (miriRegisterProtectorOpt st fid aid new) aid T f len := by
    unfold TreeIs
    rw [hregTrees]
    exact h
  let ⟨st1, hr1, hf1, ht1, ho1⟩ := hreg.access hP hparent hb hacc
  let ⟨segs, hfind, _⟩ := h
  let ⟨segs1, hfind1, hseg1⟩ := ht1
  let sp : MiriPreparedSpan :=
    ⟨off, size, miriSelectRetagPerm kind true true (miriIsProtectedOpt fid)
      (miriIsProtectedOpt fid && impl), inLoc⟩
  have hsplit := Tiles.split off size (acc := []) (o := 0) (a := 0) rfl
    True.intro hseg1
  have hchild := Tiles.child (T := T) (parent := parent) (new := new)
    (sifa := miriSifaEnsureNoStrongerThan outLoc.sifa inLoc.sifa)
    (spans := [sp]) (inLoc := inLoc) (outLoc := outLoc) (off := off)
    (size := size) (fun _ => rfl) hsplit.1 hsplit.2
  refine ⟨⟨st1.frames, miriReplaceAllocTree
      ⟨aid, miriInsertChildTopo T parent new,
        (miriSplitSegmentsAt off size segs1).map
          (childSegment T parent new
            (miriSifaEnsureNoStrongerThan outLoc.sifa inLoc.sifa) [sp]
            outLoc)⟩ st1.allocTrees⟩, ?_, hf1,
    ⟨_, find_replace_self rfl hfind1, hchild⟩, ?_⟩
  · unfold miriReborrowTagRanged
    rw [hshould]
    have hprep : miriReborrowPrepared mem st fid aid new parent [sp] outLoc
        size = .ok ⟨st1.frames, miriReplaceAllocTree
      ⟨aid, miriInsertChildTopo T parent new,
        (miriSplitSegmentsAt off size segs1).map
          (childSegment T parent new
            (miriSifaEnsureNoStrongerThan outLoc.sifa inLoc.sifa) [sp]
            outLoc)⟩ st1.allocTrees⟩ := by
      rw [prepared_eq]
      unfold reborrowResult
      have hl : miriIsAllocLiveIn aid mem.allocations = true := by
        unfold miriIsAllocLiveIn
        rw [hmem]
        exact hlive
      have hrun : miriRunInsideParentAccesses
          (miriRegisterProtectorOpt st fid aid new) aid parent
          (match a.mutability with | .shared => true | .mut => false) [sp] =
            .ok st1 := by
        unfold miriRunInsideParentAccesses
        dsimp only [sp]
        rw [hs0, haccess]
        have hro : (!miriKindIsRead access &&
            (match a.mutability with | .shared => true | .mut => false)) =
              false := by
          cases hk : miriKindIsRead access with
          | true => rfl
          | false => rw [hmut hk]; rfl
        dsimp only
        rw [hro]
        dsimp only
        rw [hr1]
        rfl
      cases hn : miriFindTopoNode? parent T with
      | none => rw [hn] at hparent; cases hparent
      | some _ =>
        rw [hfid]
        dsimp only
        rw [hl, hmem]
        dsimp only
        rw [hfind]
        dsimp only
        rw [hnew, hn]
        dsimp only
        rw [hrun]
        dsimp only
        rw [hfind1, hs0]
        rfl
    have hnorm : miriNormalizeFreezeSpans size { isFreeze := true } =
        some [⟨0, size, true⟩] := by
      unfold miriNormalizeFreezeSpans
      rw [hs0]
      rfl
    have hspans : miriPrepareInsideSpans off new kind (miriIsProtectedOpt fid)
        (miriIsProtectedOpt fid && impl) [⟨0, size, true⟩] = .ok [sp] := by
      unfold miriPrepareInsideSpans
      dsimp only
      rw [hin]
      rfl
    dsimp only
    rw [hmode, hnorm]
    dsimp only
    rw [hspans]
    dsimp only
    rw [hout]
    dsimp only
    rw [hs0]
    have hif : (if false = true then [] else [sp]) = [sp] := rfl
    rw [hif, hprep]
    rfl
  · refine SameElse.trans ?_ (.replace rfl rfl)
    intro other hother
    rw [ho1 other hother, hregTrees]

/-- A reborrow of 0 bytes accesses nothing. -/
theorem TreeIs.reborrow_empty {mem : MemoryState} {st : MiriTbState}
    {aid : AllocId} {T : List MiriTopoNode} {f : Nat → List MiriTagEntry}
    {len : Nat} (h : TreeIs st aid T f len) {a : Allocation} {fid : Option Nat}
    {new parent off : Nat} {kind : MiriRefKind} {mode : MiriRetagMode}
    {impl : Bool} {outLoc : MiriLocState}
    (hmem : miriFindAllocation aid mem.allocations = some a)
    (hlive : a.live = true)
    (hfid : miriCheckFrameOpt fid st.frames = .ok ())
    (hshould : miriShouldRetag kind false mode { isFreeze := true } = true)
    (hmode : miriModeMatchesProt mode (miriIsProtectedOpt fid) = true)
    (hout : miriInitialOutsideLoc new
      (miriSelectRetagPerm kind false true (miriIsProtectedOpt fid)
        (miriIsProtectedOpt fid && impl)) (miriIsProtectedOpt fid) =
          .ok outLoc)
    (hnew : miriFindTopoNode? new T = none)
    (hparent : (miriFindTopoNode? parent T).isSome = true) :
    ∃ st', miriReborrowTagRanged mem st fid aid new parent kind false mode impl
        { isFreeze := true } off 0 = .ok (st', new) ∧
      st'.frames = (miriRegisterProtectorOpt st fid aid new).frames ∧
      TreeIs st' aid (miriInsertChildTopo T parent new)
        (fun x => reborrowed T parent new outLoc.sifa outLoc (f x)) len ∧
      SameElse aid st st' := by
  have hregTrees : (miriRegisterProtectorOpt st fid aid new).allocTrees =
      st.allocTrees := by cases fid <;> rfl
  let ⟨segs, hfind, hseg⟩ := h
  have hcut : ∀ segs, Cut 0 0 segs := fun segs => by
    induction segs with
    | nil => exact True.intro
    | cons s rest ih =>
      exact ⟨fun ho => absurd (overlaps_iff.mp ho).1 (Nat.lt_irrefl _), ih⟩
  have hchild := Tiles.child (T := T) (parent := parent) (new := new)
    (sifa := outLoc.sifa) (spans := []) (inLoc := outLoc) (outLoc := outLoc)
    (off := 0) (size := 0) (fun seg => by
      cases miriSegmentOverlaps 0 0 seg <;> rfl) hseg (hcut segs)
  refine ⟨⟨(miriRegisterProtectorOpt st fid aid new).frames,
      miriReplaceAllocTree ⟨aid, miriInsertChildTopo T parent new,
        segs.map (childSegment T parent new outLoc.sifa [] outLoc)⟩
          (miriRegisterProtectorOpt st fid aid new).allocTrees⟩, ?_, rfl,
    ⟨_, find_replace_self rfl (by rw [hregTrees]; exact hfind),
      hchild.congr fun x _ _ => ?_⟩, .replace rfl (by rw [hregTrees])⟩
  · unfold miriReborrowTagRanged
    rw [hshould]
    have hprep : miriReborrowPrepared mem st fid aid new parent [] outLoc 0 =
        .ok ⟨(miriRegisterProtectorOpt st fid aid new).frames,
          miriReplaceAllocTree ⟨aid, miriInsertChildTopo T parent new,
            segs.map (childSegment T parent new outLoc.sifa [] outLoc)⟩
              (miriRegisterProtectorOpt st fid aid new).allocTrees⟩ := by
      rw [prepared_eq]
      unfold reborrowResult
      have hl : miriIsAllocLiveIn aid mem.allocations = true := by
        unfold miriIsAllocLiveIn
        rw [hmem]
        exact hlive
      cases hn : miriFindTopoNode? parent T with
      | none => rw [hn] at hparent; cases hparent
      | some _ =>
        rw [hfid]
        dsimp only
        rw [hl, hmem]
        dsimp only
        rw [hfind]
        dsimp only
        rw [hnew, hn]
        dsimp only [miriRunInsideParentAccesses]
        rw [hregTrees, hfind]
        rfl
    have hnorm : miriNormalizeFreezeSpans 0 { isFreeze := true } = some [] :=
      rfl
    have hspans : miriPrepareInsideSpans off new kind (miriIsProtectedOpt fid)
        (miriIsProtectedOpt fid && impl) [] = .ok [] := rfl
    dsimp only
    rw [hmode, hnorm]
    dsimp only
    rw [hspans]
    dsimp only
    rw [hout]
    exact congrArg (fun r : MiriTbResult MiriTbState => match r with
      | .ok st' => MiriTbResult.ok (st', new)
      | .err partialSt err => .err (partialSt, new) err) hprep
  · cases inside 0 0 x <;> rfl

/-! ## Protectors -/

/-- What the release of the protected tag `tag` does to one segment. -/
@[expose] def releaseSegment (T : List MiriTopoNode) (P : List Nat) (tag : Nat)
    (seg : MiriSegment) : MiriTbResult MiriSegment :=
  match miriFindTagEntry? tag seg.entries with
  | none => .err seg (.missingTag tag)
  | some e =>
    match miriAssociatedAccess e.loc.perm with
    | none => .ok seg
    | some kind =>
      if e.loc.accessed then
        miriPerformSegmentAccess T P tag kind .skipChildrenOfAccessed seg
      else .ok seg

/-- What a release does to one more segment. -/
private def releaseStep (T : List MiriTopoNode) (P : List Nat) (tag : Nat)
    (acc : List MiriSegment × Option MiriTbError) (seg : MiriSegment) :
    List MiriSegment × Option MiriTbError :=
  match acc.2 with
  | some err => (acc.1 ++ [seg], some err)
  | none =>
    match miriFindTagEntry? tag seg.entries with
    | none => (acc.1 ++ [seg], some (.missingTag tag))
    | some e =>
      match miriAssociatedAccess e.loc.perm with
      | none => (acc.1 ++ [seg], none)
      | some kind =>
        if e.loc.accessed then
          match miriPerformSegmentAccess T P tag kind .skipChildrenOfAccessed
              seg with
          | .ok seg' => (acc.1 ++ [seg'], none)
          | .err partialSeg err => (acc.1 ++ [partialSeg], some err)
        else (acc.1 ++ [seg], none)

private theorem release_step {T : List MiriTopoNode} {P : List Nat} {tag : Nat}
    {acc : List MiriSegment} {seg seg' : MiriSegment}
    (h : releaseSegment T P tag seg = .ok seg') :
    releaseStep T P tag (acc, none) seg = (acc ++ [seg'], none) := by
  unfold releaseSegment at h
  unfold releaseStep
  dsimp only
  cases he : miriFindTagEntry? tag seg.entries with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    dsimp only at h
    dsimp only
    cases hk : miriAssociatedAccess e.loc.perm with
    | none => rw [hk] at h; cases h; rfl
    | some kind =>
      rw [hk] at h
      dsimp only at h
      dsimp only
      cases ha : e.loc.accessed with
      | false => rw [ha] at h; cases h; rfl
      | true =>
        rw [ha] at h
        rw [ite_true_of rfl] at h
        rw [ite_true_of rfl]
        rw [h]

private theorem release_fold {f g : Nat → List MiriTagEntry}
    {T : List MiriTopoNode} {P : List Nat} {tag : Nat} :
    ∀ {segs acc : List MiriSegment} {o a b : Nat},
      (∀ x, a ≤ x → x < b → ∀ o n,
        releaseSegment T P tag ⟨o, n, f x⟩ = .ok ⟨o, n, g x⟩) →
      Tiles f a segs b → Tiles g o acc a →
      ∃ segs', segs.foldl (releaseStep T P tag) (acc, none) = (segs', none) ∧
        Tiles g o segs' b
  | [], acc, _, _, _, _, h, ha => by
    cases h
    exact ⟨acc, rfl, ha⟩
  | s :: rest, acc, o, a, b, hrel, h, ha => by
    have hpos := h.2.1
    have hle := h.2.2.2.le
    have hlt : a < a + s.size := Nat.lt_add_of_pos_right hpos
    have hself : s.entries = f a := h.2.2.1 a (Nat.le_refl _) hlt
    have hx := hrel a (Nat.le_refl _) (Nat.lt_of_lt_of_le hlt hle) a s.size
    have hstep := release_step (acc := acc) hx
    rw [← segment_eq h.1 hself] at hstep
    have hnew : Tiles g a [⟨a, s.size, g a⟩] (a + s.size) := by
      refine ⟨rfl, hpos, fun x h1 h2 => ?_, rfl⟩
      have hy := hrel x h1 (Nat.lt_of_lt_of_le h2 hle) a s.size
      rw [← hself.symm.trans (h.2.2.1 x h1 h2), hx] at hy
      injection hy with hy
      injection hy with _ _ hy
    let ⟨segs', hr, ht⟩ := release_fold (segs := rest)
      (acc := acc ++ [⟨a, s.size, g a⟩]) (o := o)
      (fun x h1 h2 => hrel x (Nat.le_trans (Nat.le_add_right _ _) h1) h2)
      h.2.2.2 (ha.append hnew)
    exact ⟨segs', by rw [List.foldl_cons, hstep]; exact hr, ht⟩

/-- What a release does once it has been through the segments. -/
private noncomputable def releaseResult (st : MiriTbState) (aid : AllocId)
    (T : List MiriTopoNode) (r : List MiriSegment × Option MiriTbError) :
    MiriTbResult MiriTbState :=
  let st' : MiriTbState :=
    ⟨st.frames, miriReplaceAllocTree ⟨aid, T, r.1⟩ st.allocTrees⟩
  match r.2 with
  | none => .ok st'
  | some err => .err st' err

private theorem release_eq (st : MiriTbState) (aid : AllocId) (tag : Nat) :
    miriReleaseOneProtector st aid tag =
      match miriFindAllocTree? aid st.allocTrees with
      | none => .err st (.uncoveredRange aid)
      | some t =>
        match miriFindTopoNode? tag t.tree with
        | none => .err st (.missingTag tag)
        | some _ =>
          releaseResult st aid t.tree (t.segments.foldl
            (releaseStep t.tree (miriProtectedTagsOnAlloc aid st.frames) tag)
              ([], none)) := rfl

/-- The release of a protected tag, if every byte permits its access. -/
theorem TreeIs.release {st : MiriTbState} {aid : AllocId}
    {T : List MiriTopoNode} {f g : Nat → List MiriTagEntry} {len : Nat}
    (h : TreeIs st aid T f len) {P : List Nat} {tag : Nat}
    (hP : miriProtectedTagsOnAlloc aid st.frames = P)
    (htag : (miriFindTopoNode? tag T).isSome = true)
    (hrel : ∀ x, x < len → ∀ o n,
      releaseSegment T P tag ⟨o, n, f x⟩ = .ok ⟨o, n, g x⟩) :
    ∃ st', miriReleaseOneProtector st aid tag = .ok st' ∧
      st'.frames = st.frames ∧ TreeIs st' aid T g len ∧
      SameElse aid st st' := by
  let ⟨segs, hfind, ht⟩ := h
  let ⟨segs', hr, ht'⟩ := release_fold (P := P) (tag := tag) (T := T) (g := g)
    (acc := []) (o := 0) (fun x _ hx => hrel x hx) ht rfl
  refine ⟨⟨st.frames, miriReplaceAllocTree ⟨aid, T, segs'⟩ st.allocTrees⟩, ?_,
    rfl, ⟨segs', find_replace_self rfl hfind, ht'⟩, .replace rfl rfl⟩
  rw [release_eq, hfind]
  dsimp only
  cases hn : miriFindTopoNode? tag T with
  | none => rw [hn] at htag; cases htag
  | some _ =>
    dsimp only
    rw [hP, hr]
    rfl

end Anneal.MiriTreeBorrows.Segments

end
