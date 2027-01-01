-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Tree
import Anneal.NatBitwise

namespace Decode
open Spec

theorem number {w n : Nat} (h : n < 256 ^ w) (tail : Bytes) :
    readNat w (little w n ++ tail) = n := by
  induction w generalizing n with
  | zero =>
    have e : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst n
    rfl
  | succ w ih =>
    have small : n / 256 < 256 ^ w := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      exact h
    change (BitVec.ofNat 8 n).toNat +
      256 * readNat w (little w (n / 256) ++ tail) = n
    rw [ih small]
    exact Nat.mod_add_div n 256

theorem split {x y k : Nat} (h : x < k) :
    (x + k * y) % k = x ∧ (x + k * y) / k = y := by
  refine ⟨(Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h), ?_⟩
  rw [Nat.mul_comm]
  apply Nat.div_eq_of_lt_le (Nat.le_add_left _ _)
  rw [Nat.succ_mul, Nat.add_comm]
  exact Nat.add_lt_add_left h _

private theorem bounded {x y k m : Nat} (h : x < k) (l : y < m) :
    x + k * y < k * m := by
  have a := Nat.add_lt_add_left h (k * y)
  rw [Nat.add_comm (k * y) x, ← Nat.mul_succ] at a
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left k l)

-- The page order shifts the twenty-bit index mask. The byte decoder
-- and both MIR profiles use the resulting low bits.
open Anneal.NatBitwise in
theorem rightMask (k : Nat) :
    Nat.shiftRight 1048575 k = Nat.pow 2 (20 - k) - 1 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_shiftRight, testBit_two_pow_sub_one]
  have h := testBit_two_pow_sub_one 20 (i + k)
  rw [show Nat.testBit 1048575 (i + k) = decide (i + k < 20) from h]
  cases Nat.lt_or_ge (i + k) 20 with
  | inl a =>
    rw [decide_eq_true a, decide_eq_true (Nat.lt_sub_iff_add_lt.mpr a)]
  | inr a =>
    rw [decide_eq_false (Nat.not_lt_of_ge a),
      decide_eq_false (fun e => Nat.not_lt_of_ge a
        (Nat.lt_sub_iff_add_lt.mp e))]

theorem page {p : Page} (h : p.valid) (tail : Bytes) :
    readNumber (p.encode ++ tail) = p := by
  have hp : 0 < 2 ^ p.order := Nat.pow_pos (by decide)
  have room : p.index < 1048576 / 2 ^ p.order :=
    (Nat.le_div_iff_mul_le hp).mpr h.2.2
  have hi : p.index < 1048576 :=
    Nat.lt_of_lt_of_le room (Nat.div_le_self _ _)
  have low : p.index + 1048576 * p.region < 576460752303423488 :=
    Nat.lt_of_lt_of_le (bounded hi h.1) (by decide)
  have order : p.order < 32 := Nat.lt_of_le_of_lt h.2.1 (by decide)
  have fits : p.index + 1048576 * p.region + 576460752303423488 * p.order <
      256 ^ 8 := bounded low order
  have eq : p.index + 1048576 * p.region + 576460752303423488 * p.order =
      p.index + 1048576 * (p.region + 1048576 * (524288 * p.order)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc 1048576 524288, ← Nat.mul_assoc,
      Nat.add_assoc]
  unfold readNumber Page.encode
  rw [number fits]
  have bits := split (y := p.order) low
  have lo := split (y := p.region + 1048576 * (524288 * p.order)) hi
  have top := split (y := 524288 * p.order) h.1
  have dvd : 2 ^ (20 - p.order) ∣ 1048576 :=
    Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
  have units : 1048576 / 2 ^ p.order = 2 ^ (20 - p.order) :=
    Nat.pow_div h.2.1 (by decide : 0 < 2)
  change Page.mk ((_ / 1048576) % 1048576)
    (_ % (2 ^ (20 - _ / 576460752303423488))) (_ / 576460752303423488) = p
  rw [bits.2, eq, lo.2, top.1, ← Nat.mod_mod_of_dvd _ dvd, lo.1,
    ← units, Nat.mod_eq_of_lt room]

theorem numbers {ps : List Page} (ok : ∀ q, q ∈ ps → q.valid) (tail : Bytes) :
    readNumbers ps.length (ps.flatMap Page.encode ++ tail) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have len : p.encode.length = 8 := Tree.little_length _ _
    rw [List.length_cons, readNumbers, List.flatMap_cons, List.append_assoc,
      page (ok p (.head _)), List.drop_left' len,
      ih (fun q hq => ok q (.tail _ hq))]

-- The offset table and the data need not end at the end of the page.
-- In particular, the value table and the values follow the key columns.
private theorem column {width : Option Nat} {xs : List Bytes} {pos : Nat}
    (h : fitsColumn width pos xs) (rest tail : Bytes) :
    readColumn width xs.length pos (offsets width pos xs ++ rest)
      (xs.flatten ++ tail) = (xs, tail) := by
  induction xs generalizing pos rest with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.flatten_cons, List.append_assoc,
      readColumn.eq_def]
    cases width with
    | some w =>
      have len : w = x.length := (h x (.head _)).symm
      have next : fitsColumn (some w) (pos + x.length) xs :=
        fun y hy => h y (.tail _ hy)
      dsimp only
      subst w
      rw [List.take_left, List.drop_left]
      exact congrArg (fun a : List Bytes × Bytes => (x :: a.1, a.2))
        (ih next (rest.drop 4))
    | none =>
      change pos + (x :: xs).flatten.length < 4294967296 at h
      rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at h
      have last : pos + x.length < 256 ^ 4 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
      have next : fitsColumn none (pos + x.length) xs := h
      dsimp only
      rw [show offsets none pos (x :: xs) =
          little 4 (pos + x.length) ++ offsets none (pos + x.length) xs
            from rfl,
        List.append_assoc, number last, Nat.add_sub_cancel_left,
        List.take_left, List.drop_left,
        List.drop_left' (Tree.little_length _ _)]
      exact congrArg (fun a : List Bytes × Bytes => (x :: a.1, a.2))
        (ih next rest)

private theorem unzip (xs : List Entry) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs.map Prod.fst).zip (xs.map Prod.snd) = x :: xs
    rw [ih]

private theorem leafData {c : Config} {n : Nat} {ks vs : List Bytes}
    (nk : ks.length = n) (nv : vs.length = n)
    (hk : fitsColumn c.keyWidth (keyStart c n) ks)
    (hv : fitsColumn c.valueWidth (keyStart c n + ks.flatten.length) vs)
    (head tail : Bytes) (hh : head.length = 4) :
    let kt := offsets c.keyWidth (keyStart c n) ks
    let vt := offsets c.valueWidth (keyStart c n + ks.flatten.length) vs
    readLeaf c n (head ++ kt ++ vt ++ ks.flatten ++ vs.flatten ++ tail) =
      .leaf (ks.zip vs) := by
  intro kt vt
  have a : kt.length = offsetBytes n c.keyWidth.isSome :=
    (Tree.offset_length _ _ _).trans (by rw [nk])
  have b : vt.length = offsetBytes n c.valueWidth.isSome :=
    (Tree.offset_length _ _ _).trans (by rw [nv])
  have k := column hk (vt ++ (ks.flatten ++ (vs.flatten ++ tail)))
    (vs.flatten ++ tail)
  have v := column hv (ks.flatten ++ (vs.flatten ++ tail)) tail
  rw [nk] at k
  rw [nv] at v
  unfold readLeaf
  dsimp only
  simp only [List.append_assoc, List.drop_left' hh, List.drop_left' a,
    List.drop_left' b]
  rw [k]
  exact congrArg (fun t : List Bytes × Bytes => Node.leaf (ks.zip t.1)) v

-- Reading a complete image needs no allocation-size premise. In
-- particular, the unused suffix may disappear in an inline collection.
theorem leafCopy {c : Config} {s : Store} {p : Page} {xs : List Entry}
    (count : xs.length < 65536)
    (hk : fitsColumn c.keyWidth (keyStart c xs.length) (xs.map Prod.fst))
    (hv : fitsColumn c.valueWidth (keyStart c xs.length + (xs.map Prod.fst).flatten.length)
      (xs.map Prod.snd)) {pad tail} (data : s p = some (image c pad xs ++ tail)) :
    readPage c s p = some (.leaf xs) := by
  let head := [1, pad] ++ little 2 xs.length
  have size : head.length = 4 := rfl
  have r := leafData (c := c) (List.length_map Prod.fst)
    (List.length_map Prod.snd) hk hv
    head tail size
  rw [unzip] at r
  have n : readNat 2 ((image c pad xs ++ tail).drop 2) = xs.length := by
    unfold image
    simp only [List.append_assoc]
    exact number (w := 2) count _
  unfold readPage
  rw [data]
  dsimp only
  rw [n]
  exact congrArg some r

theorem leaf {c : Config} {s : Store} {p : Page} {xs : List Entry}
    (h : Spec.leaf c s p xs) : readPage c s p = some (.leaf xs) := by
  let ⟨_, count, _, hk, hv, pad, _, _, tail, data, _⟩ := h
  exact leafCopy count hk hv data

private theorem branchData {c : Config} {ps : List Page} {ks : List Bytes}
    (np : ps.length = ks.length + 1) (ok : ∀ p, p ∈ ps → p.valid)
    (hk : fitsColumn c.keyWidth
      (8 + 24 * (ks.length + 1) + offsetBytes ks.length c.keyWidth.isSome) ks)
    (head sums tail : Bytes) (hh : head.length = 8)
    (hs : sums.length = 16 * ps.length) :
    let pos := 8 + 24 * (ks.length + 1) +
      offsetBytes ks.length c.keyWidth.isSome
    readBranch c ks.length (head ++ sums ++ ps.flatMap Page.encode ++
        offsets c.keyWidth pos ks ++ ks.flatten ++ tail) =
      .branch ps ks := by
  intro pos
  have size := Tree.pages_length ps
  have pages := numbers ok (offsets c.keyWidth pos ks ++ (ks.flatten ++ tail))
  rw [np] at hs size pages
  unfold readBranch
  dsimp only
  simp only [List.append_assoc, List.drop_left' hh, List.drop_left' hs,
    List.drop_left' size, List.drop_left' (Tree.offset_length _ _ _)]
  rw [pages, column hk]

theorem branch {c : Config} {s : Store} {p : Page} {ps : List Page}
    {ks : List Bytes} {used : Bytes} (h : Spec.branch c s p ps ks used)
    (ok : ∀ q, q ∈ ps → q.valid) : readPage c s p = some (.branch ps ks) := by
  let ⟨_, count, np, hk, store, pad, rest, sums, hr, hs, b⟩ := h
  let ⟨_, _, tail, data, _⟩ := store
  let head := [2, pad] ++ little 2 ks.length ++ rest
  have size : head.length = 8 := by
    unfold head
    rw [List.length_append, hr]
    rfl
  have r := branchData (c := c) np ok hk head sums tail size hs
  have n : readNat 2 ((used ++ tail).drop 2) = ks.length := by
    rw [b]
    simp only [List.append_assoc]
    exact number (w := 2) count _
  unfold readPage
  rw [data]
  dsimp only
  rw [n, b]
  exact congrArg some r

-- Rebuild just the child arrays. The suffix starts immediately after
-- the last child number, including when there is no offset table.
private theorem rewrite_array {ps : List Page} (move : Page → Page)
    (ok : ∀ p, p ∈ ps → p.valid) (head sums data fresh : Bytes)
    (hh : head.length = 8) (hs : sums.length = 16 * ps.length) :
    rewriteChildren move ps.length
        (head ++ sums ++ ps.flatMap Page.encode ++ data) fresh =
      head ++ fresh ++ (ps.map move).flatMap Page.encode ++ data := by
  unfold rewriteChildren
  dsimp only
  simp only [List.append_assoc, List.take_left' hh, List.drop_left' hh,
    List.drop_left' hs, numbers ok, List.drop_left' (Tree.pages_length ps)]

theorem copied_branch {c : Config} {s next : Store} {p : Page}
    {ps : List Page} {ks : List Bytes} {raw : Bytes} {move : Page → Page}
    (source : Spec.branch c s p ps ks raw) (ok : ∀ q, q ∈ ps → q.valid)
    (valid : (move p).valid) (same : (move p).order = p.order)
    (copy : ∀ bs, s p = some bs → Copied move bs (next (move p))) :
    ∃ used, Spec.branch c next (move p) (ps.map move) ks used := by
  let ⟨ne, count, np, hk, store, pad, rest, sums, hr, hs, b⟩ := source
  let ⟨_, positive, tail, data, room, fits⟩ := store
  let head := [2, pad] ++ little 2 ks.length ++ rest
  let pos := 8 + 24 * (ks.length + 1) + offsetBytes ks.length c.keyWidth.isSome
  let suffix := offsets c.keyWidth pos ks ++ ks.flatten
  have size : head.length = 8 := by
    unfold head
    rw [List.length_append, hr]
    rfl
  have form : raw = head ++ sums ++ ps.flatMap Page.encode ++ suffix :=
    b.trans (List.append_assoc _ _ _)
  have kind : ((raw ++ tail).headD 0).toNat = 2 := by rw [b]; rfl
  have n : readNat 2 ((raw ++ tail).drop 2) + 1 = ps.length := by
    rw [np, b]
    simp only [List.append_assoc]
    exact congrArg Nat.succ (number (w := 2) count _)
  have result := copy _ data
  unfold Copied at result
  rw [kind] at result
  dsimp only at result
  rw [n] at result
  let ⟨fresh, length, out⟩ := result
  let used := head ++ fresh ++ (ps.map move).flatMap Page.encode ++ suffix
  have total : (used ++ tail).length = (raw ++ tail).length := by
    unfold used
    rw [form]
    simp only [List.length_append, Tree.pages_length, List.length_map,
      length, hs]
  rw [form, List.append_assoc _ suffix,
    rewrite_array move ok head sums (suffix ++ tail) fresh size hs,
    ← List.append_assoc _ suffix] at out
  refine ⟨used, ne, count, (List.length_map _).trans np, hk,
    ⟨valid, positive, tail, out, ?_, ?_⟩, pad, rest, fresh, hr, ?_, ?_⟩
  · rw [total, same, room]
  · rw [total]
    exact fits
  · rw [List.length_map, length]
  · exact (List.append_assoc _ _ _).symm

private theorem valid_root {c : Config} {s : Store} {h : Nat} {v : View}
    (tree : WellFormedTree c s h v) : v.root.valid := by
  cases h with
  | zero =>
    let ⟨_, _, _, _, _, _, _, stored⟩ := tree
    exact stored.1
  | succ _ =>
    let ⟨_, _, _, bytes, _⟩ := tree
    exact bytes.2.2.2.2.1.1

theorem roots {c : Config} {s : Store} {h : Nat} {vs : List View}
    (kids : subtrees c s h vs) :
    ∀ q, q ∈ vs.map View.root → q.valid := by
  induction vs with
  | nil => intro q hq; cases hq
  | cons v vs ih =>
    intro q hq
    cases List.mem_cons.mp hq with
    | inl e => cases e; exact valid_root (kids v (.head _))
    | inr ht => exact ih (fun u hu => kids u (.tail v hu)) q ht

theorem children {get : Page → Option View} {vs : List View}
    (all : ∀ v, v ∈ vs → get v.root = some v) :
    readChildren get (vs.map View.root) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, readChildren, all v (.head _),
      ih (fun t ht => all t (.tail v ht))]
    rfl

theorem reconstruct {c : Config} {s : Store} {h : Nat} {t : View}
    (tree : WellFormedTree c s h t) :
    ∀ fuel, readTree c s fuel t.root = if h < fuel then some t else none := by
  induction h generalizing t with
  | zero =>
    let ⟨hn, data⟩ := tree
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [readTree, leaf data, ite_eq_left (Nat.zero_lt_succ _)]
      rw [← hn]
  | succ h ih =>
    let ⟨vs, ks, used, data, part, rows, below, _, kids⟩ := tree
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [readTree, branch data (roots kids)]
      dsimp only
      cases Nat.lt_or_ge h fuel with
      | inl enough =>
        have ok : ∀ v, v ∈ vs → readTree c s fuel v.root = some v := by
          intro v hv
          rw [ih (kids v hv), ite_eq_left enough]
        rw [children ok, ite_eq_left (Nat.succ_lt_succ enough)]
        change some (View.mk t.root (vs.flatMap View.pages) (contents vs)) = _
        rw [← below, ← rows]
      | inr short =>
        have first : ∃ v rest, vs = v :: rest := by
          cases part <;> exact ⟨_, _, rfl⟩
        let ⟨v, rest, he⟩ := first
        subst vs
        rw [List.map_cons, readChildren, ih (kids v (.head _)),
          ite_eq_right (Nat.not_lt_of_ge short),
          ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_succ short))]
        rfl

private theorem height {c : Config} {s : Store} {h k : Nat} {t u : View}
    (a : WellFormedTree c s h t) (b : WellFormedTree c s k u)
    (e : t.root = u.root) : k ≤ h ∧ t = u := by
  have both := reconstruct a (h + 1)
  rw [e, reconstruct b, ite_eq_left (Nat.lt_succ_self h)] at both
  split at both
  · rename_i fits
    exact ⟨Nat.le_of_lt_succ fits, (Option.some.inj both).symm⟩
  · cases both

theorem law : DecodingLaw := by
  refine ⟨fun _ _ _ _ data => leaf data,
    fun _ _ _ _ _ _ data => branch data, ?_⟩
  intro c s h t a
  refine ⟨reconstruct a, ?_⟩
  intro k u b e
  let ⟨le, same⟩ := height a b e
  exact ⟨Nat.le_antisymm (height b a e.symm).1 le, same⟩

end Decode
