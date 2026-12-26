-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillInputSpec
import Init.Data.List.Lemmas
import LeafEraseProofs
import LeafEditProofs

namespace TreeFlow.Fill
open Spec Dispatch FillMir LeafErase PlanDelete

def copyNodes (a : Branch) (i : Nat) :=
  Run body_7 unit 3
    (pack [(1, branchBuilder), (2, a.rd), (8, .range i a.ps.length)])

def copyKeys (a : Branch) (i : Nat) :=
  Run body_7 unit 16
    (pack [(1, branchBuilder), (2, a.rd), (35, .range i (a.ps.length - 1))])

private theorem pushKeys (a : Branch) (i : Nat) (ks : List Bytes)
    (len : i + ks.length = a.ps.length - 1) :
    copyKeys a i (keys a i ks) := by
  induction ks generalizing i with
  | nil =>
    have stop : a.ps.length - 1 ≤ i := Nat.le_of_eq len.symm
    exact .stop rfl stop (.jump rfl (.done rfl rfl))
  | cons k ks ih =>
    have rem : i + 1 + ks.length = a.ps.length - 1 := by
      rw [Nat.add_right_comm]; exact len
    have more : i < a.ps.length - 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    exact .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 35] (ih _ rem)))))))

private theorem pushNodes (a : Branch) (i : Nat) (ps : List Page)
    (len : i + ps.length = a.ps.length)
    (valid : a.ps.length = a.ks.length + 1) :
    copyNodes a i (nodes a i ps ++ count a :: keys a 0 a.ks) := by
  induction ps generalizing i with
  | nil =>
    have stop : a.ps.length ≤ i := Nat.le_of_eq len.symm
    have room : ¬a.ps.length < 1 := Nat.not_lt_of_ge
      (by rw [valid]; exact Nat.succ_pos _)
    have size : 0 + a.ks.length = a.ps.length - 1 := by
      rw [valid, Nat.zero_add, Nat.add_sub_cancel]
    exact .stop rfl stop (.jump rfl (.call rfl (.check rfl room (.jump rfl
      (.jump rfl (.trim [1, 2, 35] (pushKeys a 0 _ size)))))))
  | cons p ps ih =>
    have rem : i + 1 + ps.length = a.ps.length := by
      rw [Nat.add_right_comm]; exact len
    have more : i < a.ps.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    exact .more rfl more (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.trim [1, 2, 8] (ih _ rem)))))))))

theorem pushAll (a : Branch)
    (valid : a.ps.length = a.ks.length + 1) : PushAll a := by
  exact .call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 8] (pushNodes a 0 _ (Nat.zero_add _) valid))))

theorem leafStart (c : Config) (r : Nat) (small : r < 2^58) : LeafStart c r :=
  ⟨Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 32),
   .done rfl rfl, .call rfl (.done rfl rfl)⟩

theorem branchStart (c : Config) (r : Nat) (more : 1 ≤ r)
    (small : r < 2^58) : BranchStart c r := by
  have bound := Nat.lt_of_le_of_lt (Nat.sub_le r 1) small
  refine ⟨Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 32),
    Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < 32),
    .done rfl rfl, .done rfl rfl, ?_⟩
  exact .call rfl (.check rfl (Nat.not_lt_of_ge more) (.call rfl (.done rfl rfl)))

theorem addRow (c : Config) (r n k v : Nat) (x : Entry)
    (count : n + 1 < 2^64) (key : k + x.1.length < 2^64)
    (value : v + x.2.length < 2^64) : AddRow c r n k v x := by
  refine ⟨.check rfl (Nat.not_le_of_gt count) (.jump rfl (.cut ⟨_,rfl,rfl⟩)), ?_⟩
  exact .jump rfl (.check rfl (Nat.not_le_of_gt key) (.jump rfl
    (.check rfl (Nat.not_le_of_gt value) (.call rfl (.cut ⟨_,rfl,rfl⟩)))))

theorem addChild (c : Config) (r n m k : Nat) (x : Child)
    (count : n + 1 < 2^64) : AddChild c r n m k x :=
  ⟨.check rfl (Nat.not_le_of_gt count) (.jump rfl (.cut ⟨_,rfl,rfl⟩)),
    .call rfl (.done rfl rfl)⟩

theorem addKey (c : Config) (r n m k : Nat) (s : Bytes)
    (count : m + 1 < 2^64) (key : k + s.length < 2^64) :
    AddKey c r n m k s := by
  refine ⟨.check rfl (Nat.not_le_of_gt count) (.jump rfl (.cut ⟨_,rfl,rfl⟩)), ?_⟩
  exact .jump rfl (.jump rfl (.jump rfl (.check rfl (Nat.not_le_of_gt key)
    (.call rfl (.cut ⟨_,rfl,rfl⟩)))))

theorem replace (c : Config) (r n m k i : Nat) (x : Child) (ok : i < n) :
    Replace c r n m k i x :=
  ⟨.yes rfl ok (.jump rfl (.done rfl rfl)), .call rfl (.done rfl rfl)⟩

private theorem beyond (r : Redirect) (ps : List Page) (i : Nat) (lt : r.i < i) :
    zipped r.a.sum i ps = zipped r.sums i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have same : r.sums i = r.a.sum i := ite_eq_right (Nat.ne_of_gt lt)
    rw [zipped, zipped, same, ih _ (Nat.lt_succ_of_lt lt)]

private theorem update (r : Redirect) (ps : List Page) (i j : Nat)
    (atSlot : i + j = r.i) :
    (zipped r.a.sum i ps).set j (r.child, stale) =
      zipped r.sums i (ps.set j r.child) := by
  induction ps generalizing i j with
  | nil => rfl
  | cons p ps ih =>
    cases j with
    | zero =>
      have eq : i = r.i := atSlot
      have same : r.sums i = stale := ite_eq_left eq
      have later : r.i < i + 1 := by rw [eq]; exact Nat.lt_succ_self _
      change (r.child, stale) :: zipped r.a.sum (i + 1) ps =
        (r.child, r.sums i) :: zipped r.sums (i + 1) ps
      rw [same, beyond r _ _ later]
    | succ j =>
      have lt : i < r.i := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right
        (Nat.succ_pos j)) atSlot
      have same : r.sums i = r.a.sum i := ite_eq_right (Nat.ne_of_lt lt)
      have loc : i + 1 + j = r.i := by rw [Nat.add_right_comm]; exact atSlot
      change (p, r.a.sum i) :: (zipped r.a.sum (i + 1) ps).set j (r.child, stale) =
        (p, r.sums i) :: zipped r.sums (i + 1) (ps.set j r.child)
      rw [same, ih _ _ loc]

theorem redirected (r : Redirect) (count : r.a.ps.length = r.a.ks.length + 1)
    (atI : r.a.ps[r.i]? = some r.before) : Redirected r :=
  ⟨pushAll _ count, replace _ _ _ _ _ _ _ (List.getElem?_eq_some_iff.mp atI).1,
    update r _ _ _ (Nat.zero_add _)⟩

-- Loop invariant at range_next and at the guarded subscript. The
-- original deletion slice is never rewritten or shortened.
def scanning (rd : Data) (ids : List Nat) (n i j : Nat) :=
  pack [(1, leafBuilder), (2, rd), (3, indices ids), (13, .word j),
    (19, .range i n)]

def checking (rd : Data) (ids : List Nat) (n i j : Nat) :=
  pack [(1, leafBuilder), (2, rd), (3, indices ids), (13, .word j),
    (19, .range (i + 1) n), (27, .word i), (35, .word j)]

def compared (s : Regs) (v i : Nat) :=
  put (put (put (put s 34 (some (.word v))) 38 none) 38
    (some (.word i))) 33 (some (.test (v = i)))

theorem lookup (rd : Data) (ids : List Nat) (n i j v : Nat)
    (h : ids[j]? = some v) :
    let s := checking rd ids n i j
    step body_3 17 s = some (compared s v i, .choice (v = i) 18 20) := by
  let s := checking rd ids n i j
  have get : expr s (.use (.copy ⟨3, [.deref, .index 35]⟩)) = some (.word v) := by
    change (do access s (← (ids.map Data.word)[j]?) []) = _
    rw [List.getElem?_map, h]
    rfl
  have cut : step body_3 17 s =
      (do
        let block ← body_3.basicBlocks[17]?
        let after ← (do
          let x ← expr s (.use (.copy ⟨3, [.deref, .index 35]⟩))
          statements (put s 34 (some x)) block.statements.tail)
        finish after block.terminator) := by rfl
  change step body_3 17 s = _
  rw [cut, get]
  rfl

theorem select (c : Config) (page : Bytes) (id : Option Nat) :
    Select (view c page) id := by
  cases id <;> exact .jump rfl (.call rfl (.jump rfl (.done rfl rfl)))

variable {c : Config} {page : Bytes} {ids : List Nat} {n i j : Nat}
  {es : List Event}

def Loop (c : Config) (page : Bytes) (ids : List Nat) (n i j : Nat) :=
  Run body_3 unit 10 (scanning (view c page) ids n i j)

theorem endLoop (c : Config) (page : Bytes) (ids : List Nat) (n j : Nat) :
    Loop c page ids n n j [] := by
  exact .stop rfl (Nat.le_refl _) (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl))))

theorem skip (lt : i < n) (small : ids.length < 2^64) (get : ids[j]? = some i)
    (next : Loop c page ids n (i + 1) (j + 1) es) :
    Loop c page ids n i j es := by
  have room := (List.getElem?_eq_some_iff.mp get).1
  have yes : j < (ids.map Data.word).length := by rw [List.length_map]; exact room
  have step := Nat.not_le_of_gt (Nat.lt_of_le_of_lt room small)
  refine .more rfl lt (.jump rfl (.jump rfl (.yes rfl yes (.check rfl yes
    (.trim [1, 2, 3, 13, 19, 27, 35] ?_)))))
  refine .yes (lookup _ _ _ _ _ _ get) rfl ?_
  exact .check rfl step (.jump rfl (.trim [1, 2, 3, 13, 19] (next)))

theorem keep (x : Entry) (lt : i < n) (get : ids[j]? ≠ some i)
    (next : Loop c page ids n (i + 1) j es) :
    Loop c page ids n i j (send (view c page) i x ++ es) := by
  have sendNow : Run body_3 unit 22
      (pack [(1, leafBuilder), (2, view c page), (3, indices ids), (13, .word j),
        (19, .range (i + 1) n), (27, .word i)]) (send (view c page) i x ++ es) := by
    exact .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 13, 19] (next)))))))
  refine .more rfl lt (.jump rfl (.jump rfl ?_))
  by_cases more : j < (ids.map Data.word).length
  · have here : j < ids.length := by rw [List.length_map] at more; exact more
    have atJ := List.getElem?_eq_getElem here
    have diff : ids[j] ≠ i := fun h => get (atJ.trans (congrArg some h))
    refine .yes rfl more (.check rfl more (.trim [1, 2, 3, 13, 19, 27, 35] ?_))
    exact .no (lookup _ _ _ _ _ _ atJ) diff
      (.jump rfl (.trim [1, 2, 3, 13, 19, 27] sendNow))
  exact .no rfl more (.jump rfl (.trim [1, 2, 3, 13, 19, 27] (sendNow)))

end TreeFlow.Fill

namespace TreeFlow.Fill
open Spec Dispatch FillMir LeafErase PlanDelete

private theorem head {ds : List Removal} {i : Nat}
    (live : nextRemoval i ds = none) :
    (ds.map Removal.index).head? ≠ some i := by
  cases ds with
  | nil => intro h; cases h
  | cons d ds =>
    intro h
    have eq : d.index = i := Option.some.inj h
    rw [nextRemoval, ite_eq_left eq] at live
    cases live

private theorem loop {i j k v n : Nat} {xs ys : List Entry}
    {ds : List Removal} {ids : List Nat} (c : Config) (page : Bytes)
    (small : ids.length < 2^64) (rows : Rows i k v xs ds ys)
    (rem : ids.drop j = ds.map Removal.index) (count : i + xs.length = n) :
    ∃ es, Stream (view c page) i (ds.map Removal.index) xs ys es ∧
      Loop c page ids n i j es := by
  induction rows generalizing j with
  | done i k v =>
    have stop : i = n := count
    exact ⟨[], .done i, stop ▸ endLoop c page ids i j⟩
  | @keep i k v xs ds ys x live _ ih =>
    have later : ids[j]? ≠ some i := by
      rw [← List.head?_drop, rem]; exact head live
    have endAt : (i + 1) + xs.length = n := by rw [Nat.add_right_comm]; exact count
    have lt : i < n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq endAt)
    let ⟨es, trace, rest⟩ := ih rem endAt
    exact ⟨_, .keep x (head live) trace, keep x lt later rest⟩
  | @skip i k v xs ds ys x _ ih =>
    change ids.drop j = i :: ds.map Removal.index at rem
    have found : ids[j]? = some i := by rw [← List.head?_drop, rem]; rfl
    have left : ids.drop (j + 1) = ds.map Removal.index := by
      rw [← List.tail_drop, rem]; rfl
    have endAt : (i + 1) + xs.length = n := by rw [Nat.add_right_comm]; exact count
    have lt : i < n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq endAt)
    let ⟨es, trace, rest⟩ := ih left endAt
    exact ⟨_, .skip x trace, skip lt small found rest⟩

theorem sendAll {c : Config} {s : Store} {p : Page} {page : Bytes}
    {xs : List Entry} {ids : List Nat}
    (valid : leaf c s p xs) (saved : s p = some page)
    (legal : Legal xs.length ids) :
    Trace body_9 [view c page] [] (.word xs.length) ∧
    SendAll (view c page) xs ids := by
  have ordered := rows legal c
  have small : ids.length < 2^64 := by
    have len := ordered.count
    rw [plan_length] at len
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq len))
      (Nat.lt_trans valid.2.1 (by decide))
  have start : ids.drop 0 = (plan c xs ids).map Removal.index :=
    (plan_ranges c xs ids).1.symm
  let ⟨es, trace, run⟩ := loop c page small ordered start (Nat.zero_add _)
  have indices := (plan_ranges c xs ids).1
  rw [indices] at trace
  refine ⟨.done rfl ?_, es, trace, ?_⟩
  · exact congrArg Data.word (LeafEdit.positions valid saved).1
  exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 13, 19] (run))))))

theorem bindMethods : Methods :=
  ⟨⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩

theorem bindAccessors : Accessors :=
  ⟨⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩

theorem bindBuffers : Buffers :=
  ⟨⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩

theorem code : Code := ⟨rfl, rfl, bindMethods, bindAccessors, bindBuffers⟩

private theorem through {α : Type} (pre post : List α) (x : α)
    (small : (pre ++ x :: post).length < 2^64) : pre.length + 1 < 2^64 := by
  rw [List.length_append] at small
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_pos _) _) small

private theorem lengthThrough (pre post : List Bytes) (x : Bytes)
    (small : (pre ++ x :: post).flatten.length < 2^64) :
    pre.flatten.length + x.length < 2^64 := by
  rw [List.flatten_append, List.flatten_cons, List.length_append,
    List.length_append, ← Nat.add_assoc] at small
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small

theorem rowsIn (c : Config) (xs : List Entry)
    (len : xs.length < 2^64) (size : payload xs < 2^64) :
    RowsIn c xs := by
  intro r cap
  refine ⟨leafStart c r cap, ?_⟩
  intro pre x post atX
  subst xs
  have k : ((pre ++ x :: post).map Prod.fst).flatten.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) size
  have v : ((pre ++ x :: post).map Prod.snd).flatten.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) size
  rw [List.map_append, List.map_cons] at k v
  exact addRow c _ _ _ _ x (through _ _ _ len) (lengthThrough _ _ _ k)
    (lengthThrough _ _ _ v)

theorem partsIn (c : Config) (n : Nat) (ks : List Bytes)
    (len : n < 2^64) (keys : ks.length < 2^64) (size : ks.flatten.length < 2^64) :
    PartsIn c n ks := by
  intro r pos cap
  refine ⟨branchStart c r pos cap, ?_, ?_⟩
  · intro i pre post x lt _
    exact addChild c _ _ _ _ x (Nat.lt_of_le_of_lt lt len)
  · intro i pre x post _ atX
    subst ks
    exact addKey c _ _ _ _ x (through _ _ _ keys) (lengthThrough _ _ _ size)

theorem law : Law :=
  ⟨code, rowsIn, partsIn, select, fun _ => ⟨.done rfl rfl, .done rfl rfl⟩,
    fun _ _ _ _ _ _ => sendAll, pushAll, redirected⟩

end TreeFlow.Fill
