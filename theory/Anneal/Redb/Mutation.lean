-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Rebuild

@[expose] public section

namespace Anneal.Redb.Mutation

/-!
Mutation obligations at the logical store boundary of redb
c64caaa41b960e0daa5bb3e06e91f88387c39dda.
The tree predicate alone does not say which allocation class the store
chooses, what length the root header contains, or when a returned guard
finishes an edit. The following rules preserve those distinctions. They
assume successful reads and writes and the specified decoding of the
changed page. They do not assert that MIR executes those writes.
-/

/-- The size policy of page_store/page_manager.rs, allocate_helper.
The chosen order must fit the request and no smaller class may suffice.
PhysicalAllocation supplies the lower bound on capacity. -/
def OrderedAllocation (fmt : Layout) (s t : Store) (p : PageNo) (size : Nat) : Prop :=
  PhysicalAllocation fmt s t p size ∧
    (pageOrder p = 0 ∨ fmt.pageSize * Nat.pow 2 (pageOrder p - 1) < size)

/-- A lower bound alone permits a larger buffer, in which case the
store cannot even record the unchanged clone as a full-page write. -/
theorem lower_bound_insufficient (old dst : Bytes) (grow : old.length < dst.length) :
    ∃ s t : Store, s 0 = some old ∧ Allocated s t 1 old.length ∧
      ¬∃ u, Written t u 1 old := by
  let s : Store := fun q => if q = 0 then some old else none
  let t : Store := fun q => if q = 1 then some dst else s q
  refine ⟨s, t, rfl, ⟨rfl, fun _ ne => ite_eq_right ne, dst, rfl, Nat.le_of_lt grow⟩, ?_⟩
  intro cloned
  cases cloned with
  | intro _ write =>
    cases write.1 with
    | intro bs same =>
      have eq : dst = bs := Option.some.inj same.1
      subst bs
      exact Nat.ne_of_lt grow same.2.symm

private theorem class_mono (fmt : Layout) {i j : Nat} (h : i ≤ j) :
    fmt.pageSize * Nat.pow 2 i ≤ fmt.pageSize * Nat.pow 2 j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)

/-- Both committed-page clone paths in insert_helper use copy_from_slice.
The old allocation already belongs to a size class, so rounding the
request for its full length must preserve that length exactly. -/
theorem clone_ready {fmt s t source dest old i}
    (live : s source = some old)
    (size : old.length = fmt.pageSize * Nat.pow 2 i)
    (alloc : OrderedAllocation fmt s t dest old.length) :
    t source = some old ∧ ∃ dst, t dest = some dst ∧ dst.length = old.length := by
  refine ⟨fresh_preserves_read alloc.1.1 live, ?_⟩
  cases alloc.1.1.2.2 with
  | intro dst fits =>
    have capacity := (alloc.1.2.1 dst fits.1).2.2
    refine ⟨dst, fits.1, Nat.le_antisymm ?_ fits.2⟩
    rw [← capacity, size]
    cases Nat.lt_or_ge i (pageOrder dest) with
    | inr le => exact class_mono fmt le
    | inl gt =>
      cases alloc.2 with
      | inl zero => rw [zero] at gt; exact False.elim (Nat.not_lt_zero _ gt)
      | inr small =>
        rw [size] at small
        have le : i ≤ pageOrder dest - 1 := Nat.le_sub_one_of_lt gt
        exact False.elim (Nat.not_lt_of_ge (class_mono fmt le) small)

/-- An unmodified clone is a valid full-page write. All previous pages,
including the old value borrowed by a guard, survive this write. -/
theorem stage_clone {fmt : Layout} {s t : Store} {source dest : PageNo} {old : Bytes}
    (store : PhysicalStore fmt s) (live : s source = some old)
    (alloc : OrderedAllocation fmt s t dest old.length) :
    ∃ u, Written t u dest old ∧ ExtendsStore s u ∧ u source = some old ∧
      PhysicalStore fmt u := by
  cases (clone_ready (i := pageOrder source) live (store.capacity live).symm alloc).2 with
  | intro dst data =>
    let u : Store := fun p => if p = dest then some old else t p
    have write : Written t u dest old := by
      refine ⟨⟨dst, data⟩, ?_, ?_⟩
      · intro p ne
        exact ite_eq_right ne
      · exact ite_eq_left rfl
    have ext := (allocation_write alloc.1.1 write).1
    exact ⟨u, write, ext, ext source old live, (store.allocate alloc.1).write write⟩

/-- The empty tree has no physical header. Its logical length is zero.
Checksum handling, including DEFERRED, is a separate obligation. -/
structure Counted (fmt : Layout) (ord : KeyOrder) (s : Store)
    (root : Option PageNo) (n : Nat) (xs : List Entry) : Prop where
  tree : ValidTree fmt ord s root xs
  count : n = xs.length
  fits : n < 18446744073709551616

def splice (left right : List Entry) : Option Entry → List Entry
  | none => left ++ right
  | some e => left ++ (e :: right)

/-- Length handling in insert_bytes and delete_key. Decrement and
increment are guarded. A miss on deletion and a replacement leave the
length untouched, even when incrementing it would overflow. -/
def nextLength (n : Nat) : Option Entry → Option Entry → Option Nat
  | none, some _ => if n + 1 < 18446744073709551616 then some (n + 1) else none
  | some _, none => if 0 < n then some (n - 1) else none
  | _, _ => some n

private theorem length_some (left right : List Entry) (e : Entry) :
    (splice left right (some e)).length = (left ++ right).length + 1 := by
  unfold splice
  rw [List.length_append, List.length_cons, List.length_append, Nat.add_assoc]

/-- Only insertion of a new key needs headroom in the header. In
particular, removing an existing entry cannot underflow the count. -/
theorem length_change {fmt ord s root n left right old new}
    (before : Counted fmt ord s root n (splice left right old))
    (room : old = none → new ≠ none → n + 1 < 18446744073709551616) :
    nextLength n old new = some (splice left right new).length ∧
      (splice left right new).length < 18446744073709551616 := by
  have count := before.count
  have bound := before.fits
  cases old with
  | none =>
    cases new with
    | none => exact ⟨congrArg some count, count ▸ bound⟩
    | some e =>
      have ok := room rfl (by intro h; cases h)
      rw [length_some, ← show n = (left ++ right).length from count]
      exact ⟨ite_eq_left ok, ok⟩
  | some e =>
    rw [length_some] at count
    rw [count] at bound
    rw [count]
    cases new with
    | none =>
      exact ⟨ite_eq_left (Nat.zero_lt_succ _), Nat.lt_trans (Nat.lt_succ_self _) bound⟩
    | some e' =>
      rw [length_some]
      exact ⟨rfl, bound⟩

/-- Publish a rebuilt nonempty tree with the checked length, even
when the new root page and tree height differ from their old values. -/
theorem publish_counted {fmt ord s t u root n left right old new h p pages}
    (before : Counted fmt ord s root n (splice left right old))
    (room : old = none → new ≠ none → n + 1 < 18446744073709551616)
    (build : Rebuild fmt ord s t h [p] [] pages (splice left right new))
    (free : Retire pages t u) :
    ∃ m, nextLength n old new = some m ∧
      Counted fmt ord u (some p) m (splice left right new) :=
  ⟨_, (length_change before room).1, publish build free, rfl, (length_change before room).2⟩

/-- Deleting the final entry clears the root. A committed page may be
retired later while an old value guard is live. -/
theorem clear_root {fmt ord s t p n e}
    (before : Counted fmt ord s (some p) n [e]) (retire : t = s ∨ Freed s t p) :
    nextLength n (some e) none = some 0 ∧ Counted fmt ord t none 0 [] ∧ Frame s t p := by
  rw [before.count]
  refine ⟨rfl, ⟨rfl, rfl, by decide⟩, ?_⟩
  cases retire with
  | inl same => rw [same]; exact fun _ _ => rfl
  | inr freed => exact freed.2.1

/-- Erase one binding, leaving every other binding in its original order. -/
inductive Removed (victim : Entry) : List Entry → List Entry → Prop where
  | head (xs : List Entry) : Removed victim (victim :: xs) xs
  | tail {a xs ys} (rest : Removed victim xs ys) :
      Removed victim (a :: xs) (a :: ys)

theorem Removed.at_slot (victim : Entry) (left right : List Entry) :
    Removed victim (left ++ (victim :: right)) (left ++ right) := by
  induction left with
  | nil => exact .head _
  | cons _ _ ih => exact .tail ih

theorem Removed.length {e xs ys} (r : Removed e xs ys) :
    xs.length = ys.length + 1 := by
  induction r with
  | head => rfl
  | tail _ ih => exact congrArg Nat.succ ih

private theorem Removed.mem {e xs ys} (r : Removed e xs ys) :
    ∀ z, z ∈ ys → z ∈ xs := by
  induction r with
  | head => exact fun _ h => .tail _ h
  | tail _ ih =>
    intro z mem
    cases mem with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih z m)

private theorem Removed.sorted {e xs ys ord} (r : Removed e xs ys)
    (sorted : Ascending ord xs) : Ascending ord ys := by
  induction r with
  | head => cases sorted with | cons _ rest => exact rest
  | tail r ih =>
    cases sorted with
    | cons before rest => exact .cons (fun y mem => before y (r.mem y mem)) (ih rest)

private theorem Removed.payload {e xs ys} (r : Removed e xs ys) :
    payloadBytes ys ≤ payloadBytes xs := by
  induction r with
  | head => exact Nat.le_add_left _ _
  | tail _ ih => exact Nat.add_le_add_left ih _

private theorem offsets_mono (w : Option Nat) {i j : Nat} (le : i ≤ j) :
    offsets w i ≤ offsets w j := by
  cases w with
  | none => exact Nat.mul_le_mul_left _ le
  | some _ => exact Nat.le_refl _

private theorem Removed.fits {fmt e xs ys raw dst} (r : Removed e xs ys)
    (fit : LeafFits fmt raw xs) (same : raw.length = dst.length)
    (ne : ys ≠ []) : LeafFits fmt dst ys := by
  have le : ys.length ≤ xs.length := by
    rw [r.length]
    exact Nat.le_succ _
  refine ⟨ne, Nat.le_trans le fit.2.1, fun y mem => fit.2.2.1 y (r.mem y mem), ?_⟩
  rw [← same]
  apply Nat.le_trans _ fit.2.2.2
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 4)
    (offsets_mono fmt.keyWidth le)) (offsets_mono fmt.valueWidth le)) r.payload

private theorem Removed.append {e xs ys} (r : Removed e xs ys) (zs : List Entry) :
    Removed e (xs ++ zs) (ys ++ zs) := by
  induction r with
  | head => exact .head _
  | tail _ ih => exact .tail ih

private theorem Removed.prepend {e xs ys} (r : Removed e xs ys) (zs : List Entry) :
    Removed e (zs ++ xs) (zs ++ ys) := by
  induction zs with
  | nil => exact r
  | cons _ _ ih => exact .tail ih

private theorem unique_parts {xs ys} (u : UniquePages (xs ++ ys)) :
    UniquePages xs ∧ UniquePages ys ∧ Apart xs ys := by
  induction xs with
  | nil => exact ⟨.nil, u, fun _ h => by cases h⟩
  | cons x xs ih =>
    cases u with
    | cons fresh rest =>
      have smaller := ih rest
      refine ⟨.cons (fun h => fresh (List.mem_append_left _ h)) smaller.1, smaller.2.1, ?_⟩
      intro q mem
      cases mem with
      | head => exact fun h => fresh (List.mem_append_right _ h)
      | tail _ h => exact smaller.2.2 q h

private theorem unchanged {fmt decode ord s t p raw h roots keys pages xs}
    (r : Row fmt decode ord s h roots keys pages xs)
    (write : Written s t p raw) (outside : ¬p ∈ pages) :
    Row fmt decode ord t h roots keys pages xs :=
  r.frame (fun _ mem => write.2.1 _ (fun eq => outside (eq ▸ mem)))

/-- At any depth, replace just the selected leaf by the bytes written
on guard drop. Uniqueness keeps its sibling subtrees unchanged. All
old separator inequalities still hold for the remaining entries. -/
private theorem erase_row {fmt ord s t h roots keys pages xs p raw dst e left right}
    (row : Row fmt (decodePage fmt) ord s h roots keys pages xs)
    (unique : UniquePages pages) (member : p ∈ pages)
    (live : s p = some raw)
    (read : decodePage fmt raw = some (.leaf (left ++ (e :: right))))
    (kept : left ++ right ≠ [])
    (write : Written s t p dst)
    (result : decodePage fmt dst = some (.leaf (left ++ right))) :
    ∃ ys, Removed e xs ys ∧ Row fmt (decodePage fmt) ord t h roots keys pages ys := by
  induction row with
  | @leaf q bs entries old page fit sorted =>
    cases member with
    | tail _ impossible => cases impossible
    | head =>
      have eq := Option.some.inj (Eq.trans old.symm live)
      subst bs
      have same := Option.some.inj (Eq.trans page.symm read)
      cases same
      have r := Removed.at_slot e left right
      cases write.1 with
      | intro prev data =>
        have eq := Option.some.inj (Eq.trans data.1.symm live)
        subst prev
        exact ⟨_, r, .leaf write.2.2 result (r.fits fit data.2 kept) (r.sorted sorted)⟩
  | join first rest sep l r =>
    have parts := unique_parts unique
    cases append_cases member with
    | inl hit =>
      cases l parts.1 hit with
      | intro _ pair =>
        refine ⟨_, pair.1.append _, .join pair.2
          (unchanged rest write (parts.2.2 _ hit)) ?_⟩
        exact ⟨fun x hx => sep.1 x (pair.1.mem x hx), sep.2⟩
    | inr hit =>
      cases r parts.2.1 hit with
      | intro _ pair =>
        refine ⟨_, pair.1.prepend _, .join
          (unchanged first write (fun mem => parts.2.2 _ mem hit)) pair.2 ?_⟩
        exact ⟨sep.1, fun x hx => sep.2 x (pair.1.mem x hx)⟩
  | @branch _ q bs _ _ ps _ old page fit _ ih =>
    have different : q ≠ p := by
      intro same
      subst q
      have eq := Option.some.inj (Eq.trans old.symm live)
      subst bs
      cases Option.some.inj (Eq.trans page.symm read)
    have mem : p ∈ ps := by
      cases member with
      | head => exact False.elim (different rfl)
      | tail _ hit => exact hit
    cases unique with
    | cons _ uniq =>
      cases ih uniq mem with
      | intro _ pair =>
        exact ⟨_, pair.1, .branch (Eq.trans (write.2.1 _ different) old) page fit pair.2⟩

inductive DeletePlan where
  | delete
  | merge
  | rebuild
  | removeOnDrop

/-- The single-index plan at delete_leaf_at_position, with retained
entries after removing that index. A merge request need not lead to a
one-page merge. Only single-entry deletion uses remove_on_drop. -/
def deletePlan (fmt : Layout) (allowInPlace dirty : Bool) (kept : List Entry) : DeletePlan :=
  if kept.length = 0 then .delete
  else if leafBytes fmt kept.length (payloadBytes kept) < Nat.div fmt.pageSize 3 then .merge
  else if allowInPlace && dirty then .removeOnDrop
  else .rebuild

theorem deferred_iff (fmt : Layout) (allow dirty : Bool) (kept : List Entry) :
    deletePlan fmt allow dirty kept = .removeOnDrop ↔
      kept ≠ [] ∧ ¬BelowMergeThreshold fmt kept.length (payloadBytes kept) ∧
        allow = true ∧ dirty = true := by
  unfold deletePlan BelowMergeThreshold
  cases kept with
  | nil =>
    exact ⟨fun h => (by cases h), fun h => False.elim (h.1 rfl)⟩
  | cons e rest =>
    have nonempty : e :: rest ≠ [] := by intro h; cases h
    have count : (e :: rest).length ≠ 0 := by intro h; cases h
    rw [ite_eq_right count]
    cases Nat.lt_or_ge (leafBytes fmt (e :: rest).length (payloadBytes (e :: rest)))
        (Nat.div fmt.pageSize 3) with
    | inl small =>
      rw [ite_eq_left small]
      exact ⟨fun h => (by cases h), fun h => False.elim (h.2.1 small)⟩
    | inr large =>
      have no := Nat.not_lt_of_ge large
      rw [ite_eq_right no]
      constructor
      · intro plan
        refine ⟨nonempty, no, ?_⟩
        cases allow <;> cases dirty <;> cases plan
        exact ⟨rfl, rfl⟩
      · intro facts
        rw [facts.2.2.1, facts.2.2.2]
        rfl

private theorem row_positive {fmt decode ord s h roots keys pages xs}
    (row : Row fmt decode ord s h roots keys pages xs) : 0 < xs.length := by
  induction row with
  | @leaf _ _ entries _ _ fit _ =>
    cases entries with
    | nil => exact False.elim (fit.1 rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  | join _ _ _ l _ =>
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le l (Nat.le_add_right _ _)
  | branch _ _ _ _ ih => exact ih

/-- At the return of delete_key the published path may already include
new branch pages. Its dirty target leaf still contains the victim. The
header has been decremented, so a normal Counted tree is unavailable
until AccessGuard::drop performs the removal. -/
inductive PendingRemoval (fmt : Layout) (ord : KeyOrder) (s : Store)
    (root : PageNo) (n : Nat) (xs : List Entry)
    (p : PageNo) (e : Entry) (left right : List Entry) : Prop where
  | held {h pages raw}
      (row : Row fmt (decodePage fmt) ord s h [root] [] pages xs)
      (unique : UniquePages pages) (member : p ∈ pages)
      (live : s p = some raw)
      (read : decodePage fmt raw = some (.leaf (left ++ (e :: right))))
      (kept : left ++ right ≠ [])
      (count : n + 1 = xs.length) (bound : n < 18446744073709551616) :
      PendingRemoval fmt ord s root n xs p e left right

/-- Transfer the old length to a pending removal. A proof of the
upward path must supply the reachable target in the returned store
and preserve the old sequence while the guard owns the mutable page. -/
theorem defer_removal {fmt ord s oldRoot n xs t root h pages p raw e left right allow dirty}
    (before : Counted fmt ord s oldRoot n xs)
    (row : Row fmt (decodePage fmt) ord t h [root] [] pages xs)
    (unique : UniquePages pages) (member : p ∈ pages)
    (live : t p = some raw)
    (read : decodePage fmt raw = some (.leaf (left ++ (e :: right))))
    (plan : deletePlan fmt allow dirty (left ++ right) = .removeOnDrop) :
    0 < n ∧ nextLength n (some e) none = some (n - 1) ∧
      PendingRemoval fmt ord t root (n - 1) xs p e left right := by
  have pos : 0 < n := by rw [before.count]; exact row_positive row
  have count := Eq.trans (Nat.sub_add_cancel pos) before.count
  exact ⟨pos, ite_eq_left pos,
    .held row unique member live read ((deferred_iff _ _ _ _).mp plan).1 count
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) before.fits)⟩

theorem PendingRemoval.unfinished {fmt ord s root n xs p e left right}
    (pending : PendingRemoval fmt ord s root n xs p e left right) :
    ¬Counted fmt ord s (some root) n xs := by
  intro done
  cases pending with
  | held _ _ _ _ _ _ count _ =>
    exact Nat.succ_ne_self n (Eq.trans count done.count.symm)

/-- On guard drop, one full-page write with the specified local decode
suffices. Derive the global removal, structural invariant and header
agreement without requiring any ancestor rewrites. -/
theorem PendingRemoval.complete {fmt ord s t root n xs p e left right dst}
    (pending : PendingRemoval fmt ord s root n xs p e left right)
    (write : Written s t p dst)
    (read : decodePage fmt dst = some (.leaf (left ++ right))) :
    ∃ ys, Removed e xs ys ∧ Counted fmt ord t (some root) n ys := by
  cases pending with
  | @held h pages _ row unique member live original kept count bound =>
    cases erase_row row unique member live original kept write read with
    | intro ys result =>
      exact ⟨ys, result.1, ⟨h, pages, unique, result.2⟩,
        Nat.succ.inj (Eq.trans count result.1.length), bound⟩

end Anneal.Redb.Mutation
