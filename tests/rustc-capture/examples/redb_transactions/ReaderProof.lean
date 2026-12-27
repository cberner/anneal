-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Readers
import ReadProof
import HandleProof
import Init.Data.List.Lemmas

namespace MVCC.Readers
variable {Map : Type} {r : Readers Map} {i : Nat}
  {g : Registration Map} {h : Handle} {s : Snapshot Map}

theorem empty_valid : Valid (empty (Map := Map)) := by
  intro _ _ ha
  cases ha

theorem fresh (hr : Valid r) : r.active r.next = none := by
  cases e : r.active r.next with
  | none => rfl
  | some a => exact False.elim (Nat.lt_irrefl _ (hr _ _ e).1)

theorem Has.holds (hh : Has r i h s) : Holds r s := by
  let ⟨a, ha, _, eq⟩ := hh
  exact ⟨i, a, ha, eq⟩

theorem Has.unique {x : Handle} {u : Snapshot Map}
    (left : Has r i h s) (right : Has r i x u) : s = u := by
  let ⟨a, ha, _, hs⟩ := left
  let ⟨b, hb, _, hu⟩ := right
  have eq := Option.some.inj (ha.symm.trans hb)
  exact hs.symm.trans ((congrArg Registration.snap eq).trans hu)

theorem Retains.holds {t : Readers Map} (h : Retains r t)
    (live : Holds t s) : Holds r s := by
  let ⟨i, a, ha, hs⟩ := live
  let ⟨b, hb, eq⟩ := h i a ha
  exact ⟨i, b, hb, eq.symm.trans hs⟩

theorem write_here (a : Book Map) (v : Option (Registration Map)) :
    write a i v i = v := ite_eq_left rfl

theorem write_else (a : Book Map) (v : Option (Registration Map))
    {j : Nat} (hne : j ≠ i) : write a i v j = a j := ite_eq_right hne

theorem before (a : Book Map) (v : Option (Registration Map))
    (id n : Nat) (hi : n ≤ i) : tally (write a i v) id n = tally a id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih (Nat.le_of_lt hi), write_else a v (Nat.ne_of_lt hi)]

-- Replace exactly one summand. Keeping both old and new contributions
-- explicit also proves preservation of counts at unrelated IDs.
theorem replace (a : Book Map) (v : Option (Registration Map))
    (id n : Nat) (hi : i < n) :
    tally (write a i v) id n + weight id (a i) =
      tally a id n + weight id v := by
  induction n with
  | zero => cases hi
  | succ n ih =>
    rw [tally, tally]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl he =>
      subst n
      rw [before a v id i (Nat.le_refl _), write_here, Nat.add_right_comm]
    | inr lt =>
      rw [write_else a v (Nat.ne_of_gt lt), Nat.add_right_comm, ih lt,
        Nat.add_right_comm]

theorem addCount {n m : Nat} (eq : m = n + 1) : Adds n m := by
  refine ⟨eq, ?_⟩
  intro extra
  rw [eq, Nat.succ_add]
  exact ⟨(ReadCode.counter _).1, (ReadCode.counter _).2.1⟩

theorem removeCount {n m : Nat} (eq : n = m + 1) : Removes n m := by
  refine ⟨eq, ?_⟩
  intro extra
  rw [eq, Nat.succ_add]
  exact (ReadCode.counter _).2.2.2

theorem install_count (r : Readers Map) (s : Snapshot Map) (n : Nat) :
    count (install r s) n = count r n + if s.id = n then 1 else 0 := by
  dsimp only [count, install]
  rw [tally, before _ _ _ _ (Nat.le_refl _), write_here]
  rfl

theorem installed (hr : Valid r) (s : Snapshot Map) :
    Acquired r (install r s) s := by
  have old := fresh hr
  refine ⟨?_, old, ⟨_, write_here _ _, .head _, rfl⟩, ?_, addCount ?_, ?_, ?_⟩
  · intro i a ha
    dsimp only [install] at ha
    cases Nat.decEq i r.next with
    | isTrue e =>
      subst i
      rw [write_here] at ha
      injection ha with ea
      subst a
      refine ⟨Nat.lt_succ_self _, List.cons_ne_nil _ _, .cons (fun _ p => by cases p) .nil,
        ?_⟩
      intro x hx
      cases hx with
      | head => exact Nat.lt_succ_self _
      | tail _ hx => cases hx
    | isFalse e =>
      rw [write_else _ _ e] at ha
      let ⟨bound, nonempty, distinct, earlier⟩ := hr i a ha
      exact ⟨Nat.lt_succ_of_lt bound, nonempty, distinct,
        fun x hx => Nat.lt_succ_of_lt (earlier x hx)⟩
  · intro i x t hx
    let ⟨a, ha, mem, eq⟩ := hx
    exact ⟨a, (write_else _ _ (Nat.ne_of_lt (hr i a ha).1)).trans ha, mem, eq⟩
  · rw [install_count, ite_eq_left rfl]
  · intro k ne
    rw [install_count, ite_eq_right (Ne.symm ne), Nat.add_zero]
  · intro i a ha
    dsimp only [install] at ha
    cases Nat.decEq i r.next with
    | isTrue e =>
      subst i
      rw [write_here] at ha
      injection ha with ea
      subst a
      exact .inl ⟨rfl, rfl⟩
    | isFalse e =>
      rw [write_else _ _ e] at ha
      exact .inr ⟨e, ha⟩

theorem same_count (hr : Valid r) (atI : r.active i = some g)
    (users : List Handle) (id : Nat) :
    tally (write r.active i (some { g with users := users })) id r.next =
      count r id := by
  have he := replace r.active (some { g with users := users }) id r.next
    (hr _ _ atI).1
  rw [atI] at he
  exact Nat.add_right_cancel he

theorem attached (hr : Valid r) (atI : r.active i = some g) (k : Kind) :
    Attached r (attach r i g k) i g k := by
  let ⟨bound, _, distinct, earlier⟩ := hr i g atI
  refine ⟨?_, ⟨_, write_here _ _, .head _, rfl⟩, ?_, ?_, ?_⟩
  · intro j a ha
    dsimp only [attach] at ha
    cases Nat.decEq j i with
    | isTrue e =>
      subst j
      rw [write_here] at ha
      injection ha with ea
      subst a
      refine ⟨Nat.lt_succ_of_lt bound, List.cons_ne_nil _ _,
        .cons (fun _ p => Nat.ne_of_gt (earlier _ p)) distinct, ?_⟩
      intro x hx
      cases hx with
      | head => exact Nat.lt_succ_self _
      | tail _ hx => exact Nat.lt_succ_of_lt (earlier x hx)
    | isFalse e =>
      rw [write_else _ _ e] at ha
      let ⟨b, live, distinct, old⟩ := hr j a ha
      exact ⟨Nat.lt_succ_of_lt b, live, distinct,
        fun x hx => Nat.lt_succ_of_lt (old x hx)⟩
  · intro j x t hx
    let ⟨a, ha, mem, eq⟩ := hx
    cases Nat.decEq j i with
    | isTrue e =>
      subst j
      rw [atI] at ha
      injection ha with ea
      subst a
      exact ⟨_, write_here _ _, .tail _ mem, eq⟩
    | isFalse e => exact ⟨a, (write_else _ _ e).trans ha, mem, eq⟩
  · intro j a ha
    dsimp only [attach] at ha
    cases Nat.decEq j i with
    | isTrue e =>
      subst j
      rw [write_here] at ha
      injection ha with ea
      subst a
      exact ⟨_, atI, rfl⟩
    | isFalse e =>
      rw [write_else _ _ e] at ha
      exact ⟨a, ha, rfl⟩
  · intro id
    dsimp only [count, attach]
    rw [tally, same_count hr atI, write_else _ _ (Nat.ne_of_gt bound),
      fresh hr]
    rfl

theorem decoded (op : Output) : op.decode = some op.kinds := by
  cases op with
  | point => rfl
  | row b | group b | item b => cases b <;> rfl

theorem extended_active (r : Readers Map) (i : Nat) (g : Registration Map) (k : Kind) :
    (r.attach i g k).active i = some (extended r g k) :=
  write_here _ _

theorem collected (hr : Valid r) (atI : r.active i = some g) (ks : List Kind) :
    Collected r (collect r i g ks) i g ks := by
  induction ks generalizing r g with
  | nil =>
    exact ⟨hr, fun _ _ _ h => h, fun _ _ h => ⟨_, h, rfl⟩, fun _ => rfl,
      rfl, fun _ m => by cases m⟩
  | cons k rest ih =>
    let ⟨valid, firstOwner, keeps, retains, unchanged⟩ := attached hr atI k
    have tail := ih valid (extended_active r i g k)
    refine ⟨tail.valid, fun _ _ _ held => tail.kept _ _ _ (keeps _ _ _ held),
      ?_, fun id => (tail.counts id).trans (unchanged id), ?_, ?_⟩
    · intro j a ha
      let ⟨b, live, same⟩ := tail.retained j a ha
      let ⟨c, old, snap⟩ := retains j b live
      exact ⟨c, old, same.trans snap⟩
    · rw [collect, tail.next]
      change r.next + 1 + rest.length = r.next + (rest.length + 1)
      rw [Nat.add_right_comm, Nat.add_assoc]
    · intro x mem
      cases mem with
      | head => exact tail.kept _ _ _ firstOwner
      | tail _ m => exact tail.owners _ m

theorem atomic : Output.Atomic := by
  intro op
  cases op <;> simp [Output.kinds, Output.parent, dependent]

theorem delivered (hr : Valid r) (atI : r.active i = some g) (op : Output) :
    Delivered r i g op := by
  refine ⟨?_, collected hr atI op.kinds⟩
  rw [receive, decoded]
  rfl

theorem at_other {j : Nat} (ne : j ≠ i) :
    (release r i g h).active j = r.active j := write_else _ _ ne

theorem at_same :
    (release r i g h).active i =
      if (rest g h).isEmpty then none else some { g with users := rest g h } :=
  write_here _ _

theorem remaining {x : Handle} : x ∈ rest g h ↔ x ∈ g.users ∧ x.name ≠ h.name := by
  unfold rest
  rw [List.mem_filter, bne_iff_ne]

theorem after_release {a : Registration Map}
    (ha : (release r i g h).active i = some a) :
    a.snap = g.snap ∧ a.users = rest g h ∧ a.users ≠ [] := by
  rw [at_same] at ha
  cases e : (rest g h).isEmpty with
  | true => rw [ite_eq_left e] at ha; cases ha
  | false =>
    rw [ite_eq_right (by rw [e]; decide)] at ha
    injection ha with eq
    subst a
    refine ⟨rfl, rfl, ?_⟩
    intro hempty
    change rest g h = [] at hempty
    rw [hempty] at e
    cases e

theorem release_count (hr : Valid r) (atI : r.active i = some g)
    (h : Handle) (id : Nat) :
    if (rest g h).isEmpty then
      count (release r i g h) id + (if g.snap.id = id then 1 else 0) = count r id
    else count (release r i g h) id = count r id := by
  dsimp only [count, release]
  cases e : (rest g h).isEmpty with
  | true =>
    have he := replace r.active none id r.next (hr _ _ atI).1
    rw [atI] at he
    exact he
  | false => exact same_count hr atI _ id

theorem released (hr : Valid r) (atI : r.active i = some g) (h : Handle) :
    Released r (release r i g h) i g h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a ha
    cases Nat.decEq j i with
    | isFalse ne =>
      rw [at_other ne] at ha
      exact hr _ _ ha
    | isTrue he =>
      subst j
      let ⟨_, hu, live⟩ := after_release ha
      let ⟨bound, _, distinct, old⟩ := hr _ _ atI
      refine ⟨bound, live, ?_⟩
      rw [hu]
      exact ⟨List.Pairwise.filter _ distinct, fun x hx => old x (remaining.mp hx).1⟩
  · intro j x t hx survives
    let ⟨a, ha, mem, eq⟩ := hx
    cases Nat.decEq j i with
    | isFalse ne =>
      exact ⟨a, (at_other ne).trans ha, mem, eq⟩
    | isTrue he =>
      subst j
      rw [atI] at ha
      injection ha with ea
      subst a
      have keep : x ∈ rest g h :=
        remaining.mpr ⟨mem, survives.resolve_left (fun ne => ne rfl)⟩
      have notEmpty : ¬ (rest g h).isEmpty = true := by
        intro empty
        rw [List.isEmpty_iff.mp empty] at keep
        cases keep
      refine ⟨{ g with users := rest g h }, ?_, keep, eq⟩
      rw [at_same, ite_eq_right notEmpty]
  · intro j a ha
    cases Nat.decEq j i with
    | isFalse ne =>
      rw [at_other ne] at ha
      exact ⟨a, ha, rfl⟩
    | isTrue he =>
      subst j
      exact ⟨g, atI, (after_release ha).1⟩
  · intro t ht
    let ⟨a, ha, mem, _⟩ := ht
    rw [(after_release ha).2.1] at mem
    exact (remaining.mp mem).2 rfl
  · intro id ne
    have eq := release_count hr atI h id
    rw [ite_eq_right (Ne.symm ne), Nat.add_zero] at eq
    cases e : (rest g h).isEmpty <;> rw [e] at eq <;> exact eq
  · have eq := release_count hr atI h g.snap.id
    rw [ite_eq_left rfl] at eq
    cases e : (rest g h).isEmpty with
    | true =>
      rw [e] at eq
      exact ⟨at_same.trans (ite_eq_left e), removeCount (Eq.symm eq)⟩
    | false =>
      rw [e] at eq
      refine ⟨⟨i, { g with users := rest g h }, ?_, rfl⟩, eq⟩
      rw [at_same, e]
      rfl

theorem failed (n : Nat) (f : Failure) : failedCount n f = some n := by
  cases f with
  | beforePin => rfl
  | lock => exact (ReadCode.counter n).2.2.1
  | tree firstActive =>
    cases firstActive <;> exact (ReadCode.counter n).2.2.2.1

theorem close_test (n : Nat) (xs : List Handle) :
    strong (⟨n, .transaction⟩ :: xs) > 1 ↔ xs ≠ [] := by
  cases xs with
  | nil => exact ⟨fun h => False.elim ((Nat.lt_irrefl 1) h),
      fun h => False.elim (h rfl)⟩
  | cons x xs =>
    refine ⟨fun _ => List.cons_ne_nil _ _, ?_⟩
    intro _
    cases x with
    | mk uid k =>
      cases k <;> exact Nat.succ_lt_succ (Nat.zero_lt_succ _)

theorem opened (r : Readers Map) (hd : Header Map) :
    acquire r hd = some (install r (latest hd).user) := by
  unfold acquire
  rw [ReadCode.observe_latest]
  rfl

theorem law : Law := by
  refine ⟨failed, close_test, ?_⟩
  intro M r hr
  refine ⟨?_, fun _ _ _ k here _ _ => attached hr here k,
    fun _ _ h here _ => released hr here h,
    fun _ _ _ op here _ _ => delivered hr here op⟩
  intro hd rep represented
  have good := installed hr (latest hd).user
  refine ⟨_, opened r hd, good, ?_⟩
  intro s hs
  rw [Has.unique hs good.2.2.1]
  exact represented

namespace Untyped

theorem paths (multi : Bool) (reply : Reply) :
    decode multi reply = some (kinds reply) := by
  cases multi <;> cases reply <;> rfl

theorem law : Law := by
  intro M r valid i g j a h reply atI atJ arg alias
  let u := collect r i g (kinds reply)
  have made := collected valid atI (kinds reply)
  let ⟨b, live, member, snap⟩ := made.kept j h a.snap ⟨a, atJ, arg, rfl⟩
  let t := release u j b h
  have rel := released made.valid live h
  refine ⟨t, ?_, fun multi => paths multi reply, ⟨b, live, member, snap, rfl, rel⟩,
    fun k x s has ne => rel.2.1 k x s (made.kept k x s has) ne, ?_, ?_, ?_⟩
  · unfold consume
    rw [live]
    rfl
  · intro x hx
    apply rel.2.1 i x g.snap (made.owners x hx)
    right
    have bound := (valid j a atJ).2.2.2 h arg
    cases reply with
    | missing | failed => cases hx
    | found =>
      cases hx with
      | head => exact Nat.ne_of_gt bound
      | tail _ h => cases h
  · intro k ne
    rw [← snap] at ne
    exact (rel.2.2.2.2.1 k ne).trans (made.counts k)
  · have still : (rest b h).isEmpty = (rest a h).isEmpty := by
      cases Nat.decEq j i with
      | isFalse ne =>
        have same : u.active j = r.active j := by
          cases reply with
          | missing | failed => rfl
          | found => exact write_else _ _ ne
        rw [Option.some.inj (live.symm.trans (same.trans atJ))]
      | isTrue eq =>
        have nonempty := List.isEmpty_eq_false_iff.mpr (alias eq)
        let ⟨x, kept⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nonempty
        let ⟨mem, ne⟩ := remaining.mp kept
        let ⟨c, ac, mx, _⟩ := made.kept j x a.snap ⟨a, atJ, mem, rfl⟩
        have same := Option.some.inj (ac.symm.trans live)
        subst c
        rw [nonempty]
        exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x, remaining.mpr ⟨mx, ne⟩⟩
    have count := rel.2.2.2.2.2
    rw [still, snap, made.counts] at count
    cases e : (rest a h).isEmpty with
    | true => rw [e] at count; exact count
    | false => rw [e] at count; exact count.2

end Untyped

end MVCC.Readers
