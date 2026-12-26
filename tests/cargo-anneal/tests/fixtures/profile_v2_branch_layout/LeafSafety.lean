-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafActionSpec
import GrowWrite

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Source} {i : Nat} {found right : Bool} {r : Result}
  {es : List Event}

theorem beginLeaf (tag : a.page.head? = some 1)
    (rest : On a i found right r (if found then 48 else 11) es) :
    Call a right (search a i found ++ es) r := by
  cases a with
  | mk c p page sum len k v =>
    cases page with
    | nil => contradiction
    | cons x page =>
      cases tag
      have pos := Nat.succ_pos page.length
      cases found <;>
        exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.call rfl (.call rfl
          (.call rfl (.call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (rest))))))))))

theorem still (tag : a.page.head? = some 1) (skip : found = false → ¬large a)
    (rest : On a i found right r 48 es) :
    Call a right (search a i found ++ (if found then [] else early a) ++ es) r := by
  rw [List.append_assoc]
  refine beginLeaf tag ?_
  cases found with
  | true => exact rest
  | false =>
    have small := skip rfl
    exact .call rfl (.call rfl (.no rfl small (.jump rfl
      (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (rest)))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem permit (a : Source) (x : Slot) (ok : x.Early a)
    (allow : x.CanEdit a) : x.Route a 61 := by
  intro r es tail
  unfold Slot.before Slot.first
  rw [List.append_assoc, List.append_assoc]
  refine still ok.1 ok.2 ?_
  cases x with
  | mk i found right own =>
    let ⟨yes, enough⟩ := allow
    change own = true at yes
    cases yes
    cases found <;>
      exact .call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
        (.call rfl (.jump rfl (.yes rfl enough
        (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail))))))))))

theorem denied (a : Source) (x : Slot) (ok : x.Early a)
    (block : ¬x.CanEdit a) : x.Route a 95 := by
  intro r es tail
  unfold Slot.before Slot.first
  rw [List.append_assoc, List.append_assoc]
  refine still ok.1 ok.2 ?_
  cases x with
  | mk i found right own =>
    cases own with
    | false =>
      exact .call rfl (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail)))))
    | true =>
      have full : ¬(Slot.mk i found right true).Permission a :=
        fun h => block ⟨rfl, h⟩
      cases found <;>
        exact .call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
          (.call rfl (.jump rfl (.no rfl full
          (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail))))))))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

private theorem done (a : Source) (i : Nat) (out : Bytes) (prev : Option Data) :
    let r : Result := ⟨(a.p, stale), none, guard 0, prev⟩
    let off := LeafEdit.valueAt a.c out i
    Run body_102 (success r.arg) 85
      (Dispatch.pack [(5, .bytes a.v), (19, .word i), (125, num a.p),
        (127, r.saved), (141, writable a.p)])
      [.call Site.writtenMemory [writable a.p] (.page out), kw a, vw a,
       .call Site.newLeafView [.page out, width a.c.keyWidth, width a.c.valueWidth]
         (view a.c out),
       .call Site.valueOffset [view a.c out, .word i] (present (.word off)),
       newGuard a.p off a.v.length] := by
  exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
    (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl))))))))))))

theorem fast (a : Source) (x : Slot) (kv : Entry) (out : Bytes)
    (ok : x.Early a) (allowed : x.CanEdit a) : x.fast a kv out := by
  apply permit a x ok allowed
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
        (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
        (.call rfl (.jump rfl
        (.trim [5, 19, 125, 127, 141] (done a i out none)))))))))))))))
    | true =>
      exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.call rfl
        (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.call rfl
        (.jump rfl
        (.trim [5, 19, 125, 127, 141] (done a i out (some (guard 11))))))))))))))))))))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Source} {s : Store} {d : Directory} {l r xs : List Entry}
  {k v page : Bytes} {x : Slot}

theorem Base.valid (h : Base a d s xs) : leaf a.c s a.p xs :=
  h.present _ _ h.node

theorem Base.extent (h : Base a d s xs) :
    a.page.length = PageLog.extent a.c a.p ∧ a.page.length < 2 ^ 63 := by
  let ⟨_, saved, sz, cap⟩ := leafBuffer h.support h.valid
  rw [h.saved] at saved
  cases saved
  exact ⟨sz, cap⟩

theorem safe (pages : PageLog.Law) (h : Base a d s xs) : Safe a xs := by
  let ⟨len, size, cap, _⟩ := LeafEdit.positions h.valid h.saved
  have pair : payload a = Spec.payload xs := pairBytes h.valid h.saved
  have bound := h.input.2.2.2
  let ⟨_, _, _, _, _, _, ok, _⟩ := h.valid
  refine ⟨⟨?_, ?_⟩, leafFields pages h.support h.free h.present h.node h.saved,
    len, pair, ?_⟩
  · rw [n, len]
    exact Nat.lt_of_le_of_lt h.valid.2.1 (by decide)
  · rw [bytes, pair, Nat.add_assoc]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add _ bound)
    · exact (show 4294967296 * 2 ^ 20 + pairLimit < 2 ^ 63 by decide)
    apply Nat.le_trans (Nat.le_add_left _ (keyStart a.c xs.length))
    apply Nat.le_trans cap
    rw [h.extent.1]
    exact Nat.mul_le_mul (Nat.le_of_lt h.support.1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ok.2.1)
  · rw [large, n, len, size]

theorem fresh (pages : PageLog.Law) (h : Base a d s xs)
    {q : Page} {buf : Bytes} (alloc : Alloc a d q buf) :
    FreshLeaf a d s q buf := by
  let ⟨ok, locate, _⟩ := Grow.firstLaw pages _ _ _ _ _ _ _
    h.support h.free h.present h.input alloc
  exact ⟨ok, locate⟩

theorem fastEntry (pages : PageLog.Law) (h : Base a d s xs) (kv : Entry)
    (early : x.Early a) (allow : x.CanEdit a) (idx : x.i = l.length)
    (op : Op) (ready : Ready a.c d a.p op)
    (update : expected op = some (.leaf (l ++ (k, a.v) :: r))) :
    Fast a d s x kv op := by
  have checked := verified pages h.support h.free h.present
    (rs := [⟨a.p, op⟩]) ⟨ready, trivial⟩
  refine ⟨checked, ?_⟩
  let ⟨_, _, db, done, present, free, _⟩ := checked
  have node : final d [⟨a.p, op⟩] a.p = some (.leaf (l ++ (k, a.v) :: r)) :=
    (here _ _ _).trans update
  let ⟨out, saved, _⟩ := leafBuffer h.support (present _ _ node)
  have field := leafFields pages h.support free present node saved
  refine ⟨out, ?_, fast a x kv out early allow, ?_⟩
  · change (effect a.c s a.p op).bind
      (fun image => some (PageLog.put s a.p image)) = some db at done
    cases eq : effect a.c s a.p op with
    | none => rw [eq] at done; contradiction
    | some img =>
      rw [eq] at done
      cases done
      rw [here] at saved
      rw [saved]
  · rw [idx, (entry field atIndex).1]

end TreeFlow.LeafCall
