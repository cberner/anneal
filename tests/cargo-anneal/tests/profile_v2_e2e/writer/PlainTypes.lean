-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Trusted.Framework.Instances

namespace PlainTypes
open Trusted.MirAst Trusted.MirSemantics

-- M2 has no recursive binders. Every layout id fits the plain id
-- trie. Prove the full admission check once for this fragment so the
-- kernel need not reduce the growing trie at every local.
mutual
  def plain : MirTy → Bool
    | .recSelf _ | .recAdt _ _ => false
    | .opaqueHandle l => decide (l.id < 2 ^ 64)
    | .struct_ l fs | .union_ l fs => decide (l.id < 2 ^ 64) && fields fs
    | .adtEnum l fs => decide (l.id < 2 ^ 64) && fields fs
    | .tuple fs => fields fs
    | .ref _ t | .rawPtr _ t | .slice t | .array t _ | .vec t | .box t
    | .rangeTo t | .rangeFrom t | .range t | .option t | .unsafeCell t
    | .atomic t => plain t
    | _ => true

  def fields : List MirTy → Bool
    | [] => true
    | t :: ts => plain t && fields ts
end

private theorem empty (fuel k : Nat) :
    NatTrieV2.find? fuel (.leaf : NatTrieV2 MirTy) k = none := by
  induction fuel generalizing k with
  | zero => rw [NatTrieV2.find?]; split <;> rfl
  | succ n ih =>
    rw [NatTrieV2.find?]
    split
    · rfl
    · split <;> exact ih _

private theorem insert (n k : Nat) (table : NatTrieV2 Unit)
    (h : k < 2 ^ n) : ∃ u, table.insert? n k () = some u := by
  induction n generalizing k table with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst k
    exact ⟨_, rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have smaller : Nat.div k 2 < 2 ^ n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    rw [NatTrieV2.insert?]
    split
    · exact ⟨_, rfl⟩
    · split
      · let ⟨u, hu⟩ := ih _ table.zero smaller
        rw [hu]
        exact ⟨_, rfl⟩
      · let ⟨u, hu⟩ := ih _ table.one smaller
        rw [hu]
        exact ⟨_, rfl⟩

private def Handles (t : MirTy) :=
  ∀ a, ∃ b, recAdmitWalkV2 none t (.leaf, a) = some (.leaf, b)

private def Accepts (ts : List MirTy) :=
  ∀ a, ∃ b, recAdmitWalkListV2 none ts (.leaf, a) = some (.leaf, b)

private theorem vec (t : MirTy) (h : plain t = true) (ok : Handles t) :
    Handles (.vec t) ∧ Handles (.box t) := by
  cases t with
  | recSelf _ => cases h
  | _ => exact ⟨ok, ok⟩

mutual
  private theorem walk (t : MirTy) (h : plain t = true) : Handles t := by
    cases t with
    | recSelf _ | recAdt _ _ => cases h
    | opaqueHandle l =>
      intro a
      rw [recAdmitWalkV2, empty]
      let ⟨b, hb⟩ := insert recKeyFuelV2 l.id a (of_decide_eq_true h)
      exact ⟨b, by rw [hb]⟩
    | struct_ l fs | union_ l fs | adtEnum l fs =>
      intro a
      simp only [plain, Bool.and_eq_true, decide_eq_true_eq] at h
      have ok := walkList fs h.2
      rw [recAdmitWalkV2, empty]
      cases a.find? recKeyFuelV2 l.id with
      | some _ => exact ok a
      | none =>
        let ⟨u, step⟩ := insert recKeyFuelV2 l.id a h.1
        rw [step]
        exact ok u
    | tuple fs => exact walkList fs h
    | box e => exact (vec e h (walk e h)).2
    | vec e => exact (vec e h (walk e h)).1
    | ref _ e | rawPtr _ e | slice e | array e _ | rangeTo e
    | rangeFrom e | range e | option e | unsafeCell e | atomic e => exact walk e h
    | _ => exact fun a => ⟨a, rfl⟩

  private theorem walkList (ts : List MirTy) (h : fields ts = true) :
      Accepts ts := by
    intro a
    cases ts with
    | nil => exact ⟨a, rfl⟩
    | cons t ts =>
      rw [fields, Bool.and_eq_true] at h
      let ⟨b, hb⟩ := walk t h.1 a
      let ⟨c, hc⟩ := walkList ts h.2 b
      exact ⟨c, by rw [recAdmitWalkListV2, hb]; exact hc⟩
end

private theorem append (xs ys : List MirTy) (h : fields xs = true)
    (g : fields ys = true) : fields (xs ++ ys) = true := by
  induction xs with
  | nil => exact g
  | cons x xs ih =>
    rw [fields, Bool.and_eq_true] at h
    rw [List.cons_append, fields, h.1, ih h.2, Bool.and_self]

private theorem allFields (bs : List Body) (h : bs.all (fun b => fields b.locals) = true) :
    fields (bodiesLocalTysV2 bs) = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact append b.locals _ h.1 (ih h.2)

theorem admitted {p : Program} (vt : p.vtables = [])
    (h : p.bodies.all (fun b => fields b.locals) = true) :
    programRecTysAdmittedV2 p = true := by
  let ⟨_, ok⟩ := walkList _ (allFields _ h) .leaf
  unfold programRecTysAdmittedV2
  rw [vt]
  change recTysAdmittedV2 (bodiesLocalTysV2 p.bodies) = true
  rw [recTysAdmittedV2, ok]

end PlainTypes
