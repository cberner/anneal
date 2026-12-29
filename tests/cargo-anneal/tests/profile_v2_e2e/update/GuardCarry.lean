-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardInsertSpec
import EntryWritten

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

variable {l : Lift.Layer} {r u : Result} {d : Directory} {ts : List Request}

-- Substituting the bytes of the old guard changes no child, key or
-- checksum in the page builder.
private theorem parts (l : Lift.Layer) (r : Result) (k : Bytes) (q : Child)
    (g : Data) :
    (Lift.Add.mk l (fill r g) k q).parts = (Lift.Add.mk l r k q).parts := by
  let b := Lift.Add.mk l r k q
  let z := Lift.Add.mk l (fill r g) k q
  have same (ps : List Page) (ks : List Bytes) (i : Nat) :
      z.tail i ps ks = b.tail i ps ks := by
    induction ps generalizing ks i with
    | nil => rfl
    | cons p ps ih =>
      cases ks with
      | nil => rfl
      | cons x ks =>
        rw [Lift.Add.tail, Lift.Add.tail, ih]
        rfl
  have aligned : z.plan = b.plan := by
    unfold Lift.Add.plan
    change (match b.a.ps with
      | [] => []
      | p :: ps => z.emit 0 p (z.tail 0 ps b.a.ks)) = _
    cases b.a.ps with
    | nil => rfl
    | cons p ps =>
      dsimp only
      rw [same]
      rfl
  change z.parts = b.parts
  unfold Lift.Add.parts
  rw [aligned]
  rfl

private theorem refit {k q} (g : Data)
    (op : Refit ⟨l, r, k, q⟩ d u ts) :
    Refit ⟨l, fill r g, k, q⟩ d (fill u g) ts := by
  have eq := parts l r k q g
  cases op with
  | single small page space =>
    have updated := Refit.single (b := ⟨l, fill r g, k, q⟩) (d := d)
      (by unfold Lift.Add.split; rw [eq]; exact small) page
      (by rw [eq]; exact space)
    rw [eq] at updated
    exact updated
  | split big p h a b =>
    have updated := Refit.split (b := ⟨l, fill r g, k, q⟩) (d := d)
      (by unfold Lift.Add.split; rw [eq]; exact big) p h
      (by rw [eq]; exact a) (by rw [eq]; exact b)
    unfold middle at updated ⊢
    rw [eq] at updated
    exact updated

theorem sent (op : Return l r d u ts) :
    u.old = r.old ∧ ∀ g, Return l (fill r g) d (fill u g) ts := by
  cases op with
  | same empty eq => exact ⟨rfl, fun _ => .same empty eq⟩
  | inplace empty ne => exact ⟨rfl, fun _ => .inplace empty ne⟩
  | clone empty ne page grant =>
    exact ⟨rfl, fun g => Return.clone (r := fill r g) empty ne page grant⟩
  | rebuild k y present built =>
    exact ⟨by cases built <;> rfl,
      fun g => Return.rebuild (r := fill r g) k y present (refit g built)⟩

theorem carry {fixed s v g rs ids}
    (pages : PageLog.Law) (base : RemovePath.Inputs l.c d s)
    (op : Parent l d s)
    (lower : Carries fixed d s v g l.childSource l.rightmost r rs ids)
    (outside : l.p ∉ ids) (choice : Return l r (final d rs) u ts) :
    Carries fixed d s v g l.parent l.right u (rs ++ ts) (l.p :: ids) := by
  have seen : Lift.Visited l := Lift.visited pages (d := d) (s := s)
    ⟨base.1, base.2.1, base.2.2, op.whereAt, op.saved, op.child⟩
  exact .step l op lower outside choice (sent choice).1
    (Direct.Path.follow _ l _ seen) (Direct.Rise.joined _ seen ((sent choice).2 _))

end Update.Guard
