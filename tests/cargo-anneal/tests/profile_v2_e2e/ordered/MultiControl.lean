-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiPublicSpec

namespace Ordered.Multimap
open Spec TableApi

-- Stop at the selected residual. The preceding services and writes are
-- a finite prefix of the successful path, even inside either loop.
private theorem stops {es xs r} (h : Returns es xs r) (ok : r ≠ none) :
    Finishes es := by
  induction h with
  | error => exact False.elim (ok rfl)
  | done =>
    intro before after eq
    cases before with
    | nil => cases eq
    | cons _ bs =>
      have tail := (List.cons.inj eq).2
      cases bs <;> cases tail
  | pass _ ih =>
    intro before after eq
    cases before with
    | nil => exact .error
    | cons _ bs =>
      rw [← (List.cons.inj eq).1]
      exact .pass (ih ok bs after (List.cons.inj eq).2)
  | step _ ih =>
    intro before after eq
    cases before with
    | nil => cases eq
    | cons _ bs =>
      rw [← (List.cons.inj eq).1]
      exact .step (ih ok bs after (List.cons.inj eq).2)
  | write _ ih =>
    intro before after eq
    cases before with
    | nil => cases eq
    | cons _ bs =>
      rw [← (List.cons.inj eq).1]
      exact .write (ih ok bs after (List.cons.inj eq).2)

theorem complete {i m xs a} (h : Returns (trace i m) xs (some a)) :
    Executes i m xs a := ⟨h, stops h (by intro eq; cases eq)⟩

private theorem copy (rows : List Entry) {es xs r} (h : Returns es xs r) :
    Returns (writes rows ++ es) (writes rows ++ xs) r := by
  induction rows with
  | nil => exact h
  | cons _ _ ih => exact .write ih

private def putBody : Flow :=
  .choose .atSlot (.emit .appendOld .again)
    (.emit .appendNew (.emit .appendOld .again))

private def cutBody : Flow :=
  .choose .other .again (.emit .appendOld .again)

private theorem unchanged (i : Input) (xs : List Entry) (m : Flow)
    (one : ∀ k, run i (false, k) m = [.append k]) :
    (ordinary xs).flatMap (fun x => run i x m) = writes xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change run i (false, e.1) m ++ (ordinary es).flatMap _ = _
    rw [one, ih]
    rfl

private theorem putLoop (i : Input) (left right : List Entry) :
    (ordinary left ++ mark right).flatMap (fun x => run i x putBody) ++
      (if right.isEmpty then [Event.append i.v] else []) =
    writes (left ++ (i.v, []) :: right) := by
  rw [List.flatMap_append, unchanged i left putBody (fun _ => rfl)]
  cases right with
  | nil => simp [mark, writes]
  | cons e es =>
    rw [mark, List.flatMap_cons, unchanged i es putBody (fun _ => rfl)]
    simp [writes, putBody, run, test, effect]

private theorem cutLoop (i : Input) (left right : List Entry) (e : Entry) :
    (ordinary left ++ mark (e :: right)).flatMap (fun x => run i x cutBody) =
    writes (left ++ right) := by
  rw [List.flatMap_append, mark, List.flatMap_cons,
    unchanged i left cutBody (fun _ => rfl), unchanged i right cutBody (fun _ => rfl)]
  simp [writes, cutBody, run, test]

theorem wrapper (f add : Bool) (i : Input) :
    Executes i (if add then insertPair f else removePair f)
      [.call (if add then .put else .cut), .call .disarm] .forward := by
  cases f <;> cases add <;> exact complete (.step (.step .done))

private def inserted (hit : Bool) : List Event :=
  if hit then [.out (flag hit)] else [.call .inc, .out (flag hit)]

private def promote (hit : Bool) : List Event :=
  .check :: .call .promote :: .call .addMember :: .check ::
    (if !hit then .call .publish :: .check :: inserted hit else [.abort])

private noncomputable def build (i : Input) : List Event :=
  let finish := Event.call .inline :: .check :: inserted i.hit
  i.slots.flatMap (fun x => run i x putBody) ++
    (if i.last then .append i.v :: finish else finish)

private theorem putTrace (f : Bool) (i : Input) :
    trace i (putPair f) = .check :: .call .lookup :: .check ::
      (if i.n != 0 then
        if i.layout.tree then .call .addMember :: .check :: .call .publish ::
          .check :: inserted i.hit
        else if i.hit then [.out .yes]
        else if i.layout.small then
          if i.layout.fits then build i else promote i.hit
        else promote i.hit
      else if i.layout.small then
        [.append i.v, .call .inline, .check, .call .inc, .out .no]
      else [.call .addMember, .check, .call .publish, .check, .call .inc, .out .no]) := by
  cases f <;> rfl

private theorem built (l : Layout) (v : Bytes) (left right : List Entry) :
    Returns (build (input l v left right none))
      (writes (left ++ (v, []) :: right) ++ [.call .inline, .call .inc]) (some .no) := by
  let i := input l v left right none
  let finish := [Event.call .inline, .check, .call .inc, .out .no]
  have eq : build i = writes (left ++ (v, []) :: right) ++ finish := by
    rw [show writes (left ++ (v, []) :: right) = writes (left ++ (i.v, []) :: right)
      from rfl, ← putLoop i left right, List.append_assoc]
    cases right <;> rfl
  rw [eq]
  exact copy _ (.step (.pass (.step .done)))

private theorem nonzero {xs : List Entry} (h : xs.isEmpty = false) :
    (xs.length != 0) = true := by cases xs <;> cases h; rfl

theorem put (f : Bool) (l : Layout) (v : Bytes) (left right : List Entry)
    (old : Option Bytes) :
    Executes (input l v left right old) (putPair f)
      (insertCalls l (left ++ changeValue v old right)
        (left ++ (v, []) :: right) old.isSome) (flag old.isSome) := by
  apply complete
  rw [putTrace]
  cases h : (left ++ changeValue v old right).isEmpty with
  | true =>
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp (List.isEmpty_iff.mp h)
    subst left
    cases old with
    | some => cases b
    | none =>
      change right = [] at b
      subst right
      rcases l with ⟨t, s, fit, leaf⟩
      cases s
      · exact .pass (.step (.pass (.step (.pass (.step (.pass (.step .done)))))))
      · exact .pass (.step (.pass (.write (.step (.pass (.step .done))))))
  | false =>
    have nz := nonzero h
    simp only [input, nz, ite_true, insertCalls, h, Bool.false_eq_true, ite_false,
      List.cons_append, List.nil_append]
    rcases l with ⟨t, s, fit, leaf⟩
    cases t
    · cases old
      · cases s <;> cases fit
        · exact .pass (.step (.pass (.pass (.step (.step (.pass
            (.step (.pass (.step .done)))))))))
        · exact .pass (.step (.pass (.pass (.step (.step (.pass
            (.step (.pass (.step .done)))))))))
        · exact .pass (.step (.pass (.pass (.step (.step (.pass
            (.step (.pass (.step .done)))))))))
        · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ite_true,
            Bool.and_self, List.append_assoc, List.singleton_append]
          exact .pass (.step (.pass (built _ _ _ _)))
      · exact .pass (.step (.pass .done))
    · cases old
      · exact .pass (.step (.pass (.step (.pass (.step (.pass (.step .done)))))))
      · exact .pass (.step (.pass (.step (.pass (.step (.pass .done))))))

private def removed (a : MultiAction) : List Event :=
  [.call a, .check, .call .dec, .out .yes]

private def live (l : Layout) : List Event :=
  if l.leaf then
    if l.small then [.call .inline, .check, .call .freeRoot, .call .dec, .out .yes]
    else removed .publish
  else removed .publish

private theorem cutTrace (f : Bool) (i : Input) :
    trace i (cutPair f) = .call .lookup :: .check ::
      (if i.n == 0 then [.out .no]
      else if i.layout.tree then .call .cutMember :: .check ::
        (if !i.hit then [.out .no]
        else if i.n != 1 then .check :: live i.layout else removed .erase)
      else if i.hit then
        if i.n == 1 then removed .erase
        else i.slots.flatMap (fun x => run i x cutBody) ++ removed .inline
      else [.out .no]) := by
  cases f <;> rfl

private theorem size (left right : List Entry) (e : Entry) :
    (left ++ e :: right).length = (left ++ right).length + 1 := by
  rw [List.length_append, List.length_append, List.length_cons, Nat.add_assoc]

private theorem found (f : Bool) (l : Layout) (v b : Bytes) (left right : List Entry) :
    Executes (input l v left right (some b)) (cutPair f)
      (deleteCalls l (left ++ (v, b) :: right) (left ++ right) true) .yes := by
  apply complete
  rw [cutTrace]
  have notEmpty : (left ++ (v,b) :: right).isEmpty = false := by cases left <;> rfl
  let i := input l v left right (some b)
  have loop : i.slots.flatMap (fun x => run i x cutBody) = writes (left ++ right) :=
    cutLoop i left right (v, b)
  rw [loop]
  simp only [input, changeValue, size, deleteCalls, notEmpty,
    Option.isSome_some, Bool.not_false, Bool.not_true, Bool.true_and,
    Bool.false_eq_true, ite_false, ite_true]
  cases h : left ++ right with
  | nil =>
    rcases l with ⟨t, s, fit, leaf⟩
    cases t
    · exact .step (.pass (.step (.pass (.step .done))))
    · exact .step (.pass (.step (.pass (.step (.pass (.step .done))))))
  | cons e es =>
    rcases l with ⟨t, s, fit, leaf⟩
    cases t
    · simp only [List.cons_append, List.nil_append, List.append_assoc,
        List.isEmpty_cons, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      exact .step (.pass (copy _ (.step (.pass (.step .done)))))
    · cases leaf <;> cases s
      · exact .step (.pass (.step (.pass (.pass (.step (.pass (.step .done)))))))
      · exact .step (.pass (.step (.pass (.pass (.step (.pass (.step .done)))))))
      · exact .step (.pass (.step (.pass (.pass (.step (.pass (.step .done)))))))
      · exact .step (.pass (.step (.pass (.pass (.step (.pass (.step (.step .done))))))))

theorem cut (f : Bool) (l : Layout) (v : Bytes) (left right : List Entry)
    (old : Option Bytes) :
    Executes (input l v left right old) (cutPair f)
      (deleteCalls l (left ++ changeValue v old right)
        (left ++ right) old.isSome) (flag old.isSome) := by
  cases old with
  | some b => exact found f l v b left right
  | none =>
    apply complete
    rw [cutTrace]
    simp only [input, changeValue, deleteCalls, Option.isSome_none, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true]
    rcases l with ⟨t, s, fit, leaf⟩
    cases t
    · cases left <;> cases right <;> exact .step (.pass .done)
    · cases left
      · cases right
        · exact .step (.pass .done)
        · exact .step (.pass (.step (.pass .done)))
      · exact .step (.pass (.step (.pass .done)))

end Ordered.Multimap
