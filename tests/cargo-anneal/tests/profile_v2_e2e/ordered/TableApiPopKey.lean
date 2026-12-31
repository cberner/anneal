-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopKeySpec
import SingleLookup
import FlowFields
import GuardExit
import OldGuard
import ScanRead

namespace TableApi.Pop
open Spec Dispatch Point

open Update.Guard

private theorem quietKey (f b lo n) : Quiet f (Update.oldGuard b lo n absent) := by
  cases f <;> exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))

theorem keyBuilt {f} {j : TreeFlow.RemovePath.Job} {i k v}
    (types : Types f j.a.c) (fields : Fields.LeafFields j.a.c j.a.page j.xs)
    (found : j.xs[i]? = some (k, v)) : KeyBuilt f j i k := by
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp found
  have field := (fields.entry bound).1
  rw [same] at field
  have fits : typed f k := Scan.Read.sized types.1 field
  have size := fields.header.length
  have read := Point.decode f k fits
  unfold KeyBuilt keyGuard
  dsimp only
  cases delayed : j.delayed with
  | true =>
    have le : k.length ≤ j.a.page.length := by
      refine Nat.le_trans ?_ field.bound
      rw [field.size]; exact Nat.le_add_left _ _
    have len := Nat.lt_of_le_of_lt le size
    have full : Fields.Slice k 0 k.length k :=
      ⟨(Nat.zero_add _).symm, Nat.le_refl _,
        by rw [List.drop_zero, Nat.sub_zero, List.take_length]⟩
    have copy := Update.readSlice f (tag := 2) (items := [.page k]) absent []
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))) full len
    refine ⟨?_, ⟨_, _, _, copy.1, copy.2, read⟩, quietKey _ _ _ _, fun _ => ?_⟩
    · cases f <;> exact .jump rfl (.done rfl rfl)
    · exact fromSlice full
  | false =>
    cases owned : j.own with
    | true =>
      have arc := Update.readSlice f (tag := 3) (items := [.page j.a.page]) absent
        [.call 52 [.page j.a.page] (.page j.a.page)]
        (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) field size
      refine ⟨?_, ⟨_, _, _, arc.1, arc.2, read⟩, quietKey _ _ _ _, fun _ => fromSlice field⟩
      cases f <;> exact .jump rfl (.done rfl rfl)
    | false =>
      let page := immutable j.a.p j.a.page
      have loan := Update.readSlice f (tag := 0) (items := [page]) absent
        [.call 12 [page] (.page j.a.page)]
        (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) field size
      refine ⟨?_, ⟨_, _, _, loan.1, loan.2, read⟩, quietKey _ _ _ _, fun _ => fromSlice field⟩
      cases f <;> exact .jump rfl (.done rfl rfl)

open TreeFlow PlanDelete PageLog

-- Replay the successful remove_at call with arbitrary constructor
-- results. In particular, the controller cannot exchange their roles
-- or replace either one with a placeholder on the way out.
private theorem moved (s : Single) (own : Bool) (d : Disposition) (k v : Data) :
    let node := s.a.outcome (one s.i) d
    Dispatch.Run FlowMir.body_91 (success (.fields [node, TreeFlow.present k, v])) 47
      (Dispatch.pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (4, boolean true),
        (6, s.a.rd), (27, boolean own), (84, node)]) (slotMove s own k v) := by
  cases own
  · exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
      (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))
  · exact .call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))))

private theorem moving (s : Single) (own : Bool) (d : Disposition) (k v : Data) :
    let node := s.a.outcome (one s.i) d
    Dispatch.Run FlowMir.body_91 (success (.fields [node, TreeFlow.present k, v])) 37
      (Dispatch.pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (4, boolean true),
        (6, s.a.rd), (18, s.a.result d), (27, boolean own)])
      ((match d with
        | .delete => []
        | .merge => [s.a.shared]
        | .rebuild => [s.a.rebuild]) ++ slotMove s own k v) := by
  cases d
  · exact .jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (moved s own .delete k v)))
  · exact .jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (moved s own .merge k v))))
  · exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (moved s own .rebuild k v))))))

private theorem inPlace (s : Single) (k v : Data) (bounds : s.start ≤ s.stop) :
    Dispatch.Run FlowMir.body_91
      (success (.fields [subtree s.p, TreeFlow.present k, v])) 24
      (Dispatch.pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (39, .word s.start),
        (40, .word s.stop), (45, TreeFlow.present k)])
      [s.a.readNumber, s.a.prepare, .call TreeFlow.Site.keyWidth [] (width s.c.keyWidth),
       .call TreeFlow.Site.removeLater [writable s.p, .word s.start, .word (s.stop - s.start),
         .word s.i, width s.c.keyWidth] v] := by
  have sub := Nat.not_lt_of_ge bounds
  exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.check rfl sub
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl)))))))))))

private theorem chosen (s : Single) (own : Bool) (d : Disposition) (k v : Data)
    (bounds : s.start ≤ s.stop) :
    Dispatch.Run FlowMir.body_91 (success (.fields
      [s.a.completed (one s.i) true own d, TreeFlow.present k, v])) 10
      (s.state true own true d) (slotEvents s own d k v) := by
  cases off : Cut.fast true own d with
  | false =>
    unfold slotEvents Cut.completed
    rw [off]
    cases own with
    | false => exact .jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 6, 18, 27] (moving s false d k v)))
    | true =>
      have skip : tag d ≠ 2 := by
        cases d
        · decide
        · decide
        · contradiction
      exact .jump rfl (.jump rfl (.call rfl (.no rfl skip (.jump rfl
        (.trim [1, 2, 3, 4, 6, 18, 27] (moving s true d k v))))))
  | true =>
    cases d
    · contradiction
    · contradiction
    · have yes : own = true := ((Bool.and_eq_true true own).mp off).2
      rw [yes]
      refine .jump rfl (.jump rfl (.call rfl (.yes rfl rfl (.call rfl (.jump rfl
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
        (.jump rfl (.trim [1, 2, 3, 39, 40, 45] ?_)))))))))))))
      exact inPlace s k v bounds

private theorem concrete (s : Single) (own : Bool) (d : Disposition) (k v : Data)
    (hi : s.i < s.a.n) (bounds : s.start ≤ s.stop) :
    Dispatch.Trace FlowMir.body_91 (s.input true true)
      (opened s.c s.p s.page ++ [.call TreeFlow.Site.pairCount [s.a.rd] (.word s.a.n),
        s.a.decideCall d, s.a.readNumber, s.a.permission own] ++ slotEvents s own d k v)
      (success (.fields [s.a.completed (one s.i) true own d, TreeFlow.present k, v])) := by
  refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl hi
    (.call rfl (.call rfl (.call rfl
    (.trim [1, 2, 3, 4, 5, 6, 18, 27] ?_)))))))))
  exact chosen s own d k v bounds

private theorem nativeGuards (s : Single) (own : Bool) : NativeGuards s own := by
  unfold NativeGuards
  split
  · exact ⟨.call rfl (.done rfl rfl), s.deferred⟩
  · cases own <;> exact ⟨.call rfl (.done rfl rfl), .call rfl (.done rfl rfl)⟩

private theorem built {f : Bool} {j : RemovePath.Job} {i : Nat} {e : Entry}
    (s : Single) (same : s = ⟨j.a.c, j.a.p, j.a.page, i, j.a.q⟩)
    (types : Types f j.a.c) (fields : Fields.LeafFields j.a.c j.a.page j.xs)
    (row : j.xs[i]? = some e) (entry : s.kv = e)
    (delay : j.delayed = Cut.fast true j.own s.a.choice) (key : KeyBuilt f j i e.1) :
    Constructors f s j.own (keyGuard j i e.1)
      (payload j.a.c j.a.p j.a.page i e.2 (source j)) := by
  have raw := key.1
  obtain ⟨_, _, _, loan, _, shared, _, pending, _⟩ :=
    Update.returnedAt (fun _ => types) j.a.p fields row
  have span : s.keySpan =
      let start := Fields.boundary j.a.page j.a.c.keyWidth 4 (keyStart j.a.c j.xs.length)
      Data.range (start i) (start (i + 1)) := by
    have count : LeafEdit.count j.a.page = j.xs.length := fields.header.count.read
    subst s
    change Data.range (LeafEdit.keyAt j.a.c j.a.page i)
      (LeafEdit.keyAt j.a.c j.a.page (i + 1)) = _
    unfold LeafEdit.keyAt
    rw [count]
    rfl
  unfold Constructors source
  rw [← delay, entry, span]
  cases fast : j.delayed with
  | true =>
    rw [fast] at raw
    subst s
    exact ⟨raw, pending⟩
  | false =>
    rw [fast] at raw
    subst s
    cases own : j.own with
    | true => rw [own] at raw; exact ⟨raw, shared⟩
    | false => rw [own] at raw; exact ⟨raw, loan⟩

theorem slot {f c} {j : RemovePath.Job} {i : Nat} {e : Entry}
    (cfg : j.a.c = c) (ids : j.a.ids = [i]) (single : j.single = true)
    (allow : j.allow = true) (types : Types f c)
    (fields : Fields.LeafFields c j.a.page j.xs) (row : j.xs[i]? = some e)
    (reply : j.reply.arg = j.a.completed j.sel j.allow j.own j.a.choice)
    (key : KeyBuilt f j i e.1)
    (drop : Drops f c (payload c j.a.p j.a.page i e.2 (source j)) j i) :
    let k := keyGuard j i e.1
    let v := payload c j.a.p j.a.page i e.2 (source j)
    Slot f ⟨c, j.a.p, j.a.page, i, j.a.q⟩ j e k v
      (Point.ok (.fields [j.reply.arg, Point.present k, v])) := by
  subst c
  let s : Single := ⟨j.a.c, j.a.p, j.a.page, i, j.a.q⟩
  have cut : s.a = j.a := by
    change TreeFlow.Cut.mk _ _ _ [i] _ = j.a
    rw [← ids]
  have delay : j.delayed = Cut.fast true j.own s.a.choice := by
    rw [RemovePath.Job.delayed, single, allow, cut, Bool.true_and]
  have result : j.reply.arg = s.a.completed (one i) true j.own s.a.choice := by
    rw [reply, cut, RemovePath.Job.sel, single, ids, allow]
    rfl
  obtain ⟨entry, len⟩ := TreeFlow.entry fields row
  have hi : s.i < s.a.n := by
    have count : LeafEdit.count j.a.page = j.xs.length := fields.header.count.read
    change i < LeafEdit.count j.a.page
    rw [count]
    exact (List.getElem?_eq_some_iff.mp row).1
  have bounds : s.start ≤ s.stop := Nat.le.intro len.symm
  have exec := s.execute ⟨.cons (by intro a mem; cases mem) .nil, by
    intro a mem
    rw [List.mem_singleton.mp mem]
    exact hi⟩ bounds
  have events : ∀ own d, s.rest true own true d =
      slotEvents s own d (guard 10) (guard 11) := by
    intro own d
    cases own <;> cases d <;> rfl
  refine ⟨cut, single, allow, entry, exec, exec.2.2.1 _ _ _, events _ _, ?_, delay,
    nativeGuards s _, rfl, rfl, built s rfl types fields row entry delay key,
    key.2.2.1, drop, ?_, rfl⟩
  · rw [result]; rfl
  · rw [result]
    exact concrete s _ _ _ _ hi bounds

end TableApi.Pop
