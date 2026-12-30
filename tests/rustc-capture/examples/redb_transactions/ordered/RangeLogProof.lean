-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RangeLogClient
import LifetimeProof
import PublicMapProof

namespace MVCC.RangeLog
open Isolation PublicMap
open GuardOps (State)

variable {f : File} {x y z : State} {i n : Nat} {p : Position}
  {es : List (Event Rows)} {e : Event Rows} {c d : Ledger}

theorem last (path : History (api f) x (es ++ [e]) y) :
    ∃ u, History (api f) x es u ∧ Step (api f) u e y := by
  generalize eq : es ++ [e] = rest at path
  cases path with
  | nil => cases (List.append_eq_nil_iff.mp eq).2
  | snoc past step =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
    exact ⟨_, past, step⟩

theorem silent (ok : Quiet e) : NoYield i ⟨n, .ownedRange⟩ [e] := by
  cases e with
  | read op => cases op <;> first | rfl | cases ok
  | _ => rfl

theorem apart {j} {h : Handle} {op} (ne : ¬(i = j ∧ n = h.name)) :
    NoYield (M := Rows) i ⟨n, .ownedRange⟩ [.read (.owned j h op)] := by
  change ((i != j || n != h.name) && true) = true
  by_cases eq : i = j
  · have diff : n ≠ h.name := fun e => ne ⟨eq, e⟩
    rw [bne_iff_ne.mpr diff, Bool.or_true]
    rfl
  rw [bne_iff_ne.mpr eq]
  rfl

theorem keep (before : Followed f x i y n p)
    (step : Step (api f) y e z) (skip : NoYield i ⟨n, .ownedRange⟩ [e]) :
    Followed f x i z n p := by
  obtain ⟨_, _, walk, past, recorded⟩ := before
  refine ⟨_, _, walk, past.snoc step, ?_⟩
  rw [NoYield, List.all_append, Bool.and_eq_true]
  exact ⟨recorded, skip⟩

theorem owned {h : Handle} (eq : h.kind = .ownedRange) : h = ⟨h.name, .ownedRange⟩ := by
  cases h
  cases eq
  rfl

theorem deliver {h : Handle} {back : Bool} {item : Entry}
    (record : Followed f x i y h.name p) (owner : h.kind = .ownedRange)
    (op : Step (api f) y (.read (.owned i h
      (.row p.span.lo p.span.hi p.span.reverse p.prior back item))) z) :
    Followed f x i z h.name (p.push back item) := by
  obtain ⟨_, _, walk, earlier, clean⟩ := record
  cases op with
  | read call =>
    cases call with
    | owned _ _ atI live _ seen =>
      obtain ⟨xs, scan, value⟩ := seen
      have eq := owned owner
      rw [eq] at live
      have next := Walk.next back walk earlier clean atI live (.inr rfl) scan
      rw [value] at next
      exact ⟨_, [], next, .nil, rfl⟩

theorem attach {parent child : Handle}
    (step : Step (api f) y (.read (.attach i parent child)) z) :
    Reading (api f) y (.attach i parent child) z := by
  cases step with | read call => exact call

theorem update {j m q} (got : put c j m q i n = some p) :
    (i = j ∧ n = m ∧ q = some p) ∨ (¬(i = j ∧ n = m) ∧ c i n = some p) := by
  rw [put] at got
  split at got
  · next hit => exact .inl ⟨hit.1, hit.2, got⟩
  · next miss => exact .inr ⟨miss, got⟩

theorem advance (path : History (api f) x es y) (step : Step (api f) y e z)
    (past : Checked f x i y c) (change : Tick c e d) :
    Checked f x i z d := by
  intro n p got kind
  cases change with
  | quiet ok => exact keep (past _ _ got kind) step (silent ok)
  | @other j h op unused _ =>
    have diff : ¬(i = j ∧ n = h.name) := by
      intro eq
      rw [eq.1, eq.2, unused] at got
      cases got
    exact keep (past _ _ got kind) step (apart diff)
  | drop =>
    rcases update got with ⟨_, _, no⟩ | ⟨_, old⟩
    · cases no
    · exact keep (past _ _ old kind) step rfl
  | @openRange j parent child b table _ _ _ =>
    rcases update got with ⟨rfl, rfl, new⟩ | ⟨_, old⟩
    · cases Option.some.inj new
      have call := attach step
      rw [owned (h := child) kind] at call
      exact ⟨_, [], .begin path call table (.inr rfl), .nil, rfl⟩
    · exact keep (past _ _ old kind) step rfl
  | @copy j parent child prev found _ source same =>
    rcases update got with ⟨rfl, rfl, new⟩ | ⟨_, old⟩
    · cases Option.some.inj new
      obtain ⟨_, _, walk, path, clean⟩ := past _ _ found kind
      have call := attach step
      rw [owned (source.trans kind), owned (same.trans kind)] at call
      exact ⟨_, [], .clone walk path clean call rfl, .nil, rfl⟩
    · exact keep (past _ _ old kind) step rfl
  | row _ _ found owner held _ =>
    rcases update got with ⟨rfl, rfl, new⟩ | ⟨diff, old⟩
    · cases Option.some.inj new
      exact deliver (past _ _ found held) owner step
    · exact keep (past _ _ old kind) step (apart diff)
  | complete _ _ borrowed _ =>
    rcases update got with ⟨_, _, new⟩ | ⟨_, old⟩
    · cases Option.some.inj new
      cases borrowed.symm.trans kind
    · exact keep (past _ _ old kind) step rfl

theorem law : Law := by
  intro f x i y es c d start record history
  induction record generalizing y with
  | nil =>
    intro n p active
    rw [start n] at active
    cases active
  | snoc _ tick ih =>
    obtain ⟨_, past, step⟩ := last history
    exact advance past step (ih _ past) tick

theorem attachBefore {j parent child} (ok : Valid (api f) y)
    (step : Step (api f) y (.read (.attach j parent child)) z) :
    j < y.db.readers.next := by
  cases attach step with
  | attach _ _ atJ => exact (ok.readers _ _ atJ).1

theorem freshEnd (ok : Valid (api f) y)
    (step : Step (api f) y e z) (tick : Tick c e d) (bound : Beyond c y) :
    Beyond d z := by
  intro j past n
  have limit := Nat.le_trans (step.valid (PublicMap.laws f) ok).2.growth past
  have old := bound j limit
  cases tick with
  | quiet | other => exact old _
  | drop =>
    rw [put]
    split
    · rfl
    · exact old _
  | openRange | copy =>
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (attachBefore ok step) limit)
    rw [put, ite_eq_right (fun h => ne h.1)]
    exact old _
  | row _ _ found | complete found =>
    rw [put]
    split
    · next hit =>
        rw [← hit.1, old _] at found
        cases found
    · exact old _

theorem allowed {h : Handle} {q a} (tick : Tick c (.read (.answer i h q a)) d) :
    Permits c i h q := by
  cases tick with
  | quiet ok => exact .inl ok
  | complete found borrow kind openIt => exact .inr ⟨borrow, _, found, kind, openIt, rfl⟩

end MVCC.RangeLog
