-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiSets
import MultiGroupLaws

namespace Ordered.Multimap
open Spec TableApi TableProgress.Multi

private theorem values {f g bs vs} (group : Group f) (ok : Decodes g bs vs group)
    (p : Pool) (ds) : stream vs p g bs ds group := by
  cases group with
  | leaf key n fits =>
    have eq : n = vs.length := ok.1
    exact inlineLaw _ _ _ _ _ (Nat.zero_le _) (eq ▸ fits) ds
  | branch i t sum src fits =>
    have eq : i.rows .unbounded .unbounded = vs := ok
    rw [← eq]
    exact valuesLaw _ i p ds fits

private theorem delivery (f d p k raw) : Delivery f d p k raw := by
  intro g bs b group _ _ ok
  cases group with
  | leaf key n fits =>
    have pos : 1 ≤ bias + n := Nat.lt_add_right _ (by decide : 0 < bias)
    have eq : n = (d raw).length := ok.1
    refine ⟨?_, ⟨rfl, .no 10 rfl (Nat.not_lt_of_ge pos) (.done 1 rfl)⟩, ?_⟩
    · cases f <;> exact complete (.step .done)
    · exact inlineLaw _ _ _ _ _ (Nat.zero_le _) (eq ▸ fits)
  | branch i t sum src fits =>
    let child := Group.branch i t sum src fits
    refine ⟨?_, (opening.builds f g bs raw child).1, values child ?_ p⟩
    · cases f <;> exact complete (.pass (.step .done))
    · exact ok

private theorem point (f vs) : PointCalls f vs := by
  have get : ∀ m, m ∈ [mutValues f, readValues f, getInner f] →
      Executes (simple vs.length) m
        [.call .lookup, .call (if vs.isEmpty then .empty else .openGroup)]
        (if vs.isEmpty then .empty else .group) := by
    intro m member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases f <;> cases vs
      <;> first | exact complete (.step (.pass (.pass (.step .done))))
                | exact complete (.step (.pass (.step (.pass .done))))
  refine ⟨get _ (.head _), get _ (.tail _ (.head _)),
    get _ (.tail _ (.tail _ (.head _))), ?_⟩
  cases f <;> exact complete (.step (.pass (.step .done)))

private theorem reads {c d xs} (f k) (valid : Valid c d xs) : PointReads f d xs k := by
  refine ⟨point _ _, ?_⟩
  unfold membersAt
  cases h : lookup k xs with
  | none =>
    intro image emptyRoot ds
    apply valuesLaw
    unfold Image.rows
    rw [emptyRoot]
    exact Nat.two_pow_pos _
  | some raw =>
    intro g bs group _ ok
    have size : groupSize group = (d raw).length := by
      cases group with
      | leaf => exact ok.1
      | branch => exact congrArg List.length ok
    have live : (d raw).isEmpty = false := by
      cases h' : d raw with
      | nil => exact False.elim ((valid.2.2 k raw h).1 h')
      | cons => rfl
    have calls := point f (d raw)
    unfold PointCalls at calls
    rw [live, ← size] at calls
    have build := opening.builds f g bs raw group
    exact ⟨.read calls.1 build, .read calls.2.1 build,
      .own calls.2.2.2 (.read calls.2.2.1 build), values group ok pool⟩

private def enqueue : Flow := .attempt (.emit .queue .again)

private theorem queue (i : Input) (pages : List Dispatch.Data) :
    Returns (((pages.map (fun _ => (false, []))).flatMap (fun x => run i x enqueue)) ++
      [.call .subtractGroup, .call .retire, .check, .out .group])
      (pages.map (fun _ => Event.call .queue) ++ [.call .subtractGroup, .call .retire])
      (some .group) := by
  induction pages with
  | nil => exact .step (.step (.pass .done))
  | cons _ _ ih => exact .pass (.step ih)

private theorem erase (f : Bool) (vs : List Entry) (live : vs ≠ [])
    (pages : List Dispatch.Data) :
    Executes (simple vs.length (!pages.isEmpty) pages) (removeAll f)
      (.call .erase :: pages.map (fun _ => Event.call .queue) ++
        [.call .subtractGroup, .call .retire]) .group := by
  cases vs with
  | nil => exact False.elim (live rfl)
  | cons e es =>
    cases pages with
    | nil => cases f <;> exact complete (.step (.pass (.step (.step (.pass .done)))))
    | cons p ps =>
      let i := simple (e :: es).length true (p :: ps)
      cases f <;> exact complete (.step (.pass (queue i (p :: ps))))

theorem remove : RemoveAll := by
  intro f c cmp d xs k p order valid
  have le := bound order valid k
  refine ⟨sorted valid k, reads f k valid, le,
    publish order valid k List.Pairwise.nil
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) valid.2.1) (Nat.sub_add_cancel le), ?_⟩
  unfold membersAt
  cases h : lookup k xs with
  | none =>
    refine ⟨rfl, ?_, ?_⟩
    · cases f <;> exact complete (.step (.pass (.pass (.step .done))))
    · intro image emptyRoot ds
      apply valuesLaw
      unfold Image.rows
      rw [emptyRoot]
      exact Nat.two_pow_pos _
  | some raw =>
    exact ⟨delivery _ _ _ _ _, erase f _ (valid.2.2 k raw h).1 _, erased ..⟩

private theorem metadata (f n) : Metadata f n := by
  cases f <;> exact ⟨complete .done, complete .done,
    complete (.step (.pass .done)), complete (.step (.pass .done))⟩

private theorem ranges (f n) : Ranges f n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases f <;> exact complete (.step .done)
  · cases f <;> exact complete (.step .done)
  · cases f <;> exact complete (.step (.pass .done))
  · cases f <;> exact complete (.step (.pass .done))
  · intro m h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases f <;> exact complete (.step .done)
  · intro m h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      cases f <;> exact complete (.step (.pass (.step .done)))

private theorem reachable {xs ds rs} (answers : Scan.Answers xs ds rs) :
    ∀ e, Scan.Reply.item e ∈ rs → e ∈ xs := by
  induction answers with
  | stop => intro e h; cases h
  | empty _ _ ih =>
    intro e h
    cases h with
    | tail _ rest => exact ih e rest
  | front _ _ ih =>
    intro e h
    cases h with
    | head => exact .head _
    | tail _ rest => exact .tail _ (ih e rest)
  | back _ _ ih =>
    intro e h
    cases h with
    | head => exact List.mem_append.mpr (.inr (.head _))
    | tail _ rest => exact List.mem_append.mpr (.inl (ih e rest))
  | @error xs ds side p =>
    intro e h
    cases h with
    | tail _ rest =>
      have no : ∀ n, Scan.Reply.item e ∉ List.replicate n Scan.Reply.previousIo := by
        intro n
        induction n with
        | zero => intro bad; cases bad
        | succ n ih =>
          rw [List.replicate_succ]
          intro bad
          cases bad with
          | tail _ more => exact ih more
      exact False.elim (no _ rest)

-- Lift each actual step, retaining its world, remaining length, direction,
-- error latch and guard. The decoder is never called for a missing item.
private theorem lift {f} {i : Image f none} {decode : Point.Guard → Bytes → Group f}
    {d plan n v log ds rs a b}
    (ok : ∀ e g bs, e ∈ i.rows a b → Scan.Backed i.world g e → i.store g.page = some bs →
      Decodes g bs (d e.2) (decode (collectionGuard g bs) e.2))
    (steps : Steps i.world (groups decode plan) n v log ds rs)
    (mem : ∀ e, Scan.Reply.item e ∈ rs → e ∈ i.rows a b) :
    Steps i.world (decoded d decode plan) n v log ds rs := by
  induction steps with
  | stop done => exact .stop done
  | done inner call _ ih => exact .done inner call (ih (fun e h => mem e (.tail _ h)))
  | item inner backed stored call _ ih =>
    exact .item inner backed stored ⟨call, values _ (ok _ _ _ (mem _ (.head _)) backed stored) _ _⟩
      (ih (fun e h => mem e (.tail _ h)))
  | fail refused inner call _ ih =>
    exact .fail refused inner call (ih (fun e h => mem e (.tail _ h)))
  | latched inner call _ ih => exact .latched inner call (ih (fun e h => mem e (.tail _ h)))

private theorem openings {f n a b v} {i : Image f none}
    (calls : Ranges f n) (start : Scan.Starts i.world i.source a b v) :
    Openings i n a b v := by
  obtain ⟨mi, ri, ms, rs, ranges, owns⟩ := calls
  have writable : Opened i n (mutBounds f) a b false v := .scan ms start
  have read : Opened i n (readBounds f) a b false v := .scan rs start
  refine ⟨.borrow true (ranges _ (by simp)) writable, .borrow false (ranges _ (by simp)) read,
    .own (owns _ (by simp)) read, ?_, ?_⟩
  · intro x y _ _
    exact ⟨.borrow true (ranges _ (by simp)) writable, .borrow false (ranges _ (by simp)) read,
      .own (owns _ (by simp)) read⟩
  · intro left right
    subst a; subst b
    exact ⟨.iter true mi (.borrow true (ranges _ (by simp)) writable),
      .iter false ri (.borrow false (ranges _ (by simp)) read), .own (owns _ (by simp)) read⟩

theorem browse : Browse := by
  intro f i d _
  refine ⟨metadata _ _, ranges _ _, ?_⟩
  intro a b low high
  refine ⟨?_, ?_, ?_⟩
  · have good := i.valid
    unfold Image.rows
    cases h : i.source with
    | none => exact List.Pairwise.nil
    | some t =>
      rw [h] at good
      exact (((MapProof.map_laws _ _ i.order).2 _ _ _ good.2).2.1 a b).1
  · have good := i.valid
    unfold Image.rows
    cases h : i.source with
    | none =>
      intro k raw
      exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
    | some t =>
      rw [h] at good
      have rows : Update.rows (some t) = t.rows := by
        simp [Update.rows, contents]
      rw [rows]
      exact (((MapProof.map_laws _ _ i.order).2 _ _ _ good.2).2.1 a b).2.2
  · intro decode ok plan ds
    obtain ⟨v, rs, start, steps, answers, budget, normal⟩ :=
      TableProgress.Multi.law.traversal _ i a b low high decode plan ds
    exact ⟨v, rs, openings (ranges _ _) start, lift ok steps (reachable answers),
      answers, budget, normal⟩

theorem law : Law := ⟨edits, remove, browse, nested⟩

end Ordered.Multimap
