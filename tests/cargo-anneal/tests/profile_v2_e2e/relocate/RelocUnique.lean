-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocSpec
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
import Init.RCases

namespace Reloc
open Spec

section
variable {k : Kind} {r : Plan} {b : Instance} {v a w d : Data}
    {f g j : Frame} {fn : Site} {xs : List Data} {s t : Regs} {pc : Nat}

-- The split witnesses used for slice reads and writes specify a single
-- result. A caller cannot choose bytes by choosing a different split.
theorem Slice.bytes {bs part : Bytes} {lo hi : Nat}
    (h : Slice bs lo hi part) : (bs.drop lo).take (hi - lo) = part := by
  obtain ⟨pre, post, e, size, stop⟩ := h
  rw [e, ← stop, Nat.add_sub_cancel_left, List.append_assoc,
    List.drop_left' size, List.take_left]

theorem Overwrite.bytes {bs part out : Bytes} {lo hi : Nat}
    (h : Overwrite bs lo hi part out) : bs.take lo ++ part ++ bs.drop hi = out := by
  obtain ⟨pre, old, post, e, size, stop, _, eq⟩ := h
  have endPos : (pre ++ old).length = hi := by rw [List.length_append, size, stop]
  rw [e, List.drop_left' endPos, List.append_assoc pre, List.take_left' size, eq]

theorem Drop.unique (left : Drop v f g) (right : Drop v f j) : g = j := by
  cases left <;> cases right <;> rfl

-- Read the result of a successful primitive once. This projection
-- is used only after establishing Primitive. The relation checks all
-- preconditions, including ownership, widths and slice bounds.
private def result (r : Plan) (f : Frame) : Site → List Data → Option (Data × Frame)
  | .wordSize, [] | .pageSize, [] => some (.num 8, f)
  | .sumSize, [] => some (.num 16, f)
  | .derefMemory, _ => some (.transaction, f)
  | .derefSet, _ => some (.allocated, f)
  | .cloneAllocator, _ => some (.allocator, f)
  | .cloneQueue, _ => some (.queue, f)
  | .txPage, [_, .page p, _] => do
    some (ok (.input p (← store f.mem p)), closed (fetch f.mem p))
  | .lookup, [_, .page p] => some (found (r.request p), f)
  | .txMut, [_, .page q] => do
    some (ok .owner, opened f.mem q (← store f.mem q))
  | .memory, [.input _ bs] => some (.bytes bs, f)
  | .memoryMut, _ => some (.output, f)
  | .number, _ => do some (.page (← f.grant), f)
  | .copySlice, [.output, .bytes src] => some (unitVal, { f with buf := src })
  | .copySlice, [.span i j, .bytes src] =>
    some (unitVal, { f with buf := f.buf.take i ++ src ++ f.buf.drop j })
  | .lockRef, _ => some (.mutex, f)
  | .lock, _ => some (ok .lockGuard, f)
  | .unlockResult, _ => some (.lockGuard, f)
  | .ignoreTracker, _ => some (.ignoreTracker, f)
  | .remove, [_, .page p] =>
    let b := member r f.mem p
    some (flag b, if b then { f with pending := some p } else f)
  | .txFree, [_, .page p, _] =>
    some (unitVal, { f with mem := release f.mem p, pending := none })
  | .listRef, _ => some (.vector, f)
  | .push, [_, .page p] => some (unitVal, { f with mem := enqueue f.mem p })
  | .branch, [v] | .iter, [v] => some (v, f)
  | .unwrapPage, [.tagged _ [p]] => some (p, f)
  | .index, [.bytes bs, .fields [.num i, .num j]] =>
    some (.bytes ((bs.drop i).take (j - i)), f)
  | .index, [.output, .fields [.num i, .num j]] =>
    some (.bytes ((f.buf.drop i).take (j - i)), f)
  | .indexMut, [_, .fields [.num i, .num j]] => some (.span i j, f)
  | .array2, [b] | .array8, [b] => some (ok b, f)
  | .unwrap2, [.tagged _ [b]] | .unwrap8, [.tagged _ [b]] => some (b, f)
  | .read16, [.bytes bs] => some (.num (readNat 2 bs), f)
  | .write128, [.num n] => some (.bytes (little 16 n), f)
  | .encode, [.page p] => some (.bytes p.encode, f)
  | .decode, [.bytes bs] => some (.page (readNumber bs), f)
  | _, _ => none

private theorem Primitive.output (op : Primitive k r fn xs f v g) :
    result r f fn xs = some (v, g) := by
  cases op with
  | getPage read _ | getMut _ read _ =>
    unfold result
    dsimp only [closed]
    rw [read]
    rfl
  | lookup _ h | remove _ h | read16 _ h | decode _ h => rw [← h]; rfl
  | index h | readBack h | write h => rw [← h.bytes]; rfl
  | _ => rfl

theorem Primitive.unique (left : Primitive k r fn xs f v g)
    (right : Primitive k r fn xs f w j) : v = w ∧ g = j :=
  Prod.mk.inj (Option.some.inj (left.output.symm.trans right.output))

theorem Primitive.noBody (prim : Primitive k r fn xs f v g) :
    callee k fn = none := by cases prim <;> rfl

end

-- Invert the first step of a second successful execution. Calls need
-- separate cases for nested executions and iterator advancement.
inductive Call (k : Kind) (r : Plan) (t : Regs) :
    Site → List Data → Frame → Regs → Data → Frame → Prop where
  | prim {fn xs f v g} : Primitive k r fn xs f v g → Call k r t fn xs f t v g
  | enter {fn xs f v a g child} : callee k fn = some child →
      Run k r child v a g 0 (init xs) f →
      Call k r t fn xs f (writeBack t xs a) v g
  | descend {xs f v a m} :
      Run k r Input.helper v a (closed m) 0 (init xs) (closed f.mem) →
      Call k r t .helper xs f (writeBack t xs a) v { f with mem := m }
  | more {f slot i n} : i < n →
      Call k r t .next [.alias slot (range i n)] f
        (set t slot (some (range (i + 1) n))) (present (.num i)) f
  | stop {f slot i n} : n ≤ i →
      Call k r t .next [.alias slot (range i n)] f t absent f

def After (k : Kind) (r : Plan) (b : Instance) (w d : Data) (j : Frame)
    (f : Frame) (t : Regs) : Action → Prop
  | .jump pc => Run k r b w d j pc t f
  | .check _ pc => Run k r b w d j pc t f
  | .choice p x y =>
    (p → Run k r b w d j x t f) ∧ (¬p → Run k r b w d j y t f)
  | .call fn xs dst pc => ∃ s v g, Call k r t fn xs f s v g ∧
      Run k r b w d j pc (set s dst (some v)) g
  | .drop x pc => ∃ g, Drop x f g ∧ Run k r b w d j pc t g
  | .done v a => v = w ∧ a = d ∧ f = j

variable {k : Kind} {r : Plan} {b : Instance} {v a w d : Data}
    {f g j : Frame} {fn : Site} {xs : List Data} {s t : Regs} {pc : Nat}

theorem Run.after {action : Action} (run : Run k r b w d j pc s f)
    (e : step b pc s f.buf = some (t, action)) : After k r b w d j f t action := by
  cases run with
  | jump eq next | check eq _ next =>
    cases eq.symm.trans e
    exact next
  | yes eq ok next =>
    cases eq.symm.trans e
    exact ⟨fun _ => next, fun no => False.elim (no ok)⟩
  | no eq no next =>
    cases eq.symm.trans e
    exact ⟨fun ok => False.elim (no ok), fun _ => next⟩
  | call eq prim next =>
    cases eq.symm.trans e
    exact ⟨_, _, _, .prim prim, next⟩
  | enter eq site _ _ child next =>
    cases eq.symm.trans e
    exact ⟨_, _, _, .enter site child, next⟩
  | descend eq _ _ child next =>
    cases eq.symm.trans e
    exact ⟨_, _, _, .descend child, next⟩
  | more eq lt _ next =>
    cases eq.symm.trans e
    exact ⟨_, _, _, .more lt, next⟩
  | stop eq le next =>
    cases eq.symm.trans e
    exact ⟨_, _, _, .stop le, next⟩
  | drop eq drop next =>
    cases eq.symm.trans e
    exact ⟨_, drop, next⟩
  | done eq =>
    cases eq.symm.trans e
    exact ⟨rfl, rfl, rfl⟩

theorem Run.unique (left : Run k r b v a g pc s f)
    (right : Run k r b w d j pc s f) : v = w ∧ a = d ∧ g = j := by
  induction left generalizing w d j with
  | jump e _ ih | check e _ _ ih => exact ih (right.after e)
  | yes e ok _ ih => exact ih ((right.after e).1 ok)
  | no e no _ ih => exact ih ((right.after e).2 no)
  | call e prim _ ih =>
    obtain ⟨_, _, _, call, rest⟩ := right.after e
    cases call with
    | prim other =>
      obtain ⟨rfl, rfl⟩ := prim.unique other
      exact ih rest
    | enter site _ => nomatch prim.noBody.symm.trans site
    | descend _ | more _ | stop _ => cases prim
  | enter e site _ _ child _ sub ih =>
    obtain ⟨_, _, _, call, rest⟩ := right.after e
    cases call with
    | prim other => nomatch other.noBody.symm.trans site
    | enter target other =>
      cases site.symm.trans target
      obtain ⟨rfl, rfl, rfl⟩ := sub other
      exact ih rest
    | descend _ | more _ | stop _ => cases site
  | descend e _ _ child _ sub ih =>
    obtain ⟨_, _, _, call, rest⟩ := right.after e
    cases call with
    | prim other => cases other
    | enter site _ => cases site
    | descend other =>
      obtain ⟨rfl, rfl, mem⟩ := sub other
      cases mem
      exact ih rest
  | more e lt _ _ ih =>
    obtain ⟨_, _, _, call, rest⟩ := right.after e
    cases call with
    | prim other => cases other
    | enter site _ => cases site
    | more _ => exact ih rest
    | stop le => exact False.elim (Nat.not_le_of_lt lt le)
  | stop e le _ ih =>
    obtain ⟨_, _, _, call, rest⟩ := right.after e
    cases call with
    | prim other => cases other
    | enter site _ => cases site
    | more lt => exact False.elim (Nat.not_le_of_lt lt le)
    | stop _ => exact ih rest
  | drop e drop _ ih =>
    obtain ⟨_, other, rest⟩ := right.after e
    cases drop.unique other
    exact ih rest
  | done e => exact right.after e

theorem Executes.exactRun {m out : Memory}
    (run : Executes k r b xs m v a out) : ExactRun k r b xs m v a out := by
  refine ⟨run, ?_⟩
  intro _ _ _ other
  obtain ⟨ret, recv, mem⟩ := run.2.unique other.2
  exact ⟨ret, recv, congrArg Frame.mem mem⟩

end Reloc
