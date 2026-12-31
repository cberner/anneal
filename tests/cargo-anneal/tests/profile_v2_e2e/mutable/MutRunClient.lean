-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import MutNormalize

namespace MutCursor.RunClient
open Spec

def origin : Image := ⟨fun _ => none, 0, none⟩
def stage (d : Side) (xs : List Entry) := afterRefusal origin vacantHome (descending d) xs
def front (d : Side) (xs : List Entry) := if descending d then [] else xs
def back (d : Side) (xs : List Entry) := if descending d then xs else []
def extend (d : Side) (xs : List Entry) (e : Entry) := extendRun (descending d) xs e

variable {d : Side} {xs : List Entry} {a : Profile}
  {e : Entry} {s : State} {z : Storage a} {l r : List Entry}

private theorem noReverse {h : Home} {old ys}
    (eq : stage d xs = h.cursor origin old ys) (diff : descending d ≠ old) : False := by
  have same := congrArg State.run eq
  cases xs with
  | nil => cases same
  | cons => cases d <;> cases old <;> first | exact diff rfl | cases same

private theorem noStartError {u first why t log image}
    (read : z.access.allow = reliable) (eq : stage d xs = s)
    (step : Settled z origin l r s u first)
    (bad : StartFault z origin (descending d) u l r why t log image) :
    False := by
  cases step with
  | seek => cases xs <;> cases congrArg State.pending eq
  | stay =>
    cases bad with
    | read _ fail => rw [read] at fail; exact fail.unreliable
    | flush diff => exact noReverse eq diff

theorem vacant {h} (anchor : Anchored a origin h) : h = vacantHome := by
  have leaf := anchor.leaf
  unfold Local at leaf
  cases eq : h.focus with
  | some _ => rw [eq] at leaf; cases leaf.1
  | none => rw [eq] at leaf; exact leaf.2

private theorem same {j h ys first log refused}
    (offer : Offer z origin (stage d xs) (front d xs) (back d xs)
      (descending d) e j h ys first log refused) :
    j = origin ∧ h = vacantHome ∧ ys = xs := by
  have image : j = origin := by
    obtain ⟨u, step, start⟩ := offer.prepared
    generalize before : front d xs = l at start
    generalize after : back d xs = r at start
    cases start with
    | keep => rfl
    | fresh source =>
      cases source with
      | idle => rfl
      | reverse diff =>
        generalize eq : stage d xs = s at step
        cases step with
        | stay => exact False.elim (noReverse eq diff)
  subst j
  have home := vacant offer.window.anchored
  subst h
  cases d with
  | left => exact ⟨rfl, rfl, offer.before⟩
  | right => exact ⟨rfl, rfl, (List.append_nil ys).symm.trans offer.after⟩

-- Both examples start from an empty tree and keep one direction.
-- With reliable reads of the opening gap, storage can fail only
-- during a flush at the byte limit.
theorem push (laws : Law) (z : Storage a) (read : z.access.allow = reliable)
    (ready : Ready a origin (stage d xs) (front d xs) (back d xs))
    (typed : Typed a e) (valid : limits e = none)
    (order : FitsAt a.cfg (front d xs) (back d xs) e.1) :
    let req := Request.insert d e
    let ys := extend d xs e
    (size ys < threshold ∧ ∃ y, Call z origin (stage d xs) (front d xs) (back d xs)
      req origin (stage d ys) (front d ys) (back d ys) y ∧ y.out = accepted ∧
      y.edit = .put e) ∨
    (threshold ≤ size ys ∧
      ((∃ j pos log, Resumed z z.eager origin vacantHome (descending d) ys j pos log) ∨
       ∃ why post log tail image,
         Interrupted z z.eager origin vacantHome (descending d) ys why post tail image ∧
         Failure z origin (stage d xs) (front d xs) (back d xs) req why post log
           (afterFlush (some e) image) ∧
         Public (insert d) (stage d xs) (insertArgs e) why.insert post true log ∧
         Blocked post)) := by
  rcases laws.progress _ _ _ _ _ ready (.insert d e) typed z with done | stop
  · obtain ⟨j, t, l, r, y, call⟩ := done
    obtain ⟨put, effect, out⟩ := call.answer
    have success := effect.1.mpr ⟨valid, order⟩
    have edit : y.edit = .put e := out.elim And.right (fun bad => False.elim (bad.1 success))
    generalize data : y.out = result at put
    generalize trace : y.log = events at put
    cases put with
    | large why => rw [valid] at why; cases why
    | refused => rw [data] at success; cases success
    | added offer _ stored =>
      obtain ⟨rfl, rfl, eq⟩ := same offer
      cases eq.symm
      cases stored with
      | sent full done =>
        refine .inr ⟨?_, .inl ⟨_, _, _, done⟩⟩
        cases d <;> exact full
      | kept small =>
        cases d <;> cases xs <;> exact .inl ⟨small, y, call, success, edit⟩
  · obtain ⟨why, post, log, recovery, failed, ran, blocked⟩ := stop
    have bad : InsertFault z origin (stage d xs) (front d xs) (back d xs)
        (descending d) e why post log recovery := failed
    cases bad with
    | seek _ fail =>
      obtain ⟨_, _, read⟩ := fail
      cases read
    | start _ step err => exact False.elim (noStartError read rfl step err)
    | flush offer _ full interrupted =>
      obtain ⟨rfl, rfl, eq⟩ := same offer
      cases eq.symm
      refine .inr ⟨?_, .inr ⟨_, _, _, _, _, interrupted, failed, ran, (blocked z).1⟩⟩
      cases d <;> exact full

end MutCursor.RunClient
