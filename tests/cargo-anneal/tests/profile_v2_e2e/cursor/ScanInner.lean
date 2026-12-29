-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanBounds
import ScanDriver
import ScanRemaining

namespace Scan
open Spec

variable {w : World} {d : Side} {input u v : Data} {s : Slots}
variable {past mid now done : List Page} {p q : Page}
variable {a b : Endpoint Bytes} {h : Nat} {source : Option View}
variable {x y : Focus} {xs rest : List Entry} {e : Entry} {g : Guard}

structure Prepared (w : World) (d : Side) (input : Data)
    (past : List Page) (v : Data) (mid : List Page) : Prop where
  healthy : Healthy input
  call : Trace w .prepare [.mutable input, side d] (.live past) (.live mid) (ok (.bits 1)) [v]

-- Successful prepare and remaining calls. Both may have updated the
-- cursor state and resolver history.
structure Checked (w : World) (d : Side) (input : Data)
    (past : List Page) (v : Data) (now : List Page) : Prop where
  healthy : Healthy input
  calls : ∃ u mid, Prepared w d input past u mid ∧
    Trace w .remaining [.mutable u] (.live mid) (.live now) (ok (.bits 1)) [v]

theorem prepare_error (usable : Healthy input) (failed : w.allow done p = false)
    (proof : Trace w .prepare [.mutable input, side d] (.live past)
      (.failed done p) (err (.failure p)) [s.value false]) :
    Progress w h source a b d past input xs :=
  report_error (s := s) usable failed (.call proof rfl (.done rfl))

theorem remaining_error (pre : Prepared w d input past u mid)
    (failed : w.allow done p = false)
    (proof : Trace w .remaining [.mutable u] (.live mid)
      (.failed done p) (err (.failure p)) [s.value false]) :
    Progress w h source a b d past input xs :=
  report_error (s := s) pre.healthy failed
    (.call pre.call rfl (.call proof rfl (.done rfl)))

theorem met (pre : Prepared w d input past u mid)
    (proof : Trace w .remaining [.mutable u] (.live mid) (.live done) (ok (.bits 0))
      [opened p a b (.active x) (.active y)]) :
    Progress w h source a b d past input [] :=
  report_done (lo := a) (hi := b) (done := done) pre.healthy rfl
    (.call pre.call rfl (.call proof rfl
      (.call (close (present (.number p)) (bound a) (bound b)
        (active (cursor p x)) (active (cursor p y))) rfl (.done rfl))))

-- Thread an invocation of Cursor::next or Cursor::prev back through
-- active_cursor_mut. The opposite slot is the original one in either case.
theorem advance (d : Side) (a b : Endpoint Bytes) (other value : Data)
    (result : CursorResult w (direction d) p x [] past value y) :
    Response w .advance (state d p a b (active (cursor p x)) other)
      [side d] past value (state d p a b (active (cursor p y)) other) := by
  let root := present (.number p)
  cases result with
  | inl success =>
    let ⟨done, proof⟩ := success
    left
    refine ⟨done, ?_⟩
    cases d with
    | front =>
      exact .call (cursor_mut_front root (bound a) (bound b) (cursor p x) other)
        rfl (.call proof rfl (.done rfl))
    | back =>
      exact .call (cursor_mut_back root (bound a) (bound b) other (cursor p x))
        rfl (.call proof rfl (.done rfl))
  | inr failed =>
    let ⟨done, q, path, no, proof⟩ := failed
    let bad := active (cursorValue p path (present (leafValue x.tip)) true)
    right
    cases d with
    | front =>
      exact ⟨done, q, ⟨root, bound a, bound b, bad, other⟩, no,
        .call (cursor_mut_front root (bound a) (bound b) (cursor p x) other)
          rfl (.call proof rfl (.done rfl))⟩
    | back =>
      exact ⟨done, q, ⟨root, bound a, bound b, other, bad⟩, no,
        .call (cursor_mut_back root (bound a) (bound b) other (cursor p x))
          rfl (.call proof rfl (.done rfl))⟩

theorem advance_error (pre : Checked w d input past v now)
    (failed : w.allow done q = false)
    (proof : Trace w .advance [.mutable v, side d] (.live now)
      (.failed done q) (err (.failure q)) [s.value false]) :
    Progress w h source a b d past input xs := by
  let ⟨_, _, ready, check⟩ := pre.calls
  exact report_error (s := s) pre.healthy failed
    (.call ready.call rfl (.call check rfl (.call proof rfl (.done rfl))))

theorem no_guard {left right : Data} (pre : Checked w d input past v now)
    (proof : Trace w .advance [.mutable v, side d] (.live now)
      (.live done) (ok absent)
      [range (present (.number p)) (bound a) (bound b) left right false]) :
    Progress w h source a b d past input [] := by
  let ⟨_, _, ready, check⟩ := pre.calls
  exact report_done (lo := a) (hi := b) (done := done) pre.healthy rfl
    (.call ready.call rfl (.call check rfl (.call proof rfl
      (.call (close (present (.number p)) (bound a) (bound b) left right)
        rfl (.done rfl)))))

def inBounds (cmp : Compare) (a b : Endpoint Bytes) (e : Entry) : Side → Bool
  | .front => earlier cmp e (upper b)
  | .back => !earlier cmp e (lower a)

private theorem within (d : Side) (p : Page) (a b : Endpoint Bytes) (own : Data)
    (backed : Backed w g e) (log : History) :
    Trace w .within [.shared (state d p a b own pending), .shared g.data, side d]
      log log (flag (inBounds w.cmp a b e d)) [] := by
  cases d with
  | front => exact within_front _ _ _ _ _ backed
  | back => exact within_back _ _ _ _ _ backed

private theorem other (d : Side) (p : Page) (a b : Endpoint Bytes)
    (own oppositeSide : Data) (log : History) :
    Trace w .opposite [.shared (state d p a b own oppositeSide), side d]
      log log (.shared oppositeSide) [] := by
  cases d <;> exact opposite _ _ _ _ _ _

private theorem endRange (d : Side) (p : Page) (a b : Endpoint Bytes)
    (own oppositeSide : Data) (log : History) :
    Trace w .close [.mutable (state d p a b own oppositeSide)]
      log log unit [closed (bound a) (bound b)] :=
  close _ _ _ _ _

theorem outside {own : Data} (pre : Checked w d input past v now)
    (backed : Backed w g e)
    (proof : Trace w .advance [.mutable v, side d] (.live now)
      (.live done) (ok (present g.data)) [state d p a b own pending])
    (miss : inBounds w.cmp a b e d = false) :
    Progress w h source a b d past input [] := by
  let ⟨_, _, ready, check⟩ := pre.calls
  have test := within (w := w) d p a b own backed (.live done)
  rw [miss] at test
  refine report_done (lo := a) (hi := b) (done := done) pre.healthy rfl
    (.call ready.call rfl (.call check rfl (.call proof rfl ?_)))
  exact .call (other d p a b own pending _) rfl (.call read_pending rfl
    (.call test rfl (.call (endRange d p a b own pending _) rfl (.done rfl))))

def Admitted (cmp : Compare) (a b : Endpoint Bytes) (e : Entry) (d : Side) :
    End → Prop
  | .pending => inBounds cmp a b e d = true
  | .active _ => True

theorem yielded {own : Data} {oppositeSide : End} (pre : Checked w d input past v now)
    (backed : Backed w g e)
    (proof : Trace w .advance [.mutable v, side d] (.live now)
      (.live done) (ok (present g.data)) [state d p a b own (slot p oppositeSide)])
    (pop : Consume d xs e rest)
    (rem : Remaining w h a b source rest (state d p a b own (slot p oppositeSide)))
    (inside : Admitted w.cmp a b e d oppositeSide) :
    Progress w h source a b d past input xs := by
  let ⟨_, _, ready, check⟩ := pre.calls
  refine report_item (done := done) pre.healthy pop backed rem
    (.call ready.call rfl (.call check rfl (.call proof rfl ?_)))
  cases oppositeSide with
  | pending =>
    have test := within (w := w) d p a b own backed (.live done)
    change inBounds w.cmp a b e d = true at inside
    rw [inside] at test
    exact .call (other d p a b own pending _) rfl (.call read_pending rfl
      (.call test rfl (.done rfl)))
  | active x =>
    exact .call (other d p a b own (active (cursor p x)) _) rfl
      (.call (not_pending (cursor p x)) rfl (.done rfl))

end Scan
