-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutAdd
import MutMap

namespace MutCursor
open Spec
open Scan (Data ok absent flag)

variable {a : Profile} {i j k : Image} {h : Home} {xs : List Entry}
  {z : Storage a} {s t : State} {out pos run : Data} {log first tail : List Event}
  {l r u v : List Entry} {d : Side} {e : Entry} {why : Error}

theorem Put.success (put : Put z i s l r (descending d) e k t u v out log)
    (ready : Ready a i s l r)
    (ran : Public (insert d) s (insertArgs e) out t false log) :
    Inserts z i s l r d e :=
  .inl ⟨_, _, _, _, _, _, put, put.ready ready, put.map, ran⟩

theorem InsertFault.failure {recovery}
    (fail : InsertFault z i s l r (descending d) e why t log recovery)
    (ran : Public (insert d) s (insertArgs e) why.insert t true log) :
    Inserts z i s l r d e := .inr ⟨_, _, _, _, fail, ran⟩

theorem accepted_key (ready : Ready a i s l r)
    (offer : Offer z i s l r (descending d) e j h xs first log false)
    (added : Added a j h (descending d) xs e)
    (seek : Inner .settle s [] accepted ⟨i.root, pos, run, absent, false⟩ first)
    (ensure : Body .ensureRun ⟨i.root, pos, run, absent, false⟩ [direction (descending d)]
      accepted (h.cursor j (descending d) xs) log) :
    Inserts z i s l r d e := by
  let ys := extendRun (descending d) xs e
  by_cases full : threshold ≤ size (h.live (descending d) ys).buffer
  · cases dispatch_flush added.2.2.1 z z.eager with
    | inl done =>
      obtain ⟨_, _, _, sent, flush⟩ := done
      have body := pushed_body (e := e) ensure offer.window.increment (.flush full .done flush)
      have ran := add_success (d := d) (b := true) offer.fits seek body rfl rfl
      exact Put.success (.added offer added (.sent full sent)) ready ran
    | inr error =>
      obtain ⟨_, _, _, _, stopped, flush⟩ := error
      have body := pushed_body (e := e) ensure offer.window.increment
        (.flush full (.error _) flush)
      have ran := add_failure (d := d) offer.fits seek body rfl stopped.clear
      exact InsertFault.failure (.flush offer added full stopped) ran
  · have small := Nat.lt_of_not_le full
    have body := pushed_body (e := e) ensure offer.window.increment (.keep small)
    have ran := add_success (d := d) (b := true) offer.fits seek body rfl rfl
    exact Put.success (.added offer added (.kept small)) ready ran

theorem ready_key (ready : Ready a i s l r) (typed : Typed a e) (fits : limits e = none)
    (settle : Settled z i l r s ⟨i.root, pos, run, absent, false⟩ first)
    (start : Start z i (descending d) ⟨i.root, pos, run, absent, false⟩ l r j h xs log)
    (w : Window a j h (descending d) xs)
    (ensure : Body .ensureRun ⟨i.root, pos, run, absent, false⟩ [direction (descending d)]
      accepted (h.cursor j (descending d) xs) log) :
    Inserts z i s l r d e := by
  obtain ⟨b, check, effect⟩ := w.decideKey typed
  have offer : Offer z i s l r (descending d) e j h xs first log b :=
    ⟨fits, ⟨_, settle, start⟩, w, start.same.1, start.same.2, check⟩
  cases b with
  | false => exact accepted_key ready offer (effect rfl) settle.ran ensure
  | true =>
    have clear : (afterRefusal j h (descending d) xs).pending = absent := by cases xs <;> rfl
    have ran := add_success (d := d) (b := false) fits settle.ran (refused ensure e) rfl clear
    exact Put.success (.refused offer) ready ran

theorem inserting : Inserting := by
  intro a i s l r ready d e typed z
  cases fits : limits e with
  | some why =>
    exact Put.success (.large fits) ready ((insertEntry d s e).1 why fits)
  | none =>
    cases ready.settle z with
    | inr error =>
      obtain ⟨log, failure⟩ := error
      have ran := ((insertEntry d s e).2 fits _ log).2 _ (add_denied d e failure.ran)
      exact InsertFault.failure (.seek fits failure) ran
    | inl ok =>
      obtain ⟨u, first, settled, current, clear⟩ := ok
      obtain ⟨pos, run, rfl⟩ := current.state clear
      cases current.start clear z (descending d) with
      | inl started =>
        obtain ⟨_, _, _, _, start, w, ensure⟩ := started
        exact ready_key ready typed fits settled start w ensure
      | inr error =>
        obtain ⟨_, _, _, _, stopped, fail⟩ := error
        have ran := add_failure (d := d) fits settled.ran (ensure_error fail e) rfl stopped.clear
        exact InsertFault.failure (.start fits settled stopped) ran

end MutCursor
