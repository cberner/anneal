-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishHeadsClient
import DirectoryHeadsProof

namespace MVCC.PublishHeads
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

variable {f : File} {x y z : State} {w : Draft Rows} {j : Work} {b : Flush}

theorem finished (h : Head f x) (stays : Survivors (api f) x y)
    (idle : y.db.writer = none) (current : OrderedTrees.Directory f y.store y.current.user.root) :
    Head f y := by
  refine ⟨current, ?_, ?_⟩
  · intro v live
    have kept := stays v live
    exact keep (h.held v kept.1) kept.2.1
  · intro u active
    cases idle.symm.trans active

theorem published (h : Head f x) (live : x.active w) {pass failed}
    (commit : Installed (api f) x w pass b failed y) : Head f y := by
  apply finished h commit.2.1
  · rw [commit.2.2.1]; rfl
  · rw [commit.2.2.2.1]
    exact keep (h.draft w live) commit.flushed.2

theorem abandoned {d e} (ok : Valid (api f) x) (h : Head f x)
    (stop : Abandoned (api f) x e d) (w : Draft Rows) (processed : List Nat)
    (same : Writers.evolve x.db.header w e = x.db.header) :
    Head f (discardAfter x w e d processed) := by
  have stays := (settled stop (PublicMap.laws f) ok w processed same).2
  apply finished h stays rfl
  have current : (discardAfter x w e d processed).current = x.current :=
    congrArg MVCC.latest same
  rw [current]
  exact keep h.current (stop.keep _ (.inl rfl) (.inl rfl) ok.current.backed.image).2.1

theorem cancelled (ok : Valid (api f) x) (h : Head f x)
    (ops : Actions (api f).config none x.work j) (w : Draft Rows)
    (cause : Writers.Cause) (how : Writers.Rollback) :
    Head f (discard x w (.cancel cause how) (rollback j how)) := by
  have good := (ops.effect ok.sound).1
  have undoAll := good.roll good.accurate.1 (fun _ mem => mem)
  apply abandoned ok h _ w [] rfl
  cases how with
  | clean | growthError => exact unchanged ok (ops.trans undoAll.1) _
  | ioError => exact unchanged ok ops _

theorem stopped (ok : Valid (api f) x) (h : Head f x)
    {purge xs} (ops : Driver.PartialWork (api f) x purge j xs) :
    Head f (Driver.interrupted x j) := by
  obtain ⟨_, run⟩ := ops
  exact abandoned ok h (Isolation.interrupted ok run .deferred) _ _ rfl

theorem afterScan (ok : Valid (api f) x) (h : Head f x) (free : Writers.continuable x.db)
    {purge ids xs job} (next : Driver.Continue (api f) x purge ids xs job y) : Head f y := by
  cases next with
  | idle => exact h
  | error _ ops => exact stopped ok h ops
  | save second pin _ ready =>
    have fresh := (ok.continueWriter free).1.1
    exact published h.begin rfl (ready.installed fresh (PublicMap.laws f)
      (fresh.writer _ rfl) pin.failed)

theorem post (h : Head f x) (ok : Valid (api f) x) (active : x.active w)
    {sweep} (primary : Installed (api f) x w (.normal .immediate) b false y)
    (room : fits (fresh y.db))
    (run : Driver.Post (api f) y x.tracker.saves.horizon sweep z) : Head f z := by
  have current := published h active primary
  have free : Writers.continuable y.db := by
    refine ⟨?_, ?_, room⟩
    · rw [primary.2.2.1]; rfl
    · rw [primary.2.2.1]
      change (x.db.invalid || false) = false
      rw [(ok.writer w active).issued.2.2.2.2]
      rfl
  cases run with
  | failed _ _ ops => exact stopped primary.1 current ops
  | scanned _ next => exact afterScan primary.1 current free next

theorem law : Law := by
  intro f x ok h
  have laws := PublicMap.laws f
  refine ⟨fun w j m ops => abandoned ok h (unchanged ok ops (.before m)) w [] rfl, ?_, ?_⟩
  · intro w r y op
    cases op with
    | @stop draft j _ live ops =>
      cases r with
      | mk cause io resize =>
        cases io with
        | false => exact cancelled ok h ops draft cause _
        | true =>
          cases cause with
          | implicitDrop =>
            exact abandoned ok h (unchanged ok ops .storageDrop) draft [] rfl
          | explicitAbort | poisoned => exact cancelled ok h ops draft _ .ioError
  · intro w offered quick req y active call
    cases call with
    | record _ _ ops =>
      exact abandoned ok h (Isolation.interrupted ok ops .immediate) w [] rfl
    | preparation b _ early _ _ _ ops =>
      exact abandoned ok h (Isolation.interrupted ok ops early.mode) w b.processed rfl
    | disk b _ ready _ =>
      exact abandoned ok h (Isolation.interrupted ok ready.ops .immediate)
        (b.close w) b.processed rfl
    | barrier b _ _ ready _ =>
      exact abandoned ok h (Isolation.interrupted ok ready.ops .deferred)
        (b.close w) b.processed rfl
    | lookup b _ _ ready _ =>
      exact published h active (ready.installed ok laws (ok.writer _ active) true)
    | register b _ pin _ ready _ =>
      have done : Publication (api f) x w (.normal .deferred) b pin.failed _ := .done ready
      exact published h active (done.installed laws ok active)
    | durable b _ ready _ room next =>
      have done : Publication (api f) x w (.normal .immediate) b false _ := .done ready
      exact post h ok active (done.installed laws ok active) room next

end MVCC.PublishHeads
