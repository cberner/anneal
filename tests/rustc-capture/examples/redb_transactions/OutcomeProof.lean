-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Outcome
import PostProof
import CancellationProof

namespace MVCC.Outcome
open ReturnCode Writers

variable {M : Type} (h : Header M) (v : Version M) (w : Draft M)

theorem barrier (io : Bool) :
    localIO h v io = some (if io then h else publish h v .deferred, io) := by
  unfold localIO memory
  have effects := Publication.effects M h v
  cases io with
  | false => simp only [Slots.bit, Bool.false_eq_true, ite_false, effects.1]; rfl
  | true => simp only [Slots.bit, ite_true, effects.2.1]; rfl

theorem rejected (e : Publication.Error) (two : Bool) :
    memory h v (Publication.failedEvents e two) = some (h, true) := by
  unfold memory
  rw [(Publication.effects M h v).2.2.1 e two, (Publication.errors e two).2]
  rfl

theorem activated (cfg : Policy) (two : Bool) :
    memory h v (Publication.durableEvents cfg.shrink two cfg.shrunk) =
      some (publish h v .immediate, false) := by
  unfold memory
  rw [(Publication.effects M h v).2.2.2 cfg.shrink two cfg.shrunk cfg.valid,
    (Publication.immediate.2 cfg.shrink two cfg.shrunk cfg.valid).2]
  rfl

theorem selected (b : Bool) (p : Nat) (ps : List Nat) (a : After) :
    swept b p ps a = some a.report :=
  ((postLaw.2.2.2 b).2.2.2.2 p ps a).2

theorem saved (b : Bool) (p : Nat) (ps : List Nat) (s : Root) (io stored : Bool) (pin : Pin) :
    save h v b p ps s io stored pin =
      if io then some ⟨h, none, some true⟩ else
        some ⟨publish h (extra v s) .deferred, some s, some pin.failed⟩ := by
  unfold save
  rw [barrier, postLaw.1 pin stored]
  cases io <;> simp only [Option.bind_some, Option.map_some, Bool.false_eq_true,
    ite_true, ite_false, selected] <;> rfl

def postResult : Sweep → Post M
  | .off => ⟨h, none, none⟩
  | .empty _ => ⟨h, none, some false⟩
  | .freed _ _ _ (.save s false _ pin) =>
    ⟨publish h (extra v s) .deferred, some s, some pin.failed⟩
  | _ => ⟨h, none, some true⟩

theorem secondary (s : Sweep) : epilogue h v s = some (postResult h v s) := by
  cases s with
  | off => rfl
  | extract b =>
    rw [epilogue, (postLaw.2.2.2 b).2.1]
    rfl
  | empty b =>
    rw [epilogue, (postLaw.2.2.2 b).2.2.2.1]
    rfl
  | freed b p ps job =>
    cases job with
    | save system io stored pin => rw [epilogue, saved]; cases io <;> rfl
    | _ => rw [epilogue, selected]; rfl

def deferredResult (h : Header M) (v : Version M) : Deferred → Returned M
  | .io => ⟨h, false, none, true⟩
  | .lookup => ⟨publish h v .deferred, true, none, true⟩
  | .register pin => ⟨publish h v .deferred, true, none, pin.failed⟩

theorem fromBarrier (stored : Stored) (result : Deferred) :
    deferred h v stored result = some (deferredResult h v result) := by
  have seen := fun l => (laterLaw.2.2 stored.data l).2
  unfold deferred
  simp only [barrier]
  cases result with
  | register pin =>
    simp only [postLaw.2.1, Option.bind_some, postLaw.1 pin, deferredResult, Option.map_some]
    cases pin.failed <;>
      simp only [Option.bind_some, Option.map_some, Bool.false_eq_true,
        ite_true, ite_false, seen] <;> rfl
  | _ =>
    simp only [Option.bind_some, Option.map_some, Bool.false_eq_true,
      ite_true, ite_false, seen] <;> rfl

theorem fromDisk (r : Repair) (e : Publication.Error) :
    durable h v r (Publication.failedEvents e r.quick) .off =
      some ⟨h, false, none, true⟩ := by
  unfold durable
  rw [rejected]
  simp only [Option.bind_some, ite_true, (directLaw.2.2 r).2.2.1]
  rfl

def writeResult (sweep : Sweep) : Returned M :=
  let x := postResult (publish h v .immediate) v sweep
  ⟨x.header, true, x.reserved, x.response.getD false⟩

theorem fromWrite (r : Repair) (cfg : Policy) (s : Sweep) :
    durable h v r (Publication.durableEvents cfg.shrink (r.quick || cfg.two)
      cfg.shrunk) s = some (writeResult h v s) := by
  unfold durable
  rw [activated]
  simp only [Option.bind_some, Bool.false_eq_true, ite_false, secondary,
    (directLaw.2.2 r).2.2.2, Option.map_some, observe]
  cases s with
  | freed b p ps job =>
    cases job with
    | save _ io _ _ => cases io <;> rfl
    | _ => rfl
  | _ => rfl

theorem composed (r : Repair) (restore : Bool) (req : Request)
    (enabled : req.possible r = true) :
    (invoke h w.version r req).bind (forward req req.mode r.quick restore) =
      some (effect h w req.expected) := by
  have paths := answerLaw.2 r.quick restore
  have pass := paths.2.2
  cases req with
  | directory mode =>
    change ((CommitCode.selectCalls [Slots.bit r.quick, 0, Slots.bit restore, 1]).bind
      answer).map (decode mode ⟨h, false, none, true⟩) = _
    rw [paths.1]
    rfl
  | record =>
    change ((CommitCode.selectCalls
      [Slots.bit r.quick, 0, Slots.bit restore, 0, 1, 1, 1, 1]).bind
      answer).map (decode .immediate ⟨h, false, none, true⟩) = _
    rw [paths.2.1]
    rfl
  | preparation e =>
    rw [invoke, (early e r enabled).1, Option.map_some, Option.bind_some]
    unfold forward
    simp only [pass]
    rfl
  | barrier stored result =>
    rw [invoke, fromBarrier, Option.bind_some]
    unfold forward
    simp only [pass]
    cases result <;> rfl
  | disk e =>
    rw [invoke, fromDisk, Option.bind_some]
    unfold forward
    simp only [pass]
    rfl
  | write cfg sweep =>
    rw [invoke, fromWrite, Option.bind_some]
    unfold forward
    simp only [pass]
    cases sweep with
    | freed b p ps job =>
      cases job with
      | save _ io _ _ => cases io <;> rfl
      | _ => rfl
    | _ => rfl

theorem law : Law := by
  intro M db w quick restore changed req r
  have set := CommitCode.dispatch.2.1 changed req.mode
  constructor
  · intro enabled
    have configured : CommitCode.configured changed req.mode = some req.mode := by
      rw [set]
      cases m : req.mode with
      | immediate => rfl
      | deferred => rw [enabled.2 m]; rfl
    rw [run, ite_eq_left enabled.1, configured, Option.bind_some]
    exact ⟨composed _ _ _ _ _ enabled.1, transition _ _ _⟩
  · intro refused
    rw [run, set]
    cases valid : req.possible r with
    | false => rfl
    | true =>
      cases m : req.mode with
      | immediate =>
        exact False.elim (refused ⟨valid, fun h => by rw [m] at h; cases h⟩)
      | deferred =>
        cases b : changed with
        | false => exact False.elim (refused ⟨valid, fun _ => b⟩)
        | true => rfl

-- Witness each class of the service model. Lookup and registration
-- failures after a local barrier are conservative cases. A local
-- nonpoisoning lock need never produce those errors at this pin.
def basic : Policy := ⟨none, false, false, fun h => by cases h⟩

theorem witness (e : End) (changed : Bool) (ok : Permitted changed e)
    (commit : Commit e) : ∃ req, Enabled .off changed req ∧ req.expected = e := by
  cases e with
  | before mode =>
    refine ⟨.directory mode, ⟨rfl, ?_⟩, rfl⟩
    intro eq
    change mode = .deferred at eq
    subst mode
    exact ok.2
  | installed mode failed =>
    cases mode with
    | immediate =>
      cases failed
      · exact ⟨.write basic .off, ⟨rfl, fun h => by cases h⟩, rfl⟩
      · exact ⟨.write basic (.extract false), ⟨rfl, fun h => by cases h⟩, rfl⟩
    | deferred =>
      cases failed
      · exact ⟨.barrier ⟨false, false⟩ (.register .done), ⟨rfl, fun _ => ok.2⟩, rfl⟩
      · exact ⟨.barrier ⟨false, false⟩ .lookup, ⟨rfl, fun _ => ok.2⟩, rfl⟩
  | epilogue s failed =>
    cases failed
    · exact ⟨.write basic (.freed false 0 [] (.save s false false .done)),
        ⟨rfl, fun h => by cases h⟩, rfl⟩
    · exact ⟨.write basic (.freed false 0 [] (.save s false false .add)),
        ⟨rfl, fun h => by cases h⟩, rfl⟩
  | _ => cases commit

theorem realized (db : Database M) (e : End) (changed : Bool)
    (ok : Permitted changed e) : Realized db (finish db w e) w e changed := by
  refine ⟨ok, ?_, ?_, ?_⟩
  · intro cancel
    apply Cancellation.witness db w e ok.1
    cases e with
    | cancel why how => exact .inl ⟨why, how, rfl⟩
    | storageDrop => exact .inr rfl
    | panicDrop => exact False.elim ok.1
    | _ => exact False.elim (cancel True.intro)
  · intro commit
    let ⟨req, enabled, eq⟩ := witness e changed ok commit
    exact ⟨false, req, enabled, eq⟩
  · intro quick restore req enabled eq
    subst e
    exact ⟨_, ((law M db w quick restore changed req).1 enabled).1, rfl, rfl⟩

end MVCC.Outcome
