-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterNativeClient
import WriterCallsProof
import WriterMemoryProof
import WriterPinsProof
import WriterCloseProof
import OutcomeProof
import ReaderOpenProof

namespace MVCC.WriterNative
open Outcome Writers WriterMemory

variable {M : Type} (db : Database M) (w : Draft M)

theorem disk (h : Header M) (cfg : Policy) (quick : Bool) (sweep : Sweep) :
    drive h w.version quick (.write cfg sweep) =
      some ⟨evolve h w (Request.write cfg sweep).expected,
        marks (Request.write cfg sweep).expected⟩ := by
  change (primary h w.version cfg quick).bind (again w.version sweep) = _
  rw [((WriterMemory.law M h w.version).2.2.2 cfg quick).2]
  change again w.version sweep ⟨publish h w.version .immediate, [.immediate], false⟩ = _
  cases sweep with
  | freed _ _ _ job =>
    cases job with
    | save system io _ _ =>
      have bar := WriterMemory.law M (publish h w.version .immediate)
        (extra w.version system)
      dsimp only [again, Bool.false_eq_true, ite_false]
      cases io with
      | true => rw [bar.2.1]; rfl
      | false => rw [bar.1]; rfl
    | _ => rfl
  | _ => rfl

theorem visible (h : Header M) (quick : Bool) (req : Request) :
    drive h w.version quick req =
      some ⟨evolve h w req.expected, marks req.expected⟩ := by
  have paths := WriterMemory.law M h w.version
  cases req with
  | disk e => exact congrArg (Option.map expose) (paths.2.2.1 e quick)
  | write cfg sweep => exact disk w h cfg quick sweep
  | barrier _ reply =>
    cases reply with
    | io => exact congrArg (Option.map expose) paths.2.1
    | _ => exact congrArg (Option.map expose) paths.1
  | _ => rfl

theorem both (e : End) : Across db w e := by
  intro prior next ok s first d now readers
  have old := ReaderOpen.complete db.header prior db.readers ok true (.inr rfl)
  have new := ReaderOpen.complete d.header next d.readers old.2.2.1 true (.inr rfl)
  have keep := new.2.2.2.2.2.1
  exact ⟨old, Writers.transition _ _ _, new,
    keep _ _ _ old.2.2.2.2.1, new.2.2.2.2.1,
    fun i g v has => keep i g v (old.2.2.2.2.2.1 i g v has)⟩

theorem commits : Commits := by
  intro M db w created quick restore changed req call enabled
  have paths := Outcome.law M db w quick restore changed req
  constructor
  · intro ok
    refine ⟨?_, (paths.1 ok).2, both db w _⟩
    dsimp only [call, commit]
    rw [(paths.1 ok).1, Option.bind_some, visible, Option.bind_some]
    dsimp only [effect]
    rw [WriterClose.law]
    rfl
  · intro off
    dsimp only [call, commit]
    rw [paths.2 off]
    rfl

theorem law : Law :=
  ⟨MirView.complete, MirView.pieces, WriterCalls.law, WriterMemory.law,
    WriterPins.law, WriterAbort.law, WriterClose.law, commits,
    fun _ db w r => both db w r.expected⟩

end MVCC.WriterNative
