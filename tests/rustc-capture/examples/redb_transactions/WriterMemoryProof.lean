-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterMemoryClient
import NativeWitness
import ControllerRunProof
import PublicationProof
import PublishCut

namespace MVCC.WriterMemory

open Flow MirEvidencePublishMir

variable {M : Type} (h : Header M) (v : Version M)

theorem barrier :
    secondary h v false = some ⟨publish h v .deferred, [.deferred], false⟩ ∧
    secondary h v true = some ⟨h, [], true⟩ := by
  unfold secondary execute
  rw [Links.law.allPublishMir.link_barrier.events,
    Links.law.allPublishMir.link_barrier.events]
  exact ⟨rfl, rfl⟩

theorem errors (e : Publication.Error) (two : Bool) :
    rejected h v e two = some ⟨h, [], true⟩ := by
  unfold rejected execute
  rw [Links.law.allPublishMir.link_publish.events]
  cases e with
  | resize =>
    rw [Publication.resizeError]
    cases two <;> rfl
  | _ => cases two <;> rfl

theorem before (cfg : Outcome.Policy) (two : Bool) : Before h v cfg two := by
  refine ⟨(MirView.complete _ _ _ Links.law.allPublishMir.link_publish _ _).mp
    (Cut.full _ _ _ cfg.valid), ?_⟩
  cases cfg with
  | mk shrink policy shrunk valid =>
    cases shrink with
    | none => cases two <;> cases shrunk <;> rfl
    | some force => cases force <;> cases two <;> cases shrunk <;> rfl

theorem applied (shrink : Option Bool) (two shrunk : Bool) :
    let log := Publication.ready shrink two shrunk ++ Publication.activate
    (reply log).bind (fun failed =>
      (applyLog h v log).bind fun s => observe s failed) =
        some ⟨publish h v .immediate, [.immediate], false⟩ := by
  cases shrink with
  | none => cases two <;> cases shrunk <;> rfl
  | some force => cases force <;> cases two <;> cases shrunk <;> rfl

theorem installed (cfg : Outcome.Policy) (quick : Bool) :
    primary h v cfg quick = some ⟨publish h v .immediate, [.immediate], false⟩ := by
  unfold primary execute
  rw [Links.law.allPublishMir.link_publish.events, Cut.full _ _ _ cfg.valid, Option.bind_some]
  exact applied _ _ _ _ _

theorem law : Law :=
  fun _ h v => ⟨(barrier h v).1, (barrier h v).2, errors h v,
    fun cfg quick => ⟨before h v cfg _, installed h v cfg quick⟩⟩

end MVCC.WriterMemory
