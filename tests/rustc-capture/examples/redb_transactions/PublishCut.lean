-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterMemory
import PublicationProof
import Init.Data.List.Lemmas

namespace MVCC.WriterMemory.Cut
open Flow

-- The last fallible service is resize. Block 108 starts the common
-- activation tail. Pausing *before* executing it keeps precisely the
-- environment needed for the two stores and the release. This bounds
-- kernel reduction depth for two-phase commits with a resize.
def tick : Step → Step
  | .next pc e ds log =>
    if pc = 108 then .next pc e ds log else Flow.step PublishMir.publish none pc e ds log
  | s => s

def pause (ds : List Nat) :=
  let eight := twice (twice (twice tick))
  let sixtyFour := twice (twice (twice eight))
  twice sixtyFour (.next 0 .input (ds ++ [1]) id)

def locals : Step → Option (Nat × Value × Value × Value × List Nat)
  | .next pc e ds _ => some (pc, e 1, e 40, e 55, ds)
  | _ => none

def append (s : Step) (tail : List Event) :=
  match s with
  | .next _ _ _ log => some (log tail)
  | _ => none

-- Local 40 is the private header clone. Local 55 is the old secondary
-- id used by the assertion. The last decision is the successful check.
def Paused (ds : List Nat) :=
  let s := pause ds
  trace PublishMir.publish (ds ++ [1]) = resume PublishMir.publish none s ∧
  locals s = some (108, .input 1, .result 26, field 31 3, [1]) ∧
  ∀ tail, append s tail = (slice PublishMir.publish 0 108 ds).map
    (fun log => log.dropLast ++ tail)

theorem paused (shrink : Option Bool) (two shrunk : Bool)
    (valid : shrunk = true → shrink.isSome = true) :
    Paused (Publication.choices shrink two shrunk) := by
  cases shrink with
  | none =>
    cases shrunk with
    | false => cases two <;> exact ⟨rfl, rfl, fun _ => rfl⟩
    | true => cases valid rfl
  | some force =>
    cases force <;> cases two <;> cases shrunk <;> exact ⟨rfl, rfl, fun _ => rfl⟩

theorem remember (e : Env) (n : Nat) (v : Value) (atN : e n = v) : e = put e n v := by
  funext i
  unfold put
  cases hit : i == n with
  | true =>
    have eq := beq_iff_eq.mp hit
    subst i
    exact atN
  | false => rfl

theorem activated (s : Step)
    (atCut : locals s = some (108, .input 1, .result 26, field 31 3, [1])) :
    resume PublishMir.publish none s = append s Publication.activate := by
  cases s with
  | next pc e ds log =>
    dsimp only [locals] at atCut
    have eq := Option.some.inj atCut
    have h := Prod.mk.inj eq
    have a := Prod.mk.inj h.2
    have b := Prod.mk.inj a.2
    have c := Prod.mk.inj b.2
    rw [h.1, c.2, remember e 1 _ a.1]
    rw [remember (put e 1 (.input 1)) 40 (.result 26) b.1]
    rw [remember (put (put e 1 (.input 1)) 40 (.result 26)) 55 (field 31 3) c.1]
    rfl
  | _ => cases atCut

theorem full (shrink : Option Bool) (two shrunk : Bool)
    (valid : shrunk = true → shrink.isSome = true) :
    trace PublishMir.publish (Publication.choices shrink two shrunk ++ [1]) =
      some (Publication.ready shrink two shrunk ++ Publication.activate) := by
  have p := paused shrink two shrunk valid
  rw [p.1, activated _ p.2.1, p.2.2, (Publication.immediate.2 _ _ _ valid).1,
    Option.map_some, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]

end MVCC.WriterMemory.Cut
