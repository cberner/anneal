-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanReadSpec
import ScanCalls
import Init.RCases
import Init.Data.List.Lemmas

namespace Scan.Read
open Spec

theorem linked (tb : Bool) : Linked tb := by
  cases tb <;> exact
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem sized {fixed : Bool} {w : Option Nat} {p data : Bytes} {t start i}
    (equal : w = Point.fieldWidth fixed)
    (field : Fields.Slice p (Fields.boundary p w t start i)
      (Fields.boundary p w t start (i + 1)) data) :
    Point.typed fixed data := by
  intro yes
  have size := field.size
  rw [equal, yes] at size
  change Fields.boundary p (some 8) t start (i + 1) =
    Fields.boundary p (some 8) t start i + data.length at size
  cases i with
  | zero =>
    change start + 8 = start + data.length at size
    exact (Nat.add_left_cancel size).symm
  | succ n =>
    rw [Fields.boundary, Fields.boundary] at size
    change start + 8 * (n + 1 + 1) = start + 8 * (n + 1) + data.length at size
    rw [Nat.mul_succ, ← Nat.add_assoc] at size
    exact (Nat.add_left_cancel size).symm

private theorem convert (tb fixed : Bool) (data : Bytes) (size : Point.typed fixed data) :
    Dispatch.Trace (decoder tb fixed) [.bytes data] [] (Point.asValue fixed data) := by
  cases fixed with
  | false => cases tb <;> exact .done rfl rfl
  | true =>
    cases tb <;> exact .check rfl (size rfl) (.jump rfl (.jump rfl (.done rfl rfl)))

private theorem pair {w : World} {fixed : Bool} {g : Guard} {e : Entry}
    (types : Point.Types fixed w.cfg) (ok : Backed w g e) : Pair fixed w g e := by
  obtain ⟨page, xs, i, stored, _, _, atSlot, key, value⟩ := ok
  have k : Point.typed fixed e.1 := by
    rw [atSlot] at key
    exact sized types.1 key
  have v : Point.typed fixed e.2 := by
    rw [atSlot] at value
    exact sized types.2 value
  refine ⟨page, stored, ?_⟩
  intro tb
  refine ⟨⟨?_, convert tb fixed _ k⟩, ⟨?_, convert tb fixed _ v⟩⟩
  · rw [← key.bytes]
    cases tb <;> cases fixed <;>
      exact .call rfl (.jump rfl (.check rfl ⟨key.start_le_stop, key.bound⟩
        (.call rfl (.done rfl rfl))))
  · rw [← value.bytes]
    cases tb <;> cases fixed <;>
      exact .call rfl (.jump rfl (.check rfl ⟨value.start_le_stop, value.bound⟩
        (.call rfl (.done rfl rfl))))

private def Reads (fixed : Bool) (w : World) (v : Data) (log : History)
    (ds : List Side) (rs : List Reply) :=
  ∀ raw, Calls w v log ds raw → ∀ (i : Nat) (e : Entry),
    rs[i]? = some (.item e) → ∃ g, raw[i]? = some (returnedItem g) ∧ Pair fixed w g e

private theorem more {fixed w d v log after ret u ds rs r}
    (call : Driver w d v log after ret u)
    (this : ∀ e, r = Reply.item e → ∃ g, ret = returnedItem g ∧ Pair fixed w g e)
    (tail : Reads fixed w u after ds rs) :
    Reads fixed w v log (d :: ds) (r :: rs) := by
  intro raw calls
  cases calls with
  | more step rest =>
    obtain ⟨same, writes, history⟩ := deterministic w call.1 step
    cases same
    cases history
    cases (List.cons.inj writes).1
    intro i e hit
    cases i with
    | zero =>
      obtain ⟨g, eq, seen⟩ := this e (Option.some.inj hit)
      exact ⟨g, congrArg some eq, seen⟩
    | succ j => exact tail _ rest j e hit

theorem law : Law := by
  intro fixed w types v log ds rs raw run calls
  suffices result : Reads fixed w v log ds rs from result raw calls
  clear calls raw
  induction run with
  | stop => intro _ _ i e hit; cases i <;> cases hit
  | item backed call _ ih =>
    apply more call _ ih
    intro e eq
    cases eq
    exact ⟨_, rfl, pair types backed⟩
  | done call _ ih | failed _ call _ ih | previousIo call _ ih =>
    exact more call (fun _ eq => by cases eq) ih

end Scan.Read
