-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec
import CallVerify

namespace Point
open Spec Dispatch

variable {req : ReadArgs} {fixed : Bool} {c : Config} {cmp : Compare}
  {s : Store} {fault : Fault} {q : Bytes} {r : Snapshot}

private theorem allowedRelease (owned : Bool) :
    Allowed (withinHelper fixed (services c cmp s fault)) (release owned r) := by
  cases owned
  · exact .nil
  · cases fixed <;> exact .cons rfl .nil

private theorem allowedLeaf {xs i hit}
    (widths : c.keyWidth = c.valueWidth)
    (fields : Fields.LeafFields c r.image xs)
    (find : Leaf fixed c cmp r.image xs q i hit) :
    Allowed (withinHelper fixed (services c cmp s fault))
      (leafCalls fixed c q r xs.length i hit) := by
  have run := ranFind (s := s) (fault := fault) fields find
  have init : services c cmp s fault 14
      [.page r.image, widthValue c.keyWidth, widthValue c.valueWidth]
      (leafArgs c r.image xs.length) := by
    change some (leafArgs c r.image (readNat 2 (r.image.drop 2))) = _
    rw [fields.header.count.read]
  have width := congrArg widthValue widths
  cases fixed <;>
    exact .cons rfl (.cons rfl (.cons rfl (.cons (congrArg some width)
      (.cons init (.cons run .nil)))))

private theorem allowedMap (n i : Nat) :
    let off := valueOffset c r n
    let g := guardAt r (off i) (off (i + 1))
    let a := leafArgs c r.image n
    Allowed (withinHelper fixed (services c cmp s fault)) [mapped fixed r a i g] := by
  let raw := services c cmp s fault
  let a := leafArgs c r.image n
  let off := valueOffset c r n
  let g := guardAt r (off i) (off (i + 1))
  let args := [r.handle, Data.range (off i) (off (i + 1))]
  have constructed : Full raw (withPage fixed) straight args g.repr := by
    cases fixed <;> exact ⟨[], .tick rfl .jump (.done rfl rfl), .nil⟩
  have mapped : Full (withinMap fixed raw) (mapper fixed) straight
      [.fields [a, r.handle], .word i] g.repr := by
    let events := [
      Event.call 25 [a, .word i] (present (.fields [.word (off i), .word (off (i + 1))])),
      clonePage r, .call (if fixed then 9 else 8) args g.repr]
    refine ⟨events, ?_, ?_⟩
    · cases fixed <;>
        exact .tick rfl .call (.tick rfl .jump (.tick rfl .call
          (.tick rfl .call (.done rfl rfl))))
    · cases fixed <;> exact .cons rfl (.cons rfl (.cons constructed .nil))
  cases fixed <;> exact .cons mapped .nil

private theorem allowedBranch {used ps ks i hit next out}
    (fields : Fields.BranchFields c r.image used ps ks)
    (choose : Branch fixed c cmp r.page r.image ks q i hit next)
    (resolve : resolvePage s fault next = some out) :
    Allowed (withinHelper fixed (services c cmp s fault))
      (branchCalls req fixed c q r ks.length i next out) := by
  have run := ranBranch (s := s) (fault := fault) fields choose
  have init : services c cmp s fault 32 [r.handle, widthValue c.keyWidth]
      (branchArgs c r.page r.image ks.length) := by
    change some (branchArgs c r.page r.image (readNat 2 (r.image.drop 2))) = _
    rw [fields.header.count.read]
  cases fixed <;>
    exact .cons rfl (.cons rfl (.cons init (.cons run (.cons resolve .nil))))

theorem Descent.allowed {owned es reply} (widths : c.keyWidth = c.valueWidth)
    (walk : Descent req fixed c cmp s q fault r owned es reply) :
    Allowed (withinHelper fixed (services c cmp s fault)) es := by
  induction walk with
  | miss fields find => exact (allowedLeaf widths fields find).append (allowedRelease _)
  | hit fields find start stop _ =>
    subst_vars
    exact (allowedLeaf widths fields find).append
      ((allowedMap _ _).append (allowedRelease _))
  | failed fields choose error =>
    exact (allowedBranch fields choose (by unfold resolvePage; rw [error])).append
      (allowedRelease _)
  | child fields choose ok bytes _ ih =>
    have load := allowedBranch (s := s) (fault := fault) (req := req) fields choose
      (by unfold resolvePage; rw [ok, bytes]; rfl)
    exact (load.append (allowedRelease _)).append ih

end Point
