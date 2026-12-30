-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimFrames
import DeviceCall
import TagRun

namespace MVCC.ClaimDevice
open TagRun ControllerPath DeviceCall
open MirEvidenceUnpersistedMir MirEvidenceTableMir

-- Pages and transaction ids are opaque numeric identities in this
-- projection. The caller can forward them but never compares a page
-- number with a discriminator. Record the operands before each call.
abbrev Event := Nat × List Cell

structure State where
  tags : TagRun.State
  calls : List Event

def write (s : State) (i : Nat) (v : Cell) :=
  { s with tags := { s.tags with writes := (i, v) :: s.tags.writes } }

def tuple (v : Cell) := Cell.fields (put blank 0 v)

def invoke (service : Locals) (s : State) (pc : Nat) (op : Instruction)
    (path : String) (args : List Cell) : Option State := do
  let arg ← match path, args with
    | "core::option::Option::<T>::expect", [.item v, _] => some v
    | "core::option::Option::<T>::expect", _ => none
    | _, _ => some (service pc)
  let changed ← TagRun.step ⟨blank, fun _ => arg⟩ pc op s.tags
  some ⟨changed, (pc, args) :: s.calls⟩

def step (service : Locals) (pc : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ (.aggregate "tuple" _ [a])) =>
    some (write s i (tuple (operand s.tags.locals a)))
  | .statement (.assign ⟨i, []⟩ (.unary "Not" a)) =>
    match operand s.tags.locals a with
    | .scalar 0 => some (write s i (.scalar 1))
    | .scalar 1 => some (write s i (.scalar 0))
    | _ => none
  | .edge (.call f args _ _) => invoke service s pc op f.path (args.map (operand s.tags.locals))
  | _ => (TagRun.step ⟨blank, service⟩ pc op s.tags).map fun tags => { s with tags }

def device (service : Locals) : MirEval.Device State :=
  ⟨fun s => scalar s.tags, step service⟩

def initial (p : Nat) : State :=
  ⟨start ⟨put blank 2 (.scalar p), blank⟩, []⟩

def bit (b : Bool) := Cell.scalar (digit b)

def epoch : Option Nat → Cell
  | none => .variant 0
  | some i => .item (.scalar i)

def service (hit : Bool) (id : Option Nat) (last : Bool) : Locals
  | 0 => bit hit
  | 4 | 6 => epoch id
  | 14 => bit last
  | _ => .plain

def indexed (p i : Nat) (last : Bool) : List Event :=
  [(6, [.plain, .scalar i]), (7, [.item (.scalar i), .plain]),
   (8, [.scalar i, .scalar p]), (14, [.scalar i])] ++
    if last then [(16, [.plain, .scalar i])] else []

def changes (p : Nat) (hit : Bool) (id : Option Nat) (last : Bool) : List Event :=
  (0, [.plain, .scalar p]) ::
    if hit then [(2, [.plain, .scalar p]), (4, [.plain, .scalar p])] ++
      match id with
      | none => []
      | some i => indexed p i last
    else []

def Result (hit : Bool) (calls : List Event) (drops : List Nat) (s : State) :=
  s.tags.locals 0 = bit hit ∧ s.calls.reverse = calls ∧ s.tags.drops.reverse = drops

def claim (p : Nat) (hit : Bool) (id : Option Nat) (last : Bool) : Request State :=
  ⟨body_take, UnpersistedMir.take, device (service hit id last), initial p,
    ClaimFrames.path hit id.isSome last,
    Result hit (changes p hit id last) (if hit && id.isSome && last then [38] else [])⟩

-- Both arms drop the guard. Only a successful claim reaches the
-- allocator. Check its page argument separately from the claim's.
def attempt (p : Nat) (hit : Bool) : Request State :=
  let calls : List Event := [(0, [.plain]), (1, [.result false]), (2, [.plain]),
    (3, [.plain, .scalar p])] ++ (if hit then [(6, [.plain, .scalar p, .plain])] else [])
  let replies : Locals
    | 0 => .result false
    | 3 => bit hit
    | _ => .plain
  ⟨body_tryFree, UnpersistedMir.tryFree, device replies, initial p, [Slots.bit hit],
    fun s => Result hit calls [8] s ∧ s.tags.sites.reverse =
      [some 0, some 1, some 2, some 3, none] ++ (if hit then [some 6] else [])⟩

def callback (p : Nat) (hit : Bool) : Request State :=
  ⟨body_volatileRelease, TableMir.volatileRelease, device (put blank 2 (bit hit)),
    initial p, [],
    Result hit [(0, [.plain]), (1, []), (2, [.plain, .scalar p, .plain])] [9]⟩

def keep (p : Nat) (hit : Bool) : Request State :=
  ⟨body_keep, UnpersistedMir.keep, device (put blank 0 (bit hit)), initial p, [],
    Result (!hit) [(0, [.plain, tuple (.scalar p)])] []⟩

def Law := ∀ p hit id last,
  Valid (claim p hit id last) ∧ Valid (attempt p hit) ∧
    Valid (callback p hit) ∧ Valid (keep p hit)

end MVCC.ClaimDevice
