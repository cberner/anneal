-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDevice

namespace MVCC.TagRun
open MirView ControllerPath TypedCalls
open ReplayDevice (Tracked)

-- Track the scalar parts of replies through Result, Try::branch
-- and FromResidual. Service replies are indexed by the calling
-- block. They supply no switch values, jump targets or drop order.
-- A plain value has no readable tag. Unknown data can be carried
-- through the call but cannot supply a branch decision.
inductive Cell where
  | plain
  | scalar (n : Nat)
  | variant (tag : Nat)
  -- The workers select the Some arm from an iterator reply and
  -- forward the yielded page or (transaction id, vector) itself.
  | item (value : Cell)
  | vector (pages : List Nat)
  | result (failed : Bool)
  | control (failed : Bool)
  | okBool (value : Bool)
  | continueBool (value : Bool)
  | residual
  | guard (memory : Nat)
  | fields (get : Nat → Cell)
  | invalidated

abbrev Locals := Nat → Cell

structure Inputs where
  args : Locals
  service : Nat → Cell

def blank : Locals := fun _ => .plain

def put (e : Locals) (i : Nat) (v : Cell) : Locals :=
  fun j => bif j == i then v else e j

def digit (b : Bool) := if b then 1 else 0

def tag : Cell → Cell
  | .variant i => .scalar i
  | .item _ => .scalar 1
  | .result b | .control b => .scalar (digit b)
  | .guard _ | .okBool _ | .continueBool _ => .scalar 0
  | _ => .plain

def load (e : Locals) (p : Place) : Cell :=
  match p.fields, e p.base with
  | [], v | [.deref], v => v
  | [.field i _], .fields f | [.deref, .field i _], .fields f => f i
  | [.variant 1, .field 0 _], .item v => v
  | [.variant 1, .field 0 _, .field i _], .item (.fields f) => f i
  | [.variant 1, .field 0 _], .control true => .residual
  | [.variant 0, .field 0 _], .continueBool b => .scalar (digit b)
  | [.deref, .variant 0, .field 2 _], .guard i => .variant i
  | _, _ => .plain

def operand (e : Locals) : Input → Cell
  | .scalar _ n => .scalar n
  | .move p | .copy p => load e p
  | .constant .. => .plain

def evaluate (e : Locals) : Expr → Cell
  | .use a _ => operand e a
  | .tag p => tag (load e p)
  | .binary "Gt" a b =>
    match operand e a, operand e b with
    | .scalar left, .scalar right => .scalar (digit (decide (right < left)))
    | _, _ => .plain
  | .borrow _ _ p | .copyForDeref p => load e p
  | .aggregate "core::prelude::v1::Ok" _ [_] => .result false
  | .aggregate "core::prelude::v1::Err" _ [_] => .result true
  | .aggregate "core::prelude::v1::Some" _ [_] => .variant 1
  | .aggregate "core::prelude::v1::None" _ [] => .variant 0
  | .aggregate "transactions::AllocatorStateLatch" _ [a] =>
    .fields (put blank 0 (operand e a))
  | .aggregate "tree_store::page_store::page_manager::AllocatorState::Invalidated" _ [] =>
    .invalidated
  | .aggregate "db::TransactionGuard::Read" _ [_, _, a] =>
    match operand e a with
    | .variant i => .guard i
    | _ => .plain
  | _ => .plain

-- Only a residual projected from a Break can return an error here.
-- map_err changes the payload but preserves the discriminant.
def reply (e : Locals) (supplied : Cell) : String → List Input → Option Cell
  | "core::ops::Try::branch", [a] =>
    match operand e a with
    | .result failed => some (.control failed)
    | .okBool b => some (.continueBool b)
    | _ => none
  | "core::ops::FromResidual::from_residual", [a] =>
    match operand e a with
    | .residual => some (.result true)
    | _ => none
  | "core::result::Result::<T, E>::is_ok", [a] =>
    match operand e a with
    | .result failed => some (.scalar (digit (!failed)))
    | _ => none
  | "core::option::Option::<T>::is_none", [a] =>
    match operand e a with
    | .variant 0 => some (.scalar 1)
    | .variant 1 => some (.scalar 0)
    | _ => none
  | "core::option::Option::<T>::take", [a] =>
    match operand e a with
    | .variant i => some (.variant i)
    | _ => none
  | "core::result::Result::<T, E>::unwrap", [a] =>
    match operand e a with
    | .result false => some .plain
    | _ => none
  | "core::result::Result::<T, E>::map_err", [a, _]
  | "error::LockResultExt::or_poisoned", [a] =>
    match operand e a with
    | .result failed => some (.result failed)
    | _ => none
  | "core::ops::Try::branch", _ | "core::ops::FromResidual::from_residual", _
  | "core::result::Result::<T, E>::map_err", _ | "error::LockResultExt::or_poisoned", _
  | "core::result::Result::<T, E>::is_ok", _ | "core::option::Option::<T>::take", _
  | "core::result::Result::<T, E>::unwrap", _
  | "core::option::Option::<T>::is_none", _ => none
  | _, _ => some supplied

-- Record the external Result replies and the identity of every
-- destructor in execution order. The frame also accounts for calls
-- without an observable result and for silent instructions.
abbrev Sites := List (Option Nat)
abbrev Stores := List (Nat × Nat × Cell)

structure State where
  initial : Locals
  writes : ReplayDevice.Assignments Cell
  replies : List (Nat × Bool)
  drops : List Nat
  sites : Sites
  stores : Stores

def State.locals (s : State) : Locals := ReplayDevice.resolve s.writes s.initial

def start (a : Inputs) : State := ⟨a.args, [], [], [], [], []⟩

def scalar (s : State) (a : Input) : Option Nat :=
  match operand s.locals a with
  | .scalar n => some n
  | _ => none

-- The input contract identifies direct fields and fields through
-- the unique receiver. Record the value before the receiver drops.
def save (s : State) (i field : Nat) (v : Cell) : Option State :=
  match s.locals i with
  | .fields get => some { s with
      writes := (i, .fields (put get field v)) :: s.writes
      stores := (i, field, v) :: s.stores }
  | _ => none

def step (a : Inputs) (pc : Nat) (op : Instruction) (s : State) : Option State :=
  let ⟨initial, writes, replies, drops, sites, stores⟩ := s
  let e := ReplayDevice.resolve writes initial
  match op with
  | .statement (.assign ⟨i, []⟩ x) =>
    some ⟨initial, (i, evaluate e x) :: writes, replies, drops, sites, stores⟩
  | .statement (.assign ⟨i, [.field k _]⟩ x)
  | .statement (.assign ⟨i, [.deref, .field k _]⟩ x) => save s i k (evaluate e x)
  | .statement (.assign _ _) => none
  | .statement (.live i) | .statement (.dead i) =>
    some ⟨initial, (i, .plain) :: writes, replies, drops, sites, stores⟩
  | .edge (.call f args dest _) => do
    let v ← reply e (a.service pc) f.path args
    let log := match a.service pc with
      | .result failed => (pc, failed) :: replies
      | .okBool _ => (pc, false) :: replies
      | _ => replies
    some ⟨initial, (dest, v) :: writes, log, drops, some pc :: sites, stores⟩
  | .edge (.drop ⟨i, []⟩ _ false) =>
    some ⟨initial, (i, .plain) :: writes, replies, i :: drops, none :: sites, stores⟩
  | .edge (.drop ⟨i, [.field _ _]⟩ _ true)
  | .edge (.drop ⟨i, [.deref, .field _ _]⟩ _ true) =>
    some ⟨initial, writes, replies, i :: drops, none :: sites, stores⟩
  | .edge (.drop ..) => none
  | _ => some s

def device (a : Inputs) : MirEval.Device State := ⟨scalar, step a⟩

def contact : Service Sites
  | xs, .call pc _ _ => some (some pc :: xs)
  | xs, .drop _ => some (none :: xs)
  | xs, _ => some xs

def input (a : Inputs) :=
  ReplayDevice.actual (device a) State.sites contact (start a)

structure Report where
  result : Cell
  replies : List (Nat × Bool)
  drops : List Nat
  stores : Stores

def report (s : State) : Report :=
  ⟨s.locals 0, s.replies.reverse, s.drops.reverse, s.stores.reverse⟩

def run (b : Body) (a : Inputs) (n : Nat) :=
  MirEval.run (ReplayDevice.lift (device a) State.sites contact) b n (some 0)
    (ReplayDevice.start (start a))

-- The helper can pass through dozens of blocks before reaching
-- its final switch. Accumulate visits in reverse so a kernel
-- reduction need not keep a pending bind for each earlier block.
def drive {M : Type} (d : MirEval.Device M) (b : Body) :
    Nat → Option Nat → M → List Visit → Option (MirEval.Result M)
  | _, none, x, vs => some (vs.reverse, x)
  | 0, some _, _, _ => none
  | n + 1, some pc, x, vs =>
    match MirEval.tick d b pc x with
    | some t => drive d b n t.target t.state (t.visit :: vs)
    | none => none

def check (b : Body) (a : Inputs) (n : Nat) :=
  let res := drive (ReplayDevice.lift (device a) State.sites contact) b n (some 0)
    (ReplayDevice.start (start a)) []
  res.map fun r => (decisions r.1, report r.2.data)

structure Observed (b : Body) (p : Flow.Body) (a : Inputs) (t : Call)
    (vs : List Visit) (s : Tracked State) : Prop where
  checked : TypedPath.Checked b p (input a vs s) t
  raw : Run b (device a).machine (some 0) (start a) vs s.data
  only : ∀ ws z, Run b (device a).machine (some 0) (start a) ws z → ws = vs ∧ z = s.data
  frame : Frame (input a vs s).op (fun x => x.data.sites) contact

def Seen (b : Body) (p : Flow.Body) (a : Inputs) (t : Call) (r : Report) :=
  ∃ vs s, Observed b p a t vs s ∧ report s.data = r

-- The fallible calls in these bodies have distinct sites. The
-- result goes to the destination from the typed call instruction.
def returns (xs : List (Nat × Bool)) : Locals :=
  fun pc => match xs.lookup pc with
    | some failed => .result failed
    | none => .plain

structure Case where
  body : MirView.Body
  projection : Flow.Body
  request : Inputs
  path : List Nat
  expected : Report

def Case.Seen (c : Case) (t : Call) :=
  TagRun.Seen c.body c.projection c.request t c.expected

def Case.Proven (c : Case) :=
  (∃ t, c.Seen t) ∧
    (∀ t, Uses c.body c.path t ↔ c.Seen t) ∧
    ∀ t r, TagRun.Seen c.body c.projection c.request t r → r = c.expected

def Case.passes (c : Case) :=
  check c.body c.request 112 = some (c.path, c.expected)

def Law :=
  ∀ b name p, Matches b name p → ∀ a n ds r, check b a n = some (ds, r) →
    (∃ t, Seen b p a t r) ∧
    (∀ t, Uses b ds t ↔ Seen b p a t r) ∧
    ∀ t other, Seen b p a t other → other = r

end MVCC.TagRun
