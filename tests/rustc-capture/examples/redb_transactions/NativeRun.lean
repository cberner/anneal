-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MirView

namespace MirView

-- Sorted (path, NUL, lowercase hex SHA-256) inventory of src/ at
-- cberner/redb 9203dbccaaf0021baab2898820f32888c4120197.
def sources := "2e51f0d023b1299b5c7c2729c61218878f10606087a6f28594d6f75583ab6abd"

-- The same construction at the ordered map revision
-- cberner/redb c64caaa41b960e0daa5bb3e06e91f88387c39dda.
def orderedSources := "68abd670f45909e280a5183fc39e93c0d447c02508a805d610735511b8639a84"

-- Symbolic execution over the typed MIR. The caller supplies the actual
-- discriminants. Track origins in the stack and record every change
-- before erasing anything. Each entry retains the program counter and the
-- pre-state so even a moved actual argument can be identified afterwards.
-- A place under a reference names a location, never its cached contents.
--
-- This is a trace semantics for normal executions (including Err). The
-- primitive Rust contract requires live, initialized operands, valid
-- pointers, moves, retags and discriminants, non-panicking assertions,
-- correct ABI dispatch, and no unreported mutation or reentry. In
-- particular any alias to a modified field must still name that location.
-- Nothing here licenses a Rust dereference or discharges UB obligations.

open Flow (Env Value)

def walk (e : Env) (v : Value) : List Field → Value
  | [] => v
  | .deref :: fs | .variant _ :: fs => walk e v fs
  | .field i _ :: fs => walk e (.field v i) fs
  | .index i :: fs => walk e (.index v (e i)) fs
  | .first :: fs => walk e (.index v (.lit 0)) fs

def load (e : Env) (p : Place) := walk e (e p.base) p.fields

def operand (e : Env) : Input → Value
  | .move p | .copy p => load e p
  | .scalar _ n => .lit n
  | .constant _ s => .name s

def eval (e : Env) : Expr → Value
  | .use a _ => operand e a
  | .copyForDeref p | .borrow _ _ p => load e p
  | .rawPtr k p => .op ("RawPtr(" ++ k ++ ")") [load e p]
  | .cast k a _ => .op ("Cast(" ++ k ++ ")") [operand e a]
  | .repeatArray a n => .op ("Repeat(" ++ n ++ ")") [operand e a]
  | .binary op a b => .op op [operand e a, operand e b]
  | .unary op a => .op op [operand e a]
  | .tag p => .tag (load e p)
  | .aggregate name _ args => .op name (args.map (operand e))

inductive Effect where
  | change (s : Statement)
  | transfer (t : Edge) (choice : Option Nat)

inductive Trail where
  | start
  | snoc (prev : Trail) (pc : Nat) (env : Env) (effect : Effect)

-- Hide only stack assignments and effects outside the protocol. In
-- particular a store to a dereference with no field still emits a write.
def visible (pc : Nat) (e : Env) : Effect → Option Flow.Event
  | .change (.assign ⟨i, f :: fs⟩ v) =>
    some (.store (load e ⟨i, f :: fs⟩) (eval e v))
  | .transfer (.call func args _ _) _ =>
    some (.call pc func.path (args.map (operand e)))
  | .transfer (.drop p _ _) _ => some (.drop (load e p))
  | .transfer (.check a ok _ _ _) _ => some (.check (operand e a) ok)
  | .transfer (.switch a _ _) (some k) => some (.branch (operand e a) k)
  | _ => none

def observe : Trail → Flow.Log
  | .start => id
  | .snoc earlier pc e effect =>
    match visible pc e effect with
    | none => observe earlier
    | some v => fun tail => observe earlier (v :: tail)

def update (e : Env) : Statement → Env
  | .assign ⟨i, []⟩ v => Flow.put e i (eval e v)
  | _ => e

def execute (pc : Nat) (e : Env) (log : Trail) : List Statement → Env × Trail
  | [] => (e, log)
  | s :: ss => execute pc (update e s) (.snoc log pc e (.change s)) ss

inductive State where
  | next (pc : Nat) (env : Env) (choices : List Nat) (log : Trail)
  | returned (log : Trail) (env : Env)
  | stopped (pc : Nat) (log : Trail) (env : Env)
  | refused

def view : State → Flow.Step
  | .next pc e ds log => .next pc e ds (observe log)
  | .returned log e => .done (observe log [.returned (e 0)]) e
  | .stopped pc log e => .done (observe log [.stopped pc]) e
  | .refused => .failed

def transfer (pc : Nat) (env : Env) (ds : List Nat) (log : Trail)
    (stop : Option Nat) (t : Edge) : State :=
  let out := Trail.snoc log pc env (.transfer t none)
  match t with
  | .call _ _ d (some target) =>
    .next target (Flow.put env d (.result pc)) ds out
  | .call _ _ _ none | .unreachable => .refused
  | .drop _ target _ | .check _ _ target _ _ | .jump target =>
    .next target env ds out
  | .switch a cases other =>
    if cases.all (fun kv => kv.2 == other) then
      .next other env ds out
    else
      match ds with
      | [] => .refused
      | k :: rest =>
        if Flow.possible (operand env a) k then
          .next (Flow.select k other cases) env rest
            (.snoc log pc env (.transfer t (some k)))
        else .refused
  | .done =>
    if ds.isEmpty && stop.isNone then .returned out env else .refused

def fetch (b : Body) (pc : Nat) : Option Block :=
  b.blocks[pc / 16]?.bind fun group => group[pc % 16]?

def step (b : Body) (stop : Option Nat) (pc : Nat) (e : Env)
    (ds : List Nat) (log : Trail) : State :=
  if stop = some pc then
    if ds.isEmpty then .stopped pc log e else .refused
  else
    match fetch b pc with
    | none => .refused
    | some blk =>
      let (env, effects) := execute pc e log blk.statements
      transfer pc env ds effects stop blk.edge

def advance (b : Body) (stop : Option Nat) : State → State
  | .next pc e ds log => step b stop pc e ds log
  | s => s

def twice (f : State → State) (s : State) :=
  match f s with
  | .next pc e ds log => f (.next pc e ds log)
  | other => other

def run (b : Body) (stop : Option Nat) : State → State :=
  let eight := twice (twice (twice (advance b stop)))
  let sixtyFour := twice (twice (twice eight))
  twice (twice (twice sixtyFour))

def entry (pc : Nat) (ds : List Nat) : State := .next pc .input ds .start

def resume (b : Body) (stop : Option Nat) (s : State) :=
  match view (run b stop s) with
  | .done events _ => some events
  | _ => none

def trace (b : Body) (ds : List Nat) := resume b none (entry 0 ds)

-- Instantiate Mem with Rust state and S with the part of it that a
-- controller owns. A primitive contract checks the places and arguments
-- in that step's pre-state. Erased operations must leave S unchanged.
-- A service may refuse a step by returning none.
abbrev Service (S : Type) := S → Flow.Event → Option S
abbrev Primitive (Mem : Type) := Nat → Env → Effect → Mem → Mem → Prop

def Frame {Mem S} (op : Primitive Mem) (read : Mem → S) (act : Service S) :=
  ∀ pc e effect before after, op pc e effect before after →
    match visible pc e effect with
    | none => read before = read after
    | some v => act (read before) v = some (read after)

inductive Applies {Mem} (op : Primitive Mem) (initial : Mem) : Trail → Mem → Prop
  | start : Applies op initial .start initial
  | snoc {log pc e effect middle final} : Applies op initial log middle →
    op pc e effect middle final →
    Applies op initial (.snoc log pc e effect) final

def fold {S} (act : Service S) (initial : S) (events : List Flow.Event) :=
  events.foldl (fun s v => s.bind fun x => act x v) (some initial)

-- The result records the returned origin and the frame after every
-- statement, call and destructor. The return marker has no further effect.
def Execution (b : Body) (p : Flow.Body) :=
  ∀ (Mem S : Type) (op : Primitive Mem) (read : Mem → S) (act : Service S),
    Frame op read act →
    ∀ ds log e initial final,
      run b none (entry 0 ds) = .returned log e →
      Applies op initial log final →
      Flow.trace p ds = some (observe log [.returned (e 0)]) ∧
        fold act (read initial) (observe log []) = some (read final)

-- Retain both local state and observations. A trace-only condition would
-- not suffice for a slice that passes locals to another loop iteration.
structure Matches (b : Body) (path : String) (p : Flow.Body) : Prop where
  identity : b.func.path = path
  exactBody : project b = p
  one : ∀ stop pc e ds log, view (step b stop pc e ds log) =
    Flow.step p stop pc e ds (observe log)
  all : ∀ stop s, view (run b stop s) = Flow.run p stop (view s)
  events : ∀ ds, trace b ds = Flow.trace p ds
  execution : Execution b p

end MirView
