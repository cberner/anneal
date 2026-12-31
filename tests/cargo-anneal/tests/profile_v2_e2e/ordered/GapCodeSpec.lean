-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertRunMir
import InsertRunSeq
import GuardSpec

namespace InsertRun
open Spec Dispatch Trusted.MirAst Trusted.MirSemantics

def program (tb : Bool) := if tb then InsertRunMir.program else InsertRunSeq.program

def Named (p : Program) :=
  let run := stringAppend "tree_store::btree_cursor::InsertRun::"
  let buf := stringAppend "tree_store::btree_base::OwnedEntryBuffer::"
  p.pointerWidthBits = 64 ∧
  p.bodies.map (fun b => (b.isExternal, b.identity)) =
    List.map (fun (v : Bool × String) =>
      (v.1, stringAppend "rust-path-v1::" v.2)) [
      (false, run "buffered_previous"), (false, run "buffered_next"),
      (false, run "rejects::<&[u8]>"), (false, run "rejects::<u64>"),
      (true, buf "back"), (true, buf "front"),
      (false, "<&[u8] as types::Key>::compare"), (true, run "next_key"),
      (false, "<u64 as types::Key>::compare"),
      (false, "<u64 as types::Value>::from_bytes")]

def Code := InsertRunMir.program.mirProfileVersion = 3 ∧
  InsertRunSeq.program.mirProfileVersion = 2 ∧ ∀ tb, Named (program tb)

def flag (b : Bool) := Data.word (if b then 1 else 0)

-- The result of Ordering::is_le or is_ge uses the i8 representation
-- from Point.comparison. Reject any unexpected operand or operation.
def test : BinOp → List Data → Option Data
  | .le, [.tagged 255 []] | .ge, [.tagged 1 []]
  | .le, [.tagged 0 []] | .ge, [.tagged 0 []] => some (flag true)
  | .le, [.tagged 1 []] | .ge, [.tagged 255 []] => some (flag false)
  | _, _ => none

-- Keep the checked array length in the u64 decoder. The byte comparison
-- is the same primitive as in the point reader's ByteLaw.
noncomputable def primitive : CoreCallOp → List Data → Option Data
  | .orderingTest op, args => test op args
  | .byteSliceCmp .cmp false, [.bytes a, .bytes b] =>
    some (Point.comparison (compareBytes a b))
  | .refIntOrdCmp .i64 false, [.word x, .word y] =>
    some (Point.comparison
      (if x < y then .less else if x = y then .equal else .greater))
  | .arrayTryFromSlice (.int .i8 false) 8, [.bytes bs] =>
    if bs.length = 8 then some (Data.tagged 0 [.bytes bs]) else none
  | .resultUnwrap (.array (.int .i8 false) 8) _, [.tagged 0 [.bytes bs]]
  | .vecDeref, [.bytes bs] => some (.bytes bs)
  | .intFromLeBytes .i64 false, [.bytes bs] => some (.word (readNat 8 bs))
  | _, _ => none

abbrev Invoke := Nat → List Data → Option Data

-- The selected bodies are acyclic. Budget one step per captured block
-- and follow the actual continuations. A missing result fails the run.
noncomputable def execute (f : Invoke) (b : Body) :
    Nat → Nat → Regs → Option Data
  | 0, _, _ => none
  | fuel + 1, pc, s => do
    let block ← b.basicBlocks[pc]?
    let t ← statements s block.statements
    match block.terminator with
    | .coreCall op args ⟨dst, []⟩ (some next) .unreachable =>
      let v ← primitive op (← operands t args)
      execute f b fuel next (put t dst (some v))
    | .call id args ⟨dst, []⟩ (some next) .unreachable =>
      let v ← f id (← operands t args)
      execute f b fuel next (put t dst (some v))
    | .switchInt arg targets =>
      let .word i ← operand t arg | none
      execute f b fuel (target targets i) t
    | .goto next => execute f b fuel next t
    | .return_ => t 0
    | _ => none

noncomputable def call (p : Program) (f : Invoke) : Invoke :=
  fun i args => do
    let b ← p.bodies[i]?
    if b.isExternal || b.argumentCount != args.length then none else
      execute f b b.basicBlocks.length 0 (init args)

-- Buffer access contracts expose just the ordered pairs of byte slices.
-- The direction switch and the choice of end are in the captured code.
def optional : Option Data → Data
  | none => Point.absent
  | some v => Point.present v

def ends : Invoke
  | 4, [.vector xs] => some (optional xs.getLast?)
  | 5, [.vector xs] => some (optional xs.head?)
  | _, _ => none

-- next_key's Option mapper is outside the capture. Its contract runs
-- buffered_next on the actual receiver and takes the opening key only
-- when that call returns None.
noncomputable def nextKey (p : Program) (r : Data) : Option Data := do
  let .fields [_, opening, _, _, _] := r | none
  match ← call p ends 1 [r] with
  | .tagged 0 [] => some opening
  | .tagged 1 [.fields [k, _]] => some (Point.present k)
  | _ => none

noncomputable def decode (p : Program) : Invoke
  | 9, args => call p (fun _ _ => none) 9 args
  | _, _ => none

noncomputable def services (p : Program) : Invoke
  | 7, [r] => nextKey p r
  | 6, args => call p (decode p) 6 args
  | 8, args => call p (decode p) 8 args
  | _, _ => none

end InsertRun
