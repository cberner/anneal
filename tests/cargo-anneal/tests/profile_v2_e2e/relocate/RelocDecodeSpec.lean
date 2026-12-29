-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocProgramSpec
import RelocRun

namespace Reloc.Decode
open Trusted

-- Decode the native blocks into the register machine's instructions.
-- The independent rustc view supplies names and local types, including
-- the boundary between original locals and generated drop temporaries.
def part : Native.Part → Part
  | .deref => .deref
  | .field i => .field i
  | .variant i => .variant i
  | .index i => .index i

def place (p : Native.Address) : Place := ⟨p.slot, p.parts.map part⟩

def arg : Native.Arg → Option Operand
  | .copy p => some (.copy (place p))
  | .move p => some (.move (place p))
  | .bits n => some (.bits n)
  | .unit => some .unit
  | .byteRef n => some (.byteRef n)
  | .text => none

def binary : MirAst.BinOp → Option Bin
  | .addWithOverflow => some .add
  | .mulWithOverflow => some .mul
  | .eq => some .eq
  | .lt => some .lt
  | .le => some .le
  | .ge => some .ge
  | _ => none

-- The two views agree on values. A use can lose its retag bit, a tuple
-- can lower to a struct, and a PlaceMention can become a no-op. Retain
-- only these annotations from rustc. RelocStep ignores all three.
def expr (marks : List Stmt) (raw : MirAst.Rvalue) : Option Expr := do
  match ← Native.expr raw with
  | .use x =>
    let retag := match marks with
      | .bind _ (.use _ flag) :: _ => flag
      | _ => false
    return .use (← arg x) retag
  | .borrow p m => return .borrow (place p) m
  | .metadataPtr p => return .metadataPtr (place p)
  | .len x => return .len (← arg x)
  | .widen x => return .widen (← arg x)
  | .unsize x => return .unsize (← arg x)
  | .variant p => return .variant (place p)
  | .binary op a b => return .binary (← binary op) (← arg a) (← arg b)
  | .fields (some i) fields => return .fields (.tagged i) (← Native.collect arg fields)
  | .fields none fields =>
    let shape := match marks with
      | .bind _ (.fields .tuple _) :: _ => Shape.tuple
      | _ => Shape.record
    return .fields shape (← Native.collect arg fields)

def code (limit : Nat) : List MirAst.StatementKind → List Stmt → Option (List Stmt)
  | [], [] => some []
  | .assign p x :: xs, marks => do
    if p.localId < limit then
      return .bind (place (← Native.address p)) (← expr marks x) ::
        (← code limit xs marks.tail)
    else none
  | .storageLive i :: xs, _ :: ys => do return .live i :: (← code limit xs ys)
  | .storageDead i :: xs, _ :: ys => do return .dead i :: (← code limit xs ys)
  | .placeMention p :: xs, _ :: ys => do
    return .mention (place (← Native.address p)) :: (← code limit xs ys)
  | .nop :: xs, .mention p :: ys => do return .mention p :: (← code limit xs ys)
  | _, _ => none

-- The direct services consume one owner. Dropping the temporary untyped
-- tree consumes both its allocator and its queue, in field order.
def released (types : List String) : Native.Glue → Option Exit
  | .send service (.original ⟨i, []⟩) (.done pc) =>
    match NativeView.releases types ⟨i, []⟩ pc with
    | .send expected _ _ =>
      if expected = service then some (.drop ⟨i, []⟩ pc) else none
    | _ => none
  | .move (.original ⟨i, [.field 0]⟩) (.send 28 (.saved 0 [])
      (.move (.original ⟨j, [.field 2]⟩) (.send 88 (.saved 1 []) (.done pc)))) =>
    if i = j ∧ NativeView.localType types i = some "tree_store::btree::UntypedBtreeMut"
    then some (.drop ⟨i, []⟩ pc) else none
  | _ => none

def exit (types : List String) : Native.Exit Site → Option Exit
  | .jump pc => some (.jump pc)
  | .switch x targets last => do return .switch (← arg x) targets last
  | .check x ok pc => do return .check (← arg x) ok pc
  | .call site xs dst pc => do return .call site (← Native.collect arg xs) dst pc
  | .release plan => released types plan
  | .done => some .return_
  | .dead => some .unreachable_
  | .aborted => some .halted

def block (x : Instance) (f : Native.Frame Site) (pc : Nat) : Option Block := do
  let b ← f.blocks[pc]?
  if b.cleanup then none else
    let (xs, t) ← f.decode pc b.statements b.terminator
    let src ← x.blocks[pc]?
    -- There is no transition out of an aborted block. Its unreachable
    -- formatting statements can be erased by capture.
    let instr ← match t with
      | .aborted => some src.code
      | _ => code f.limit xs src.code
    return ⟨instr, ← exit x.types t⟩

def blocks (raw : MirAst.Body) (x : Instance) :=
  let f : Native.Frame Site :=
    ⟨NativeView.sites, raw.basicBlocks, x.blocks.length, Native.countLocals x.types, none⟩
  (List.range f.original).map (block x f)

def read (program : MirAst.Program) (id : Nat) (x : Instance) : Option Instance := do
  let b ← program.bodies[id]?
  if b.isExternal || Native.countLocals x.types > Native.countLocals b.locals then none
  else
    let decoded ← Native.collect (fun v => v) (blocks b x)
    return { x with blocks := decoded, arity := b.argumentCount }

-- Entry bodies, calls and recursion must all use the same Program.
def compile (p : MirAst.Program) (k : Kind) : Option Table := do
  let typed ← read p (match k with | .word => 5 | .bytes => 4) k.typed
  let fixed ← read p (match k with | .word => 29 | .bytes => 26) k.fixed
  let get ← read p (match k with | .word => 51 | .bytes => 50) k.get
  let helper ← read p 1 Input.helper
  let newTree ← read p 27 Input.newTree
  let getRoot ← read p 10 Input.getRoot
  let untyped ← read p 0 Input.untyped
  let header ← read p 11 Input.header
  let openReader ← read p 37 Input.openReader
  let readCount ← read p 52 Input.readCount
  let childCount ← read p 38 Input.childCount
  let childPage ← read p 39 Input.childPage
  let openWriter ← read p 16 Input.openWriter
  let writeCount ← read p 33 Input.writeCount
  let writeChild ← read p 17 Input.writeChild
  return ⟨typed, fixed, get, helper, newTree, getRoot, untyped, header,
    openReader, readCount, childCount, childPage, openWriter, writeCount, writeChild⟩

inductive Entry where
  | helper
  | untyped
  | typed

def Entry.body (t : Table) : Entry → Instance
  | .helper => t.helper
  | .untyped => t.untyped
  | .typed => t.typed

-- A returning execution under the primitive contracts. Decode the
-- instructions from the supplied program before looking up the entry.
-- This relation observes functional effects, including the receiver,
-- buffer commits and retirement counts. It abstracts pointers, alias
-- tags and layout. It asserts no safety result for service calls.
def Runs (p : MirAst.Program) (k : Kind) (r : Plan) (entry : Entry)
    (xs : List Data) (before : Memory) (ret recv : Data) (after : Memory) : Prop :=
  ∃ t, compile p k = some t ∧ xs.length = (entry.body t).arity ∧
    Drive k r t (entry.body t) ret recv (closed after) 0 (init xs) (closed before)

def Faithful (p : MirAst.Program) : Prop :=
  ∀ k r (entry : Entry) xs s v a m,
    Runs p k r entry xs s v a m ↔ Executes k r (entry.body (source k)) xs s v a m

end Reloc.Decode
