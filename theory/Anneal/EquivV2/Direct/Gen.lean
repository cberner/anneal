-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.String.Bootstrap
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Entry
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Direct.Args
public import Anneal.EquivV2.Direct.Core

public section

/-!
# The program without references to locals (`Anneal.EquivV2.Direct.Gen`)

`genProg p T` has a body for each `Part` in `T`. It is a body of `p` in which
the locals have the classes that the part lists. Block `i` of the original is
block `i` there. If a block calls `next` for a range of the frame, then the new
blocks `n + 3 * i` to `n + 3 * i + 2` do the same with the local itself. If it
calls `get_unchecked` for a constant array, then they check the index and read
the entry of the array.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Body `id` of the original, and the classes of its locals. -/
structure Part where
  id : DefId
  cs : List Cls

/-- The type of a local of the other body. -/
@[expose] def genTy (c : Cls) (t : MirTy) : MirTy :=
  match c with
  | .val =>
    match pointee t with
    | some pt => pt
    | none => t
  | .con u => u
  | .same | .own | .ref _ => t

@[expose] def genTys : List Cls → List MirTy → List MirTy
  | c :: cs, t :: ts => genTy c t :: genTys cs ts
  | [], _ | _ :: _, [] => []

/-- Whether the parameters of the classes `pcs` take the arguments that `genArg`
makes. -/
@[expose] noncomputable def fits (cs : List Cls) :
    List Operand → List Cls → Bool
  | [], _ => true
  | _ :: _, [] => false
  | op :: ops, c :: pcs =>
    (match c with
      | .val => (lentOf cs op).isSome
      | .same | .own => !(lentOf cs op).isSome
      | .ref _ | .con _ => false) && fits cs ops pcs

/-- The number of a part for calls of body `f` with the arguments `ops`. -/
@[expose] noncomputable def findPart (cs : List Cls) (f : DefId)
    (ops : List Operand) : List Part → Nat → Option Nat
  | [], _ => none
  | q :: T, i =>
    match Nat.beq q.id f && fits cs ops (q.cs.drop 1) with
    | true => some i
    | false => findPart cs f ops T (i + 1)

/-- A call for which the other body has new blocks. The result goes to `dst`,
and the next block is `t`. -/
inductive Site where
  /-- `next` for the range in local `j`. -/
  | next (j : LocalId) (dst : Place) (t : BasicBlockId)
  /-- `get_unchecked` with the index `op` for a constant array with `len`
  entries, to which local `k` refers. -/
  | entry (k : LocalId) (len : Nat) (op : Operand) (dst : Place)
      (t : BasicBlockId) (uw : UnwindAction)

/-- The local that refers to a constant array, and the number of entries, if
`op` is such a reference. -/
@[expose] noncomputable def conArray (cs : List Cls) (op : Operand) :
    Option (LocalId × Nat) :=
  match wholeOp op with
  | none => none
  | some k =>
    match conOf cs k with
    | none => none
    | some u =>
      match asIntArray u with
      | none => none
      | some (_, _, n) => some (k, n)

/-- Whether the other body has new blocks for a terminator. -/
@[expose] noncomputable def siteOf (cs : List Cls) :
    TerminatorKind → Option Site
  | .coreCall op ops dst t uw =>
    match op with
    | .rangeNext =>
      match ops, t with
      | [a], some t =>
        match lentOf cs a with
        | some j => some (.next j dst t)
        | none => none
      | [_], none | [], _ | _ :: _ :: _, _ => none
    | .sliceGetUncheckedIndex =>
      match ops, t with
      | [a, i], some t =>
        match conArray cs a with
        | some (k, n) => some (.entry k n i dst t uw)
        | none => none
      | [_, _], none | [], _ | [_], _ | _ :: _ :: _ :: _, _ => none
    | _ => none
  | _ => none

/-- The terminator of block `i` of the other body, which has `n` blocks from the
original. -/
@[expose] noncomputable def genTerm (T : List Part) (cs : List Cls)
    (n i : Nat) (term : TerminatorKind) : TerminatorKind :=
  match siteOf cs term with
  | some _ => .goto (n + 3 * i)
  | none =>
    match term with
    | .switchInt op ts => .switchInt (genOp cs op) ts
    | .assert c e msg t uw => .assert (genOp cs c) e msg t uw
    | .call f ops dst t uw =>
      match findPart cs f ops T 0 with
      | some j => .call j (ops.map (genArg cs)) dst t uw
      | none => .unreachable
    | .coreCall op ops dst t uw => .coreCall op (ops.map (genOp cs)) dst t uw
    | term => term

/-- Block `i` of the other body. -/
@[expose] noncomputable def genBlock (T : List Part) (cs : List Cls)
    (n i : Nat) (bb : BasicBlock) : BasicBlock where
  statements := bb.statements.map (genStmt cs)
  terminator := genTerm T cs n i bb.terminator
  cleanup := bb.cleanup

@[expose] noncomputable def genBlocks (T : List Part) (cs : List Cls)
    (n : Nat) : Nat → List BasicBlock → List BasicBlock
  | _, [] => []
  | i, bb :: bbs => genBlock T cs n i bb :: genBlocks T cs n (i + 1) bbs

@[expose] def usizeTy : MirTy := .int .isize false

@[expose] def copyOf (k : LocalId) : Operand := .copy ⟨k, []⟩

/-- `next` for the range in local `j`, whose result goes to `dst`, before block
`t`. The blocks have the numbers from `n` on, and the locals from `z` on are
free. -/
@[expose] def rangeBlocks (n z : Nat) (j : LocalId) (dst : Place)
    (t : BasicBlockId) : List BasicBlock :=
  [{ statements := [
        .assign ⟨z, []⟩ (.use (.copy ⟨j, [.field 0 usizeTy]⟩)),
        .assign ⟨z + 1, []⟩ (.use (.copy ⟨j, [.field 1 usizeTy]⟩)),
        .assign ⟨z + 2, []⟩ (.binaryOp .lt (copyOf z) (copyOf (z + 1)))]
     terminator := .switchInt (copyOf (z + 2)) ⟨[(0, n + 2)], n + 1⟩ },
   { statements := [
        .assign ⟨z + 3, []⟩ (.binaryOp .add (copyOf z)
          (.constant ⟨usizeTy, .scalar 1⟩)),
        .assign ⟨j, []⟩ (.aggregateRange usizeTy (copyOf (z + 3))
          (copyOf (z + 1))),
        .assign dst (.aggregateOption 1 usizeTy (some (copyOf z)))]
     terminator := .goto t },
   { statements := [.assign dst (.aggregateOption 0 usizeTy none)]
     terminator := .goto t }]

/-- Entry `op` of the array in local `k`, which has `len` entries. The index is
checked. -/
@[expose] def entryBlocks (n z : Nat) (k : LocalId) (len : Nat) (op : Operand)
    (dst : Place) (t : BasicBlockId) (uw : UnwindAction) : List BasicBlock :=
  [{ statements := [
        .assign ⟨z, []⟩ (.use op),
        .assign ⟨z + 2, []⟩ (.binaryOp .lt (copyOf z)
          (.constant ⟨usizeTy, .scalar (BitVec.ofNat 128 len)⟩))]
     terminator := .assert (copyOf (z + 2)) true .boundsCheck (n + 1) uw },
   { statements := [.assign dst (.use (.copy ⟨k, [.index z]⟩))]
     terminator := .goto t },
   ⟨[], .unreachable, false⟩]

/-- The new blocks for one block. Most blocks need none. -/
@[expose] noncomputable def newBlocks (cs : List Cls) (n z i : Nat)
    (bb : BasicBlock) : List BasicBlock :=
  match siteOf cs bb.terminator with
  | some (.next j dst t) => rangeBlocks (n + 3 * i) z j dst t
  | some (.entry k len op dst t uw) =>
    entryBlocks (n + 3 * i) z k len (genOp cs op) dst t uw
  | none =>
    [⟨[], .unreachable, false⟩, ⟨[], .unreachable, false⟩,
      ⟨[], .unreachable, false⟩]

@[expose] noncomputable def allNew (cs : List Cls) (n z : Nat) :
    Nat → List BasicBlock → List BasicBlock
  | _, [] => []
  | i, bb :: bbs => newBlocks cs n z i bb ++ allNew cs n z (i + 1) bbs

/-- Whether the other body has new blocks. -/
@[expose] noncomputable def hasSite (cs : List Cls) (b : Body) : Bool :=
  b.basicBlocks.any (fun bb => (siteOf cs bb.terminator).isSome)

/-- The types of the locals of the other body. -/
@[expose] noncomputable def genLocals (cs : List Cls) (b : Body) : List MirTy :=
  genTys cs b.locals ++
    match hasSite cs b with
    | true => [usizeTy, usizeTy, .bool, usizeTy]
    | false => []

/-- `s` with `i` more characters at the end. -/
@[expose] noncomputable def longer (s : String) : Nat → String
  | 0 => s
  | i + 1 => (longer s i).push '#'

/-- The body for part `i`. The first one keeps its name. -/
@[expose] noncomputable def genBody (T : List Part) (i : Nat) (cs : List Cls)
    (b : Body) : Body :=
  { b with
    locals := genLocals cs b
    basicBlocks :=
      genBlocks T cs b.basicBlocks.length 0 b.basicBlocks ++
        match hasSite cs b with
        | true => allNew cs b.basicBlocks.length b.locals.length 0 b.basicBlocks
        | false => []
    identity := longer b.identity i }

@[expose] noncomputable def genBodies (T : List Part) (bodies : List Body) :
    Nat → List Part → List Body
  | _, [] => []
  | i, q :: qs =>
    match nth bodies q.id with
    | some b => genBody T i q.cs b :: genBodies T bodies (i + 1) qs
    | none => []

/-- The other program. It starts with the first part. -/
@[expose] noncomputable def genProg (p : Program) (T : List Part) : Program :=
  { p with bodies := genBodies T p.bodies 0 T, entryDefId := 0 }

/-! ## What must hold for the original -/

/-- Whether local `k` of type `t` may have the class `c` in a body with `argc`
parameters. -/
@[expose] noncomputable def okCls (cs : List Cls) (tys : List MirTy)
    (argc k : Nat) (c : Cls) (t : MirTy) : Bool :=
  match c with
  | .same => true
  | .own =>
    (Nat.blt 0 k && (isCellTy t && startsEmpty t)) &&
      match layoutOfTyV2 t with
      | some lay => Nat.blt 0 lay.size
      | none => true
  | .ref j =>
    Nat.blt argc k &&
      match pointee t with
      | none => false
      | some u =>
        match nth tys j with
        | none => false
        | some u' =>
          match nth cs j with
          | some .own => MirTy.beq u u'
          | some .same | some (.ref _) | some .val | some (.con _)
          | none => false
  | .val =>
    (Nat.blt 0 k && Nat.ble k argc) &&
      match pointee t with
      | some u => isCellTy u
      | none => false
  | .con u => (Nat.blt argc k && isCellTy u) && (pointee t).isSome

@[expose] noncomputable def okClasses (cs : List Cls) (tys : List MirTy)
    (argc : Nat) : Nat → List Cls → List MirTy → Bool
  | _, [], [] => true
  | k, c :: cs', t :: ts =>
    okCls cs tys argc k c t && okClasses cs tys argc (k + 1) cs' ts
  | _, [], _ :: _ | _, _ :: _, [] => false

/-- Whether block `t` is not a cleanup block. The proofs say nothing about
cleanup blocks. -/
@[expose] noncomputable def isLive (b : Body) (t : BasicBlockId) : Bool :=
  match nth b.basicBlocks t with
  | some bb => !bb.cleanup
  | none => false

/-- Whether both sides may write a result to `dst`. -/
@[expose] noncomputable def okDst (cs : List Cls) (dst : Place) : Bool :=
  match dst.projection with
  | [] =>
    match nth cs dst.localId with
    | some .same | some .own => true
    | some (.ref _) | some .val | some (.con _) | none => false
  | _ :: _ => false

/-- Whether local `k` refers to a slice with entries of type `e` that are the
entries of a constant array. -/
@[expose] noncomputable def okTable (cs : List Cls) (tys : List MirTy)
    (k : LocalId) (e : MirTy) : Bool :=
  match nth tys k, conOf cs k with
  | some t, some u =>
    match asSliceRef t, asIntArray u with
    | some (_, w, s), some (w', s', _) =>
      MirTy.beq e (.int w s) && MirTy.beq e (.int w' s')
    | some _, none | none, _ => false
  | some _, none | none, _ => false

/-- Whether both sides may read an entry of the array to which local `k` refers
for `dst`. The original writes a reference to the entry there. -/
@[expose] noncomputable def okEntry (cs : List Cls) (tys : List MirTy)
    (k : LocalId) (dst : Place) : Bool :=
  match dst.projection with
  | [] =>
    match conOf cs dst.localId with
    | some e => okTable cs tys k e
    | none => false
  | _ :: _ => false

/-- Whether a terminator of body `b` and `genTerm` of it do the same. -/
@[expose] noncomputable def okTerm (p : Program) (T : List Part)
    (cs : List Cls) (b : Body) (term : TerminatorKind) : Bool :=
  match siteOf cs term with
  | some (.next j dst t) =>
    (match nth cs j, nth b.locals j with
      | some .own, some u => MirTy.beq u rangeTy
      | some .own, none | some .same, _ | some (.ref _), _ | some .val, _
      | some (.con _), _ | none, _ => false) && (okDst cs dst && isLive b t)
  | some (.entry k len op dst t _) =>
    (okEntry cs b.locals k dst && Nat.blt len (Nat.pow 2 64)) &&
      (okOp cs b.locals op && isLive b t)
  | none =>
    match term with
    | .goto t => isLive b t
    | .switchInt op ts =>
      okOp cs b.locals op &&
        (isLive b ts.otherwise && ts.branches.all (fun x => isLive b x.2))
    | .assert c _ _ t uw =>
      okOp cs b.locals c && (unwindOk p.panicStrategy uw && isLive b t)
    | .call f ops dst (some t) uw =>
      match findPart cs f ops T 0, nth p.bodies f with
      | some i, some cb =>
        match nth T i with
        | some q =>
          (Nat.beq q.id f && okArgs cs b.locals ops
            ((q.cs.drop 1).take cb.argumentCount)) &&
            (!tyListHasDynV2 (paramTys cb) && (okDst cs dst &&
              (unwindOk p.panicStrategy uw && isLive b t)))
        | none => false
      | some _, none | none, _ => false
    | .coreCall op ops dst (some t) uw =>
      (okCore op && ops.all (okOp cs b.locals)) && (okDst cs dst &&
        (unwindOk p.panicStrategy uw && isLive b t))
    | .return_ | .unreachable => true
    | _ => false

/-- Whether the classes `cs` are right for body `b`. -/
@[expose] noncomputable def okBody (p : Program) (T : List Part)
    (cs : List Cls) (b : Body) : Bool :=
  (okClasses cs b.locals b.argumentCount 0 cs b.locals &&
    (b.vtables.isEmpty && isLive b 0)) &&
    b.basicBlocks.all (fun bb => bb.cleanup ||
      (bb.statements.all (okStmt cs b.locals (genLocals cs b)) &&
        okTerm p T cs b bb.terminator))

/-- Whether all parts are right. -/
@[expose] noncomputable def okProg (p : Program) (T : List Part) : Bool :=
  T.all (fun q => match nth p.bodies q.id with
    | some b => okBody p T q.cs b
    | none => false)

end Anneal.EquivV2.Direct
