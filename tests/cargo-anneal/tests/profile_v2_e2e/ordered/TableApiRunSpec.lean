-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiMir
import DispatchSpec

namespace TableApi
open Dispatch

-- Boolean equality keeps lookup through hundreds of live/dead updates
-- within the default recursion bound.
private def fastPut (s : Regs) (i : Nat) (v : Option Data) : Regs :=
  fun j => match Nat.beq i j with
  | true => v
  | false => s j

-- A value projection, not an aliasing judgment. Reborrows share the
-- projected handle. Services receive the handle at each call, including
-- after a seek, rather than a copy of the page store or cursor state.
private def selectField (v : Data) : List Scan.Projection → Option Data
  | [] => some v
  | .deref :: ps => selectField v ps
  | .field i :: ps => do
    let .fields xs := v | none
    selectField (← xs[i]?) ps
  | .variant i :: ps => do
    let .tagged j xs := v | none
    if i = j then selectField (.fields xs) ps else none
  | _ => none

private def load (s : Regs) (p : Scan.Place) : Option Data := do
  match p.parts with
  | [.deref, .index i] =>
    let .bytes bs ← s p.slot | none
    let .word j ← s i | none
    return .word (← bs[j]?).toNat
  | _ => selectField (← s p.slot) p.parts

private def arg (s : Regs) : Scan.Arg → Option Data
  | .copy p | .move p => load s p
  | .bits n => some (.word n)
  | .unit | .text | .someFn => some unit
  | _ => none

private def args (s : Regs) : List Scan.Arg → Option (List Data)
  | [] => some []
  | x :: xs => do return (← arg s x) :: (← args s xs)

private def expression (s : Regs) : Scan.Expr → Option Data
  | .use a _ => arg s a
  | .borrow p _ => load s p
  | .discr p => do
    let .tagged i _ ← load s p | none
    return .word i
  | .aggregate none xs => do return .fields (← args s xs)
  | .aggregate (some i) xs => do return .tagged i (← args s xs)
  | .len a => do
    let .bytes bs ← arg s a | none
    return .word bs.length
  | .binary .ne a (.bits 1) => do
    match ← arg s a with
    | .test p => return .test (¬p)
    | .word 0 => return .word 1
    | .word 1 => return .word 0
    | _ => none
  | .binary op a b => do
    let .word i ← arg s a | none
    let .word j ← arg s b | none
    match op with
    | .eq => return .test (i = j)
    | .ne => return .test (i ≠ j)
    | .div => if j = 2 then return .word (i / 2) else none
    | .lt => return .test (i < j)
    | .gt => return .test (j < i)
    | .add => return .fields [.word (i + j), .test (2 ^ 64 ≤ i + j)]
    | .sub => return .fields [.word (i - j), .test (i < j)]
    | _ => none
  | _ => none

-- A write through a reborrow is recorded in that handle's projected
-- local. Visibility to the caller or a subsequent service is a separate
-- transition, not an implicit heap operation in this interpreter.
private def store (s : Regs) (p : Scan.Place) (v : Data) : Option Regs := do
  let old ← s p.slot
  let value ← match p.parts with
    | [] | [.deref] => some v
    | [.deref, .field j] | [.field j] => do
      let .fields xs := old | none
      let _ ← xs[j]?
      some (Data.fields (xs.set j v))
    | [.deref, .field i, .field j] => do
      let .fields xs := old | none
      let .fields ys ← xs[i]? | none
      let _ ← ys[j]?
      some (Data.fields (xs.set i (.fields (ys.set j v))))
    | _ => none
  return fastPut s p.slot (some value)

-- A temporary loan records a returned alias or a pending reborrow.
-- Only a matching subsequent use can commit. A pause or symbolic
-- branch cannot resume with an outstanding loan silently discarded.
private abbrev Loan := Option (Nat × Scan.Place)

private def lend (ss : List Scan.Statement) (xs : List Scan.Arg) (vs : List Data)
    (dst : Nat) : Option Loan := do
  let [.move ⟨arg, []⟩, .move ⟨d, []⟩] := xs | none
  let .assign ⟨i, []⟩ _ :: .live j :: .assign ⟨k, []⟩ (.borrow ⟨owner, [.deref]⟩ true) :: _ :=
    ss.reverse | none
  if arg ≠ k || i ≠ d || j ≠ d then none else
    match vs with
    | [_, .tagged 0 []] => some (some (dst, ⟨owner, [.deref, .field 1]⟩))
    | [_, .tagged 1 []] => some (some (dst, ⟨owner, [.deref, .field 2]⟩))
    | _ => none

private def exchange (s : Regs) (loan : Loan) (ss : List Scan.Statement)
    (xs : List Scan.Arg) (vs : List Data) : Option Regs := do
  let some (src, p) := loan | none
  let [.move ⟨i, []⟩, _] := xs | none
  let [_, v] := vs | none
  let origin := ss.any fun st => match st with
    | .assign ⟨j, []⟩ (.borrow ⟨k, [.deref]⟩ true) => i == j && src == k
    | _ => false
  if origin then store s p v else none

-- park borrows the payload of the live variant. Follow that loan
-- across the read-only calls that select the bound and pin the page.
private def borrowLive (loan : Loan) (ss : List Scan.Statement) : Option Loan := do
  let some (src, dst) := loan | none
  let .live _ :: .assign ⟨i, []⟩ (.borrow ⟨k, [.deref, .variant 2, .field 0]⟩ true) :: _ :=
    ss | none
  if src = k then some (some (i, dst)) else none

private def writePlace (loan : Loan) (s : Regs) (p : Scan.Place) (v : Data) :=
  match loan, p.parts with
  | some (i, dst), [.deref] => do
    let r ← store s p v
    if i = p.slot then store r dst v else some r
  | _, _ => store s p v

private def statements (loan : Loan) (s : Regs) : List Scan.Statement → Option Regs
  | [] => some s
  | .assign ⟨i, []⟩ x :: rest => do
    let v ← expression s x
    statements loan (fastPut s i (some v)) rest
  | .assign p x :: rest => do
    statements loan (← writePlace loan s p (← expression s x)) rest
  | .live i :: rest | .dead i :: rest => statements loan (fastPut s i none) rest
  | .mention _ :: rest => statements loan s rest

private def forgetGuard (g : Loan) (i : Nat) : Loan :=
  g.filter fun (alias, owner) => i != alias && i != owner.slot

-- The guard first borrows its entry enum, then reborrows the leaf
-- lease inside that variant. Record the path from self to the lease.
private def guardBorrow (g : Loan) : Scan.Statement → Loan
  | .assign ⟨i, []⟩ (.borrow ⟨1, [.deref, .field 0]⟩ true) =>
    some (i, ⟨1, [.deref, .field 0]⟩)
  | .assign ⟨i, []⟩ (.borrow ⟨k, [.deref, .variant 0, .field 0]⟩ true) =>
    match g with
    | some (src, ⟨1, [.deref, .field 0]⟩) =>
      if src = k then some (i, ⟨1, [.deref, .field 0, .variant 0, .field 0]⟩)
      else forgetGuard g i
    | _ => forgetGuard g i
  | .assign ⟨i, []⟩ _ | .live i | .dead i => forgetGuard g i
  | .assign ⟨1, _⟩ _ => none
  | _ => g

private def writeGuard (g : Loan) (s : Regs) (p : Scan.Place) : Option Regs :=
  match g, p.parts with
  | some (i, ⟨1, [.deref, .field 0, .variant 0, .field 0]⟩), [.deref, .field _] => do
    if i ≠ p.slot then some s else
      let .fields [.tagged 0 [_, idx], tree, width] ← s 1 | none
      let lease ← s i
      return fastPut s 1 (some (.fields [.tagged 0 [lease, idx], tree, width]))
  | _, _ => some s

private def guardStatements : Loan → Regs → List Scan.Statement →
    Option (Regs × Loan)
  | guard, s, [] => some (s, guard)
  | guard, s, st :: rest => do
    let r ← match st with
      | .assign ⟨i, []⟩ x => some (fastPut s i (some (← expression s x)))
      | .assign p x => writeGuard guard (← store s p (← expression s x)) p
      | .live i | .dead i => some (fastPut s i none)
      | .mention _ => some s
    guardStatements (guardBorrow guard st) r rest

-- The projected take and clear sites borrow a field, possibly reborrowing it
-- immediately before the call. Clear the original field, not just the
-- temporary. In particular editCursor checks the now empty insert_run.
-- Reject any other shape rather than silently treating take as a read.
private def taken (loan : Loan) (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (old : Data) : Option Regs := do
  let [.move ⟨i, []⟩] := xs | none
  let .assign ⟨j, []⟩ (.borrow p true) :: more := ss.reverse | none
  if i ≠ j then none else
    let dst ← match p.parts with
      | [.deref] => do
        let .assign ⟨k, []⟩ (.borrow q true) :: _ := more | none
        if k = p.slot then some q else none
      | _ => some p
    let clear ← match old with
      | .tagged 0 [] | .tagged 1 [_] => some (Data.tagged 0 [])
      | .vector _ => some (Data.vector [])
      | .fields [_, _, _, _, _, _] => some (Data.fields [.tagged 0 [], .vector [],
          .word 0, .word 0, .tagged 0 [], .tagged 0 []])
      | _ => none
    let r ← store s dst clear
    match loan with
    | none => some r
    | some (src, place) =>
      if src = dst.slot then store r place (.tagged 2 [← r src]) else none

-- Only calls across the projection boundary consume replies. Rebuild
-- their arguments from the executing frame, in order. Recording both
-- the arguments and the result catches, for instance, a resolver
-- error followed by an extra clone or a seek to the wrong endpoint.
structure Event where
  service : Service
  inputs : List Data
  result : Data

structure State where
  replies : List Data
  past : List Event

abbrev Answer := Option (Data × State)
abbrev Invoke := Method → List Data → State → Answer

private def service (s : State) (op : Service) (vs : List Data) : Answer :=
  match op, vs with
  | .borrow, [x] | .deref, [x] | .vecMut, [x] | .arrayRef, [x] | .slice, [x]
  | .boundRef, [x] | .toVec, [x] | .residual, [x]
  | .optionRef, [x] | .optionMut, [x] | .take, [x] | .intoIter, [x] | .collect, [x]
    => some (x, s)
  | .clearVec, [.vector _] => some (unit, s)
  | .isSome, [.tagged 0 []] | .isErr, [.tagged 0 [_]] => some (.word 0, s)
  | .isSome, [.tagged 1 [_]] | .isErr, [.tagged 1 [_]] => some (.word 1, s)
  | .optionUnwrap, [.tagged 1 [x]] | .resultUnwrap, [.tagged 0 [x]] => some (x, s)
  | .optBranch, [.tagged 0 []] => some (.tagged 1 [.tagged 0 []], s)
  | .optBranch, [.tagged 1 [x]] => some (.tagged 0 [x], s)
  | .resultAnd, [.tagged 0 [_], r] => some (r, s)
  | .resultAnd, [.tagged 1 [e], _] => some (.tagged 1 [e], s)
  | .transpose, [.tagged 0 [.tagged 0 []]] => some (.tagged 0 [], s)
  | .transpose, [.tagged 0 [.tagged 1 [x]]] => some (.tagged 1 [.tagged 0 [x]], s)
  | .transpose, [.tagged 1 [e]] => some (.tagged 1 [.tagged 1 [e]], s)
  | .stateEq, [.tagged a [], .tagged b []] => some (.word (if a = b then 1 else 0), s)
  | .stateNe, [.tagged a [], .tagged b []] => some (.word (if a = b then 0 else 1), s)
  | .opposite, [.tagged 0 []] => some (.tagged 1 [], s)
  | .opposite, [.tagged 1 []] => some (.tagged 0 [], s)
  | .boundSlice, [x, .fields []] | .replace, [x, _] | .cloneBound, [x] => some (x, s)
  | .rev, [x] => some (.fields [x], s)
  | .isNone, [.tagged 0 []] | .vecEmpty, [.vector []] => some (.word 1, s)
  | .isNone, [.tagged 1 [_]] | .vecEmpty, [.vector (_ :: _)] => some (.word 0, s)
  | .expect, [.tagged 1 [x], .fields []] => some (x, s)
  | .initial, [] => some (.fields [.tagged 0 [], .vector [], .word 0,
      .word 0, .tagged 0 [], .tagged 0 []], s)
  | .fullStart, [.fields []] | .fullEnd, [.fields []] => some (.tagged 2 [], s)
  | .cloneRange, [span] => some (span, s)
  | .isOk, [.tagged 0 [_]] => some (.word 1, s)
  | .isOk, [.tagged 1 [_]] => some (.word 0, s)
  | .unitBytes, [.fields []] => some (.bytes [], s)
  | .unitWidth, [] => some (.column (some 0), s)
  | .initializeBytes, [.bytes _] => some (unit, s)
  | .viewBytes, [x@(.bytes _)] => some (x, s)
  | .concatEntry, [.fields [.bytes key, .bytes value]] => some (.bytes (key ++ value), s)
  | .entryPrefix, [.bytes bytes, .fields [.word n]] => some (.bytes (bytes.take n), s)
  | .entrySuffix, [.bytes bytes, .fields [.word n]] => some (.bytes (bytes.drop n), s)
  | .pairStart, [.fields [a, _]] => some (a, s)
  | .pairEnd, [.fields [_, b]] => some (b, s)
  | .halfStart, [.fields [a, _]] => some (.tagged 0 [a], s)
  | .halfEnd, [.fields [_, b]] => some (.tagged 1 [b], s)
  | .lifetime, [] => some (unit, s)
  | .branch, [.tagged 0 [x]] => some (.tagged 0 [x], s)
  | .branch, [.tagged 1 [e]] => some (.tagged 1 [.tagged 1 [e]], s)
  | .encode, [.word n] => some (.bytes (Spec.little 8 n), s)
  | .encode, [.bytes bs] => some (.bytes bs, s)
  | .length, [.bytes bs] => some (.word bs.length, s)
  | .allNext, _ | .allPages, _ | .appendKey, _ | .asInline, _
  | .copyLeaf, _ | .findKey, _ | .freeMember, _ | .grantPage, _
  | .groupErase, _ | .groupGet, _ | .groupInsertInner, _ | .groupPut, _
  | .groupRange, _ | .groupRemoveInner, _ | .keyLength, _
  | .leafBuilder, _ | .leafLength, _ | .leafPosition, _ | .makeInline, _
  | .makeSubtree, _ | .memberHeader, _ | .memberRoot, _ | .memberTree, _
  | .mutNumber, _ | .pageMut, _ | .pageSize, _ | .requiredBytes, _
  | .shortCount, _ | .sliceMut, _ | .wrapGroup, _ | .zeros, _
  | .entryLookup, _ | .entryBorrowMut, _ | .entryReserve, _ | .entryPut, _ | .entryErase, _
  | .entryDefault, _ | .entryDefaultAtKey, _ | .entryModify, _ | .ownedMessage, _
  | .canReplace, _ | .decodeEntry, _ | .entryLeaf, _ | .entryLeafMut, _
  | .readLeafEntry, _ | .rebuildValue, _ | .replaceValue, _ | .valueOffset, _
  | .accessor, _ | .activate, _ | .applyPending, _ | .arm, _ | .below, _
  | .boundsEmpty, _ | .boxBack, _ | .boxNext, _ | .buffered, _
  | .cloneAllocator, _ | .closeLeaf, _ | .collection, _ | .cursorFinish, _
  | .cursorPoisoned, _ | .deferPage, _ | .disarm, _ | .discard, _ | .drain, _
  | .drainFreed, _ | .drainNext, _ | .dropBox, _ | .dropValue, _
  | .editPoisoned, _ | .endMut, _ | .endRef, _ | .entryAt, _ | .eraseByKey, _
  | .extendLeaf, _ | .extractClose, _ | .extractNext, _ | .extractNextBack, _
  | .finishCursor, _ | .finishRemovals, _ | .fixed, _ | .flushEnd, _
  | .flushInsert, _ | .guardOwned, _ | .harvestNext, _ | .harvestPrev, _
  | .inlineBack, _ | .inlineKey, _ | .inlineNext, _ | .innerStep, _
  | .inspectNext, _ | .inspectPrev, _ | .intoState, _ | .keepBounds, _
  | .keepHelper, _ | .keyAt, _ | .keyBytes, _ | .keyOf, _ | .keyRef, _
  | .lock, _ | .matchesPage, _ | .moveRight, _ | .multiBack, _
  | .multiNext, _ | .number, _ | .outerBack, _ | .outerNext, _
  | .keyData, _ | .boundaryKey, _ | .arcView, _ | .inlineRange, _ | .sliceIndex, _
  | .pairCount, _ | .signedIndex, _ | .inlineCount, _ | .closedTracker, _
  | .newArc, _ | .newBox, _ | .collectionValue, _ | .collectionType, _
  | .collectionRoot, _ | .collectionSize, _ | .membersFromBounds, _ | .newLeafKeys, _
  | .pushBack, _ | .pushFront, _ | .reservePairs, _ | .reserveData, _ | .iterLength, _
  | .rangeNext, _ | .valueOf, _ | .pairLength, _ | .bufferFront, _ | .storePair, _
  | .pageBytes, _ | .pageNext, _ | .park, _ | .parkBound, _ | .peekRight, _
  | .poison, _ | .predicate, _ | .proceed, _ | .rangePoisoned, _
  | .resolveBatch, _ | .retainScan, _ | .retreat, _ | .seekEnd, _
  | .sideNext, _ | .sound, _ | .splice, _ | .spliceRun, _ | .taint, _
  | .toArc, _ | .tryFree, _ | .tryIndex, _ | .valueRef, _
  | .cloneTx, _ | .clonePage, _ | .transaction, _ | .resolver, _
  | .get, _ | .first, _ | .last, _ | .len, _ | .fresh, _ | .range, _
  | .front, _ | .back, _ | .guard, _
  | .cloneResolver, _ | .newCursor, _ | .position, _ | .stepNext, _ | .stepPrev, _
  | .peekNext, _ | .peekPrev, _ | .newMut, _ | .seek, _ | .removeNext, _
  | .removePrev, _ | .merge, _ | .validate, _ | .newEdit, _ | .delete, _
  | .insert, _ | .width, _ | .adjacent, _ | .pending, _ | .getPage, _ | .descend, _
  | .makePath, _ | .mapParts, _ | .hasEntry, _ | .ensureRow, _ | .popLeaf, _ | .eraseSlot, _
  | .commitEdit, _ | .revNext, _ | .repair, _ => do
    let x :: xs := s.replies | none
    return (x, ⟨xs, ⟨op, vs, x⟩ :: s.past⟩)
  | _, _ => none

-- The FnOnce type determines the closure body. The frame receives its
-- actual environment and the payload only on the selected variant.
private def mapped (f : Invoke) (m : Method) (tag : Nat) (env x : Data)
    (s : State) : Answer := do
  let (v, t) ← f m [env, x] s
  return (.tagged tag [v], t)

private def invoke (f : Invoke) (s : State) : Site → List Data → Answer
  | .service op, vs => service s op vs
  | .invoke m, vs => f m vs s
  | .callOnce m, [env, .fields [x]] => f m [env, x] s
  | .mapOr _, [.tagged 0 [], fallback, _] => some (fallback, s)
  | .mapOr m, [.tagged 1 [x], _, env] => f m [env, x] s
  | .mapFunction _, [.tagged 0 [], .fields []] => some (.tagged 0 [], s)
  | .mapFunction m, [.tagged 1 [x], .fields []] => do
    let (v, t) ← f m [x] s
    return (.tagged 1 [v], t)
  | .mapOption _, [.tagged 0 [], _] => some (.tagged 0 [], s)
  | .mapOption m, [.tagged 1 [x], env] => mapped f m 1 env x s
  | .okOrElse _, [.tagged 1 [x], _] => some (.tagged 0 [x], s)
  | .okOrElse m, [.tagged 0 [], env] => do
    let (error, t) ← f m [env] s
    return (.tagged 1 [error], t)
  | .mapResult m, [.tagged 0 [x], env] => mapped f m 0 env x s
  | .bindResult m, [.tagged 0 [x], env] => f m [env, x] s
  | .mapResult _, [.tagged 1 [e], _] | .bindResult _, [.tagged 1 [e], _] =>
    some (.tagged 1 [e], s)
  | .mapBound _, [.tagged 2 [], _] => some (.tagged 2 [], s)
  | .mapBound m, [.tagged 0 [x], env] => mapped f m 0 env x s
  | .mapBound m, [.tagged 1 [x], env] => mapped f m 1 env x s
  | _, _ => none

private def branch (v fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (test, next) :: rest => if v = test then next else branch v fallback rest

-- A split mutable call carries its return and updated loan together.
-- Recover the actual destination of the borrow, not just its old value:
-- Drop reads close_failed *after* close and advance can latch an error
-- after the inner call has already closed the range. The function item
-- following the receiver in advance is constructed after that borrow.
private def receive (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (slot : Nat) (reply : Data) : Option (Data × Regs) := do
  let .fields [v, receiver] := reply | none
  let .move ⟨i, []⟩ ← xs[slot]? | none
  let site ← match ss.reverse with
    | .assign ⟨j, []⟩ (.aggregate none []) :: .live k ::
        .assign ⟨a, []⟩ (.use (.copy _) _) :: .live b :: src :: _ =>
      if j = k && a = b then some src else none
    | .assign ⟨j, []⟩ (.aggregate _ []) :: .live k :: a :: _ =>
      if j = k then some a else none
    | a :: _ => some a
    | [] => none
  let .assign ⟨j, []⟩ (.borrow p true) := site | none
  if i ≠ j then none else
    -- keepBounds takes a reborrow of a fresh bool, not a field of
    -- the receiver. Propagate its update into the guard's own frame.
    let target ← match p.parts, ss.reverse with
      | [.deref], _ :: .assign ⟨k, []⟩ (.borrow q true) :: _ =>
        if k = p.slot then some q else none
      | _, _ => some p
    return (v, ← store s target receiver)

-- The first argument to retain_scan is a reborrow, followed by the
-- two bounds and a separate mutable predicate. Trace the moved local
-- to its last definition; a storage boundary invalidates that origin.
private def origin (i : Nat) : List Scan.Statement → Option (Scan.Place × List Scan.Statement)
  | [] => none
  | .assign ⟨k, []⟩ (.borrow p true) :: rest =>
    if i = k then some (p, rest) else origin i rest
  | .assign p _ :: rest => if i = p.slot then none else origin i rest
  | .live k :: rest | .dead k :: rest => if i = k then none else origin i rest
  | .mention _ :: rest => origin i rest

-- as_mut followed by unwrap borrows the enclosed iterator, not a
-- snapshot of its payload. Only the inline variant embeds its window;
-- the boxed variant keeps a stable handle to the Scan.Driver state.
private def memberLoan (ss : List Scan.Statement) (xs : List Scan.Arg) (dst : Nat) :
    Option Loan := do
  let [.move ⟨i, []⟩] := xs | none
  let (p, _) ← origin i ss.reverse
  let [.deref, .field 0] := p.parts | none
  return some (dst, p)

private def unwrapped (xs : List Scan.Arg) (loan : Loan) (dst : Nat) : Option Loan :=
  match loan, xs with
  | none, _ => some none
  | some (i, p), [.move ⟨j, []⟩] => if i = j then some (some (dst, p)) else none
  | _, _ => none

private def memberBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let some (src, p) := loan | none
  let [.move ⟨i, []⟩] := xs | none
  let (⟨j, [.deref]⟩, rest) ← origin i ss.reverse | none
  let (⟨k, [.deref, .variant 1, .field 0]⟩, _) ← origin j rest | none
  if k ≠ src then none else
    let .fields [out, window] := reply | none
    return (out, ← store s p (.tagged 1 [.tagged 1 [window]]))

private def scanning (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (reply : Data) : Option (Data × Regs) := do
  let .move ⟨i, []⟩ :: _ := xs | none
  let (⟨k, [.deref]⟩, rest) ← origin i ss.reverse | none
  let (target, _) ← origin k rest
  let .fields [v, next] := reply | none
  return (v, ← store s target next)

-- Keep the root slot and the local release vector distinct. Pop lends
-- field four of its tree; retain_in_helper instead lends its fifth
-- argument. Only the latter builds a concrete editor in this frame.
private def retainLoan (ss : List Scan.Statement) (xs : List Scan.Arg) (dst : Nat) :
    Option Loan := do
  let [.move ⟨i, []⟩, _, .move ⟨j, []⟩, _] := xs | none
  let (⟨k, [.deref]⟩, rest) ← origin j ss.reverse | none
  if k ≠ 5 then
    let (⟨1, [.deref, .field 4]⟩, _) ← origin k rest | none
    return none
  else
    let (⟨n, [.deref]⟩, more) ← origin i rest | none
    let (root, _) ← origin n more
    let [.deref, .field 2] := root.parts | none
    return some (dst, root)

-- The poison check observes the editor after any best-effort cleanup.
-- Write its final loans through before the editor local goes dead.
private def retainBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) : Option Regs := do
  let some (editor, p) := loan | none
  let [.move ⟨i, []⟩] := xs | none
  let .assign ⟨j, []⟩ (.borrow ⟨k, []⟩ false) :: _ := ss.reverse | none
  if i ≠ j || editor ≠ k then none else
    let .fields [root, _, .vector pages, _, _, _, _, _] ← s editor | none
    store (← store s p root) ⟨5, [.deref]⟩ (.vector pages)

-- The reborrow of self precedes both bound conversions; the local
-- vector and poison flag are reborrowed in the helper's call block.
private def kept (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let .fields [v, lost, account, .vector pages] := reply | none
  let some (src, target) := loan | none
  let [.move ⟨i, []⟩, _, _, _, .move ⟨j, []⟩, _] := xs | none
  if i ≠ src then none else
    let (⟨k, [.deref]⟩, more) ← origin j ss.reverse | none
    let (queue, _) ← origin k more
    let (_, r) ← receive s ss xs 5 (.fields [v, lost])
    return (v, ← store (← store r target account) queue (.vector pages))

private def keepBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (reply : Data) : Option (Data × Regs) := do
  let .fields [v, lost, account] := reply | none
  let .move ⟨i, []⟩ :: _ := xs | none
  let (p, _) ← origin i ss.reverse
  let (_, r) ← receive s ss xs 4 (.fields [v, lost])
  return (v, ← store r p account)

private def outerBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (reply : Data) : Option (Data × Regs) := do
  let .fields [v, next] := reply | none
  let .move ⟨i, []⟩ :: _ := xs | none
  let (p, _) ← origin i ss.reverse
  return (v, ← store s p next)

-- mutate_helper returns a helper borrowing the editor's root and free
-- list. The call to splice_insert_run then reborrows the helper. The
-- post-call values are supplied by the native splice contract; the
-- projected editor must see them before any re-seek or error cleanup.
private def lendEditor (ss : List Scan.Statement) (xs : List Scan.Arg) (dst : Nat) :
    Option Loan := do
  let [.move ⟨i, []⟩] := xs | none
  let (p, _) ← origin i ss.reverse
  return some (dst, p)

private def spliceBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let some (helper, editor) := loan | none
  let .move ⟨i, []⟩ :: _ := xs | none
  let (⟨j, []⟩, _) ← origin i ss.reverse | none
  if j ≠ helper then none else
    let .fields [out, root, .vector pages] := reply | none
    let .fields [_, alloc, .vector _, log, st, a, b, c] ← load s editor | none
    let next := Data.fields [root, alloc, .vector pages, log, st, a, b, c]
    return (out, ← store s editor next)

-- flush_insert_run takes the exclusive borrow of self before deref of
-- the saved key. Both the before-key and after-key paths use that loan.
private def seekLoan : List Scan.Statement → Loan
  | [] => none
  | .assign ⟨i, []⟩ (.borrow ⟨j, [.deref]⟩ true) :: _ => some (i, ⟨j, [.deref]⟩)
  | _ :: rest => seekLoan rest

-- A seek called on a reborrow of self or a local editor returns its
-- new image. Only the pop wrappers use the separate opaque handle.
private def seeking (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let [.move ⟨i, []⟩, .move ⟨k, []⟩] := xs | none
  let commit := fun p => do
    let .fields [v, next] := reply | none
    return (v, ← store s p next)
  match origin i ss.reverse, ss.reverse, loan with
  | some (⟨_, []⟩, _), .assign _ (.aggregate (some _) []) :: _, none => some (reply, s)
  | none, .dead _ :: .assign ⟨j, []⟩ (.aggregate (some _) [_]) :: _, some (src, p) =>
    if j = k && src = i then commit p else none
  | some (p, _), _, none => commit p
  | _, _, _ => none

-- A direction is normally evaluated in the same block as the loan.
-- activate instead computes opposite() in between. Retain the borrowed
-- place across that call, then check the actual receiver of park.
private def oppositeLoan (ss : List Scan.Statement) (dst : Nat) : Option Loan := do
  let _ :: .live _ :: .live i :: .assign ⟨j, []⟩ (.borrow p true) :: _ := ss.reverse | none
  if i = dst then return some (j, p) else none

private def directed (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let .fields [out, receiver] := reply | none
  let [.move ⟨i, []⟩, .move ⟨d, []⟩] := xs | none
  let (j, target) ← match loan with
    | some x => some x
    | none => do
      -- The two additional assignments in resolve_batch clear drop flags.
      let .assign ⟨k, []⟩ _ :: more := ss.reverse | none
      if k ≠ d then none else
        match more with
        | .live _ :: .assign ⟨j, []⟩ (.borrow p true) :: _
        | .assign _ (.use (.bits 0) _) :: .assign _ (.use (.bits 0) _) ::
          .live _ :: .assign ⟨j, []⟩ (.borrow p true) :: _ => some (j, p)
        | _ => none
  if i ≠ j then none else return (out, ← store s target receiver)

-- with_cursor borrows the tree and takes the detached state before
-- constructing its editor. Follow the tree borrow across the take and
-- constructor, then back out of the closure on both return edges.
private def treeLoan (ss : List Scan.Statement) : Loan :=
  match ss.reverse with
  | _ :: .assign _ (.borrow ⟨a, [.deref, .field 1]⟩ true) :: .live _ :: .live _ :: .live _ ::
    .assign ⟨i, []⟩ (.borrow ⟨b, [.deref, .field 0]⟩ true) :: _ =>
    if a = b then some (i, ⟨b, [.deref, .field 0]⟩) else none
  | _ => none

-- The range lends its tree directly in with_live_cursor. with_cursor
-- instead created the borrow before taking the state. seek_end uses a
-- fresh editor and has no mutating callback.
private def editorLoan (ss : List Scan.Statement) (xs : List Scan.Arg) (loan : Loan)
    (dst : Nat) : Option Loan := do
  let [.move ⟨i, []⟩, _] := xs | none
  match loan with
  | some (src, p) => if src = i then return some (dst, p) else none
  | none =>
    if ss.isEmpty then return none
    let (p, _) ← origin i ss.reverse
    let [.deref, .field 0] := p.parts | none
    return some (dst, p)

private def installTree (s : Regs) (p : Scan.Place) (root : Data) (freed : List Data) :
    Option Regs := do
  let .fields [_, alloc, log, list, .vector _, a, b] ← load s p | none
  store s p (.fields [root, alloc, log, list, .vector freed, a, b])

-- resolve_batch takes both loans through the nested tree. Confirm the
-- receiver of each reborrow and that the copied &mut root slot and
-- release vector have the same owner. The ordinary table and editor
-- constructors borrow fields one level higher, not a nested tree.
private def batchLoan (ss : List Scan.Statement) (xs : List Scan.Arg) (dst : Nat) : Loan := do
  let [.move ⟨i, []⟩, _, .move ⟨j, []⟩, _] := xs | none
  let (⟨n, [.deref]⟩, rest) ← origin j ss.reverse | none
  let (⟨t, [.deref, .field 0, .field 4]⟩, more) ← origin n rest | none
  let (⟨m, [.deref]⟩, older) ← origin i more | none
  let (⟨k, [.deref]⟩, before) ← origin m older | none
  let .assign ⟨r, []⟩ (.use (.copy ⟨u, [.deref, .field 0, .field 0]⟩) false) :: _ :=
    before | none
  if r = k && t = u then return (dst, ⟨u, [.deref, .field 0]⟩) else none

private def eraseBack (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let some (helper, target) := loan | none
  let .move ⟨i, []⟩ :: _ := xs | none
  let (⟨j, []⟩, _) ← origin i ss.reverse | none
  if j ≠ helper then none else
    let .fields [v, root, .vector pages] := reply | none
    return (v, ← installTree s target root pages)

private def treeBack (s : Regs) (loan : Loan) (editor : Scan.Place) (v : Data) : Option Regs := do
  let r ← store s editor v
  match loan with
  | none => return r
  | some (src, p) =>
    if src ≠ editor.slot then none else
      let .fields [root, _, .vector freed, _, _, _, _, _] := v | none
      installTree r p root freed

-- drain(..) owns the old elements, not a second copy of the vector.
private def drained (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg) : Option Regs := do
  let [.move ⟨i, []⟩, _] := xs | none
  let (p, _) ← origin i ss.reverse
  store s p (.vector [])

-- Both kinds of mutable cursor pass their concrete tree to drain_freed.
-- Observe the new queue at the call and clear it before the next step.
private def releaseQueue (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg) :
    Option Regs := do
  let [.move ⟨i, []⟩] := xs | none
  let (p, _) ← origin i ss.reverse
  let [.deref, .field 0] := p.parts | none
  let .fields [root, _, _, _, _, _, _] ← load s p | none
  installTree s p root []

-- with_live_cursor calls FnOnce with a one-element tuple containing
-- a reborrow. Restore the editor at the *original* borrow before the
-- caller moves it into into_state, even when the callback failed.
private def callback (s : Regs) (ss : List Scan.Statement) (xs : List Scan.Arg)
    (loan : Loan) (reply : Data) : Option (Data × Regs) := do
  let .fields [out, editor] := reply | none
  let [_, .move ⟨argSlot, []⟩] := xs | none
  let .assign ⟨i, []⟩ (.aggregate none [.move ⟨j, []⟩]) ::
      .assign ⟨k, []⟩ (.borrow ⟨l, [.deref]⟩ true) ::
      .assign ⟨m, []⟩ (.borrow p true) :: _ := ss.reverse | none
  if argSlot = i && j = k && l = m then return (out, ← treeBack s loan p editor) else none

-- A deterministic segment stops at a symbolic comparison, return or
-- block boundary. Only an actual return can close a path. In particular
-- finite iteration below must reach the exit, not just consume a budget.
inductive Stop where
  | exit (v : Data) (locals : Regs) (state : State)
  | pause (pc : Nat) (locals : Regs) (state : State)
  | test (p : Prop) (yes no : Option Nat) (locals : Regs) (state : State)

-- The larger multimap bodies have almost 300 blocks. Skip eight at
-- a time to keep lookup within the kernel's reduction depth.
private def blockAt : List Block → Nat → Option Block
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: bs, i + 8 => blockAt bs i
  | bs, i => bs[i]?

private def segmentFrom (f : Invoke) (code : List Block) :
    Nat → Loan → Nat → Regs → State → Option Stop
  | 0, loan, pc, s, t => if loan.isSome then none else some (.pause pc s t)
  | n + 1, loan, pc, s, t => do
    let b ← blockAt code pc
    let r ← statements loan s b.statements
    match b.exit with
    | .done => return .exit (← r 0) r t
    | .jump next => segmentFrom f code n loan next r t
    | .drop _ _ next => segmentFrom f code n loan next r t
    | .switch a cases fallback =>
      match ← arg r a with
      | .word v => segmentFrom f code n loan (branch v fallback cases) r t
      | .test p =>
        if loan.isSome then none else
        return .test p (some (branch 1 fallback cases)) (some (branch 0 fallback cases)) r t
      | _ => none
    | .call site xs dst next =>
      let inputs ← args r xs
      let (v, u) ← invoke f t site inputs
      let (value, post) ← match site with
        | .service .groupInsertInner | .service .groupRemoveInner => do
          -- The guard wrapper reborrows self before moving key and value.
          let [.move ⟨i, []⟩, _, _] := xs | none
          let (⟨1, [.deref]⟩, _) ← origin i b.statements.reverse | none
          let .fields [result, receiver] := v | none
          some (result, fastPut r 1 (some receiver))
        | .service .deferPage => do
          -- A local Vec::push updates the borrowed vector. Other
          -- deferrals use a shared queue behind a lock.
          match loan with
          | none => some (v, r)
          | some (slot, p) =>
            let [.move ⟨i, []⟩, _] := xs | none
            let [.vector ps, x] := inputs | none
            if i = slot then (store r p (.vector (ps ++ [x]))).map (v, ·)
            else none
        | .service .replace => (exchange r loan b.statements xs inputs).map (v, ·)
        | .service .take => (taken loan r b.statements xs v).map (v, ·)
        | .service .clearVec =>
          (taken none r b.statements xs (.vector [])).map (v, ·)
        | .service .park | .service .activate | .service .applyPending
        | .service .flushEnd => directed r b.statements xs loan v
        | .callOnce .finishCursorMap | .callOnce .finishParked | .callOnce .finishLive | .callOnce .parkSplice =>
          callback r b.statements xs loan v
        | .service .inlineNext | .service .inlineBack => memberBack r b.statements xs loan v
        | .service .multiNext | .service .multiBack => receive r b.statements xs 0 v
        | .service .retainScan => scanning r b.statements xs v
        | .service .moveRight | .service .discard | .service .peekRight
        | .service .inspectNext | .service .inspectPrev
        | .service .proceed | .service .retreat
        | .service .harvestNext | .service .harvestPrev
        | .service .finishRemovals | .service .splice => receive r b.statements xs 0 v
        | .service .closeLeaf | .service .resolveBatch => directed r b.statements xs none v
        | .service .drain => (drained r b.statements xs).map (v, ·)
        | .service .drainFreed => (releaseQueue r b.statements xs).map (v, ·)
        | .service .taint | .service .flushInsert | .service .finishCursor
        | .service .cursorFinish | .invoke .withCursor => receive r b.statements xs 0 v
        | .service .eraseByKey => eraseBack r b.statements xs loan v
        | .service .spliceRun => spliceBack r b.statements xs loan v
        | .service .seek => seeking r b.statements xs loan v
        | .service .editPoisoned => (retainBack r b.statements xs loan).map (v, ·)
        | .service .keepBounds => keepBack r b.statements xs v
        | .service .keepHelper => kept r b.statements xs loan v
        | .invoke .retainBounds => outerBack r b.statements xs v
        | .service .innerStep => receive r b.statements xs 1 v
        | .invoke .rangeClose | .invoke .livePending | .invoke .livePark | .invoke .liveFlush
        | .invoke .advance | .invoke .latchError | .service .extractClose
        | .service .extractNext | .service .extractNextBack => receive r b.statements xs 0 v
        | _ => some (v, r)
      let frame := fastPut post dst (some value)
      match site with
      | .service .branch =>
        -- In remove_all the mutable borrow precedes the try operator
        -- on the page number. Preserve its origin through that switch.
        let nextLoan : Loan := match b.statements.reverse with
          | .assign _ _ :: .live _ :: .live _ :: .live _ ::
              .assign ⟨i, []⟩ (.borrow ⟨j, []⟩ true) :: _ => some (i, ⟨j, []⟩)
          | _ => none
        segmentFrom f code n nextLoan next frame u
      | .service .newMut =>
        segmentFrom f code n (← retainLoan b.statements xs dst) next frame u
      | .service .boundRef =>
        segmentFrom f code n (loan.or (seekLoan b.statements)) next frame u
      | .service .boundSlice | .service .retainScan | .service .isErr | .service .finishRemovals =>
        segmentFrom f code n loan next frame u
      | .service .optionMut =>
        segmentFrom f code n (← memberLoan b.statements xs dst) next frame u
      | .service .optionUnwrap =>
        segmentFrom f code n (← unwrapped xs loan dst) next frame u
      | .service .take => segmentFrom f code n (treeLoan b.statements) next frame u
      | .service .newEdit =>
        segmentFrom f code n (batchLoan b.statements xs dst) next frame u
      | .invoke .makeEditor =>
        segmentFrom f code n (← editorLoan b.statements xs loan dst) next frame u
      | .invoke .editCursor =>
        segmentFrom f code n (← lendEditor b.statements xs dst) next frame u
      | .service .deref =>
        segmentFrom f code n (seekLoan b.statements) next frame u
      | .service .opposite =>
        segmentFrom f code n (← oppositeLoan b.statements dst) next frame u
      | .service .endMut =>
        segmentFrom f code n (← lend b.statements xs inputs dst) next frame u
      | .service .parkBound =>
        segmentFrom f code n (← borrowLive loan b.statements) next frame u
      | .service .vecEmpty | .service .optionRef | .service .expect | .service .toArc =>
        segmentFrom f code n loan next frame u
      | _ => segmentFrom f code n none next frame u
    | .check a expected next =>
      if loan.isSome then none else
      let .test p ← arg r a | none
      return (.test p (if expected then some next else none)
        (if expected then none else some next) r t)
    | .dead | .abort _ => none

def segment (f : Invoke) (code : List Block) (steps : Nat) :=
  segmentFrom f code steps none

inductive GuardStop where
  | exit (v : Data) (locals : Regs) (state : State)
  | pause (pc : Nat) (locals : Regs) (state : State) (alias : Option (Nat × Scan.Place))
  | test (p : Prop) (yes no : Option Nat) (locals : Regs) (state : State)

-- Entry guard replacement is the sole projection with this nested
-- reborrow. The controller calls services through the same value model.
private def guardService : Site → Bool
  | .service .arrayRef | .service .borrow | .service .encode | .service .length
  | .service .width | .service .pageBytes | .service .fixed | .service .entryLeaf
  | .service .readLeafEntry | .service .optionUnwrap | .service .keyRef | .service .valueRef
  | .service .canReplace | .service .pageMut | .service .entryLeafMut | .service .replaceValue
  | .service .valueOffset | .service .concatEntry | .service .entryPrefix
  | .service .rebuildValue | .service .branch | .service .residual => true
  | _ => false

private def guardSegment (f : Invoke) (code : List Block) :
    Nat → Loan → Nat → Regs → State → Option GuardStop
  | 0, guard, pc, s, t => some (.pause pc s t guard)
  | n + 1, guard, pc, s, t => do
    let b ← blockAt code pc
    let (r, guard) ← guardStatements guard s b.statements
    match b.exit with
    | .done => return .exit (← r 0) r t
    | .jump next | .drop _ _ next => guardSegment f code n guard next r t
    | .switch a cases fallback =>
      match ← arg r a with
      | .word v => guardSegment f code n guard (branch v fallback cases) r t
      | .test p =>
        if guard.isSome then none else
        return (.test p (some (branch 1 fallback cases)) (some (branch 0 fallback cases)) r t)
      | _ => none
    | .call site xs dst next =>
      if !guardService site then none else
        let (v, u) ← invoke f t site (← args r xs)
        guardSegment f code n (forgetGuard guard dst) next (fastPut r dst (some v)) u
    | .check a expected next =>
      if guard.isSome then none else
      let .test p ← arg r a | none
      return (.test p (if expected then some next else none)
        (if expected then none else some next) r t)
    | .dead | .abort _ => none

-- The wrappers have acyclic call graphs. The two structural bounds are
-- checked by reduction: neither a recursive call that runs out of depth
-- nor a segment that ends in a pause can produce a Run witness.
private def callFrame : Nat → Bool → Invoke
  | 0 => fun _ _ _ _ => none
  | n + 1 => fun nested m vs s => do
    if vs.length = Mir.arity m then
      let code := Mir.code m
      let .exit v r t ← segment (callFrame n true) code code.length 0 (init vs) s | none
      match nested, m with
      | true, .finishCursorMap | true, .finishLive | true, .finishParked | true, .parkSplice =>
        return (.fields [v, ← r 2], t)
      | true, .retainBounds | true, .withCursor | true, .rangeClose | true, .livePending | true, .livePark | true, .liveFlush
      | true, .advance | true, .latchError => return (.fields [v, ← r 1], t)
      | _, _ => return (v, t)
    else none

def execute (depth : Nat) := callFrame depth false

def Run (m : Method) (vs : List Data) (events : List Event) (out : Data) :=
  execute 12 m vs ⟨events.map Event.result, []⟩ =
    some (out, ⟨[], events.reverse⟩)

def part (m : Method) := segment (callFrame 11 true) (Mir.code m)

def guardPart (steps : Nat) (alias : Option (Nat × Scan.Place)) :=
  guardSegment (callFrame 11 true) (Mir.code .entryGuardInsert) steps alias

inductive Path (m : Method) (v : Data) (last : State) : Nat → Regs → State → Prop where
  -- Regs is a function. Re-express a frame after a back edge only
  -- after proving equality at *every* local, including drop flags.
  | same {pc s r t} (eq : ∀ i, s i = r i) (rest : Path m v last pc r t) :
      Path m v last pc s t
  | done {pc s t r} (n : Nat) (ret : part m n pc s t = some (.exit v r last)) :
      Path m v last pc s t
  | more {pc s t next r u} (n : Nat) (step : part m n pc s t = some (.pause next r u))
      (rest : Path m v last next r u) : Path m v last pc s t
  | yes {pc s t p next other r u} (n : Nat)
      (step : part m n pc s t = some (.test p (some next) other r u))
      (guard : p) (rest : Path m v last next r u) : Path m v last pc s t
  | no {pc s t p other next r u} (n : Nat)
      (step : part m n pc s t = some (.test p other (some next) r u))
      (guard : ¬p) (rest : Path m v last next r u) : Path m v last pc s t

def Returns (m : Method) (vs : List Data) (events : List Event) (out : Data) :=
  vs.length = Mir.arity m ∧ Path m out ⟨[], events.reverse⟩ 0 (init vs)
    ⟨events.map Event.result, []⟩

end TableApi
