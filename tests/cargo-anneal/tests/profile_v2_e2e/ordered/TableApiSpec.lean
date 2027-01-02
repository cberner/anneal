-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiSessionSpec
import TableApiPopFeedSpec
import ScanNativeSpec

namespace TableApi
open Spec Dispatch Point

open Trusted.MirAst

-- The compiler instantiates each body twice. The driver rejects differences
-- in operands or control flow. Match every method to its own arity and code
-- here as well; a digest alone would not check the interpreter's dispatch.
-- These slots also index the method inventory. Listing the complete
-- dispatch domain keeps a missing method from passing the shared-code
-- test just because both specializations omitted it.
def methods : List Method :=
  [.popLeaf, .cutPrev, .removeLeaf, .editCursor, .cutNext, .ensureRow, .clean, .seekTo,
    .seekFetch, .startMut, .newState, .hasEntry, .intoParts, .cursorPrev, .btPrev,
    .entryGuards, .entryParts, .cursorNext, .btNext, .cursorPeekPrev, .btPeekPrev,
    .cursorPeekNext, .btPeekNext, .ownedNextBack, .ownedNextBackMap, .ownedNextBackPair,
    .makeOwnedAccessGuard, .borrowedNextBack, .borrowedNextBackMap, .borrowedNextBackPair,
    .ownedNext, .ownedNextMap, .ownedNextPair, .borrowedNext, .borrowedNextMap,
    .borrowedNextPair, .readUpperBound, .makeCursor, .btUpper, .fromUpper, .readUpperBoundMap,
    .openCursor, .btNew, .btOpen, .packBound, .readLowerBound, .btLower, .fromLower,
    .readLowerBoundMap, .readPair, .readRangeInBounds, .readRangeInBoundsMap, .makeRange,
    .pairBounds, .encodePair, .pairKey, .readRange, .halfBounds, .encodeHalf, .halfKey,
    .readAllOwned, .makeOwnedRange, .fullBounds, .readPairOwned, .readRangeOwned,
    .readGetOwned, .readGetOwnedMap, .writeUpperBound, .writeUpperBoundMap, .mutCursor,
    .mutReadTree, .mutGetRoot, .writeLowerBound, .writeLowerBoundMap, .writeLast, .mutLast,
    .writeFirst, .mutFirst, .writePair, .writeRangeInBounds, .writeRangeInBoundsMap,
    .mutRangeBounds, .writeRange, .writeGet, .mutGet, .writeLen, .mutLen, .writeRemove,
    .mutRemove, .writeInsert, .mutInsert, .writePopLast, .mutPopLast, .mutPopLastMap,
    .writePopFirst, .mutPopFirst, .mutPopFirstMap, .readIter, .readAll, .writeIter, .writeAll,
    .readEmpty, .readLen, .writeEmpty, .checkLengths,
    .park, .livePark, .makeEditor, .parkSplice, .seekEnd, .activate, .drainFreed,
    .resolveBatch, .applyPending, .livePending, .finishParked, .flushEnd, .liveFlush,
    .finishLive, .flushInsert, .saveKey, .extractDrop, .extractNextBack, .advance,
    .latchError, .extractBack, .extractNext, .extractStep, .closeFailed, .extractClose,
    .rangeClose, .predicatePanicked, .finishCursor, .withCursor, .finishCursorMap,
    .finishRemovals, .finishRemovalsMap, .retainScan, .keepHelper, .keepBounds,
    .cursorDrop, .cursorFinish, .cursorClose, .publicBack, .publicNext, .publicDrop,
    .publicClose, .retainBounds, .retainIn, .retain, .extract, .extractBounds,
    .wrapExtract, .startExtract, .openExtract, .rangeMut, .newCursorTree, .ownedOuterBack,
    .ownedOuterBackMap, .ownedOuterBackGuard, .makeOwnedMulti, .ownedOuterNext,
    .ownedOuterNextMap, .ownedOuterNextGuard, .ownedMultiBack, .ownedMultiBackMap,
    .ownedMultiBackGuard, .ownedMultiNext, .ownedMultiNextMap, .ownedMultiNextGuard,
    .ownedMultiEmpty, .multiEmpty, .multiLen, .ownedMultiLen, .outerBack, .outerBackMap,
    .groupParts, .outerNext, .outerNextMap, .multiDrop, .multiBack, .memberParts,
    .multiNext, .inlineBack, .inlineNext, .extendLeaf, .buffered,
    .intoState, .taint, .cursorPoisoned, .editPoisoned, .rangePoisoned,
    .sound, .endRef, .endMut, .parkBound,
    .collection, .newSubtree, .openMembers, .encodeFull, .fullKey, .newInline, .newLeafKeys,
    .groupReadIter, .groupReadRangeAll, .groupReadBounds, .makeGroupRange,
    .groupWriteIter, .groupWriteRangeAll, .groupWriteBounds, .groupReadEmpty,
    .groupReadLen, .groupWriteEmpty, .groupWriteLen, .groupRangeOwnedAll,
    .makeOwnedGroupRange, .groupRangeOwnedPair, .groupRangeOwned, .groupGetOwned,
    .groupGetInner, .groupRemoveInner, .groupInsertInner, .groupRemoveAll,
    .retireGroup, .retireTree, .groupRemove, .groupInsert, .groupReadRangePair,
    .groupReadRange, .groupReadGet, .groupWriteRangePair, .groupWriteRange,
    .groupWriteGet, .reservedBytes, .treeReserve, .entryGuardInsert, .entryGuardValue,
    .vacantInsert, .vacantInsertMissing, .vacantIntoKey, .vacantKey, .occupiedRemoveEntry,
    .occupiedPairMissing, .occupiedRemove, .occupiedRemoveMissing, .occupiedInsert,
    .occupiedInsertMissing, .occupiedIntoMut, .occupiedIntoMissing, .occupiedGetMut,
    .occupiedMutMissing, .occupiedGet, .occupiedGetMissing, .occupiedKey, .entryAndModify,
    .entryOrInsertWithKey, .entryOrInsertWith, .entryOrInsert, .entryKey, .tableReserve,
    .tableGetMut, .tableEntry]

def Shared (xs : List Instance) :=
  xs.map Instance.method = methods ∧
    xs.map Instance.arguments = xs.map (fun v => Mir.arity v.method) ∧
    xs.map Instance.blocks = xs.map (fun v => Mir.code v.method)

-- The read-only metadata default, its implementation and guard constructor
-- are present in both projections. Compare all their blocks, including the
-- residual edge. None of these bodies contains a drop or an abort.
namespace Overlap
open Scan.NativeView

def project (b : Block) : Option (Native.Block Site) :=
  -- Seek uses the ordinary statement mapping (no formatting erasure).
  let s := statements .seek b.statements
  match b.exit with
  | .jump pc => some (s, .jump pc)
  | .switch x arms fallback => some (s, .switch (arg x) arms fallback)
  | .call site args dst pc => some (s, .call site (args.map arg) dst pc)
  | .done => some (s, .done)
  | .dead => some (s, .dead)
  | _ => none

def sites (fixed : Bool) : Native.Sites Site where
  direct i :=
    if i = (if fixed then 7 else 6) then some (.invoke .readLen)
    else if i = (if fixed then 35 else 34) then some (.service .len)
    else none
  via _ _ := none
  core
    | .tryBranchResult _ _ => some (.service .branch)
    | .fromResidualResult _ _ => some (.service .residual)
    | _ => none
  release _ := false
  unpackArgs _ := false

def BodyAt (p : Program) (fixed : Bool) (id : Nat) (v : Instance) (m : Method) :=
  let bs := v.blocks
  v.method = m ∧
  p.bodies[id]?.map (fun b => (b.identity, b.basicBlocks.length)) =
    some (stringAppend "rust-path-v1::" v.name, bs.length) ∧
  (p.bodies[id]?.bind (Native.project (sites fixed) none v.arguments v.types.length bs.length)) =
    some (bs.map project) ∧ bs.map (fun b => (project b).isSome) =
      List.replicate bs.length true

def Linked (tb : Bool) :=
  let p := TableRead.program tb
  BodyAt p false 6 Mir.slices102 .readLen ∧ BodyAt p true 7 Mir.words102 .readLen ∧
  BodyAt p false 12 Mir.slices101 .readEmpty ∧ BodyAt p true 13 Mir.words101 .readEmpty ∧
  BodyAt p false 8 Mir.slices26 .makeOwnedAccessGuard ∧
  BodyAt p true 9 Mir.words26 .makeOwnedAccessGuard

end Overlap

def Subjects :=
  Shared Mir.words ∧ Shared Mir.slices ∧
  Mir.words.map Instance.definition = Mir.slices.map Instance.definition ∧
  ∀ tb, Overlap.Linked tb

structure Law : Prop where
  subjects : Subjects
  reads : ReadLaw
  opens : OpenLaw
  iteration : RangeLaw
  seeks : BoundLaw
  cursors : CursorLaw
  sizes : EditLaw
  pops : Pop.Law
  endpoints : Pop.Progress
  sessions : SessionLaw

end TableApi
