-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCodeSpec

namespace TableApi

-- The projection keeps the concrete types and call identities separately
-- for the two instantiations. Only the instruction stream is shared: the
-- driver checks that it is identical before emitting this dispatch table.
inductive Method where
  | borrowedNext | borrowedNextBack | borrowedNextBackMap | borrowedNextBackPair
  | borrowedNextMap | borrowedNextPair | btLower | btNew
  | btNext | btOpen | btPeekNext | btPeekPrev
  | btPrev | btUpper | checkLengths | clean
  | cursorNext | cursorPeekNext | cursorPeekPrev | cursorPrev
  | cutNext | cutPrev | editCursor | encodeHalf
  | encodePair | ensureRow | entryGuards | entryParts
  | fromLower | fromUpper | fullBounds | halfBounds
  | halfKey | hasEntry | intoParts | makeCursor
  | makeOwnedAccessGuard | makeOwnedRange | makeRange | mutCursor
  | mutFirst | mutGet | mutGetRoot | mutInsert
  | mutLast | mutLen | mutPopFirst | mutPopFirstMap
  | mutPopLast | mutPopLastMap | mutRangeBounds | mutReadTree
  | mutRemove | newState | openCursor | ownedNext
  | ownedNextBack | ownedNextBackMap | ownedNextBackPair | ownedNextMap
  | ownedNextPair | packBound | pairBounds | pairKey
  | popLeaf | readAll | readAllOwned | readEmpty
  | readGetOwned | readGetOwnedMap | readIter | readLen
  | readLowerBound | readLowerBoundMap | readPair | readPairOwned
  | readRange | readRangeInBounds | readRangeInBoundsMap | readRangeOwned
  | readUpperBound | readUpperBoundMap | removeLeaf | seekFetch
  | seekTo | startMut | writeAll | writeEmpty
  | writeFirst | writeGet | writeInsert | writeIter
  | writeLast | writeLen | writeLowerBound | writeLowerBoundMap
  | writePair | writePopFirst | writePopLast | writeRange
  | writeRangeInBounds | writeRangeInBoundsMap | writeRemove | writeUpperBound
  | writeUpperBoundMap
  | activate | advance | applyPending | closeFailed | cursorClose
  | cursorDrop | cursorFinish | drainFreed | extract | extractBack
  | extractBounds | extractClose | extractDrop | extractNext
  | extractNextBack | extractStep | finishCursor | finishCursorMap
  | finishLive | finishParked | finishRemovals | finishRemovalsMap | flushEnd
  | flushInsert | groupParts | inlineBack | inlineNext | keepBounds
  | keepHelper | latchError | liveFlush | livePark | livePending | makeEditor
  | makeOwnedMulti | memberParts | multiBack | multiDrop | multiEmpty
  | multiLen | multiNext | newCursorTree | openExtract | outerBack
  | outerBackMap | outerNext | outerNextMap | ownedMultiBack
  | ownedMultiBackGuard | ownedMultiBackMap | ownedMultiEmpty | ownedMultiLen
  | ownedMultiNext | ownedMultiNextGuard | ownedMultiNextMap | ownedOuterBack
  | ownedOuterBackGuard | ownedOuterBackMap | ownedOuterNext
  | ownedOuterNextGuard | ownedOuterNextMap | park | parkSplice
  | predicatePanicked | publicBack | publicClose | publicDrop | publicNext
  | rangeClose | rangeMut | resolveBatch | retain | retainBounds | retainIn
  | buffered | extendLeaf | intoState | taint | cursorPoisoned | editPoisoned
  | rangePoisoned | sound | endRef | endMut | parkBound
  | collection | newSubtree | openMembers | encodeFull | fullKey | newInline | newLeafKeys
  | retainScan | saveKey | seekEnd | startExtract | withCursor | wrapExtract

  | groupReadIter | groupReadRangeAll | groupReadBounds | makeGroupRange
  | groupWriteIter | groupWriteRangeAll | groupWriteBounds | groupReadEmpty
  | groupReadLen | groupWriteEmpty | groupWriteLen | groupRangeOwnedAll
  | makeOwnedGroupRange | groupRangeOwnedPair | groupRangeOwned
  | groupGetOwned | groupGetInner | groupRemoveInner | groupInsertInner
  | groupRemoveAll | retireGroup | retireTree | groupRemove | groupInsert
  | groupReadRangePair | groupReadRange | groupReadGet | groupWriteRangePair
  | groupWriteRange | groupWriteGet
  | tableEntry | tableGetMut | tableReserve | entryKey
  | entryOrInsert | entryOrInsertWith | entryOrInsertWithKey | entryAndModify
  | occupiedKey | occupiedGet | occupiedGetMut | occupiedIntoMut | occupiedInsert
  | occupiedRemove | occupiedRemoveEntry | vacantKey | vacantIntoKey | vacantInsert
  | occupiedGetMissing | occupiedMutMissing | occupiedIntoMissing
  | occupiedInsertMissing | occupiedRemoveMissing | occupiedPairMissing | vacantInsertMissing
  | entryGuardInsert | entryGuardValue | treeReserve | reservedBytes

inductive Service where
  | borrow | cloneTx | deref | vecMut | branch
  | residual | back | front | clonePage
  | lifetime | encode | toVec | slice
  | arrayRef | boundRef | length | transaction
  | cloneResolver | first | get | last
  | len | fresh | range | merge
  | guard | validate | stepNext | peekNext
  | peekPrev | stepPrev | newCursor | position
  | newMut | removeNext | removePrev | seek
  | pairStart | pairEnd | halfStart | halfEnd | delete | insert | newEdit
  | resolver
  | abort | adjacent | collect | commitEdit
  | descend | ensureRow | eraseSlot | expect
  | getPage | hasEntry | initial | intoIter
  | isNone | makePath | mapParts | optionRef
  | pending | popLeaf | repair | rev
  | revNext | take | vecEmpty | width
  | accessor | activate | applyPending | arm | below | boundSlice
  | boundsEmpty | boxBack | boxNext | buffered | cloneAllocator | cloneBound
  | closeLeaf | collection | cursorFinish | cursorPoisoned | deferPage
  | disarm | discard | drain | drainFreed | drainNext | dropBox | dropValue
  | editPoisoned | endMut | endRef | entryAt | eraseByKey | extendLeaf
  | extractClose | extractNext | extractNextBack | finishCursor
  | finishRemovals | fixed | flushEnd | flushInsert | guardOwned
  | harvestNext | harvestPrev | inlineBack | inlineKey | inlineNext
  | innerStep | inspectNext | inspectPrev | intoState | isErr | isSome
  | keepBounds | keepHelper | keyAt | keyBytes | keyOf | keyRef | lock
  | matchesPage | moveRight | multiBack | multiNext | number | opposite
  | optBranch | optionUnwrap | outerBack | outerNext | pageBytes | pageNext
  | park | parkBound | peekRight | poison | predicate | proceed
  | rangePoisoned | replace | resolveBatch | resultAnd | resultUnwrap
  | retainScan | retreat | seekEnd | sideNext | sound | splice | spliceRun
  | stateEq | stateNe | taint | toArc | transpose | tryFree | tryIndex
  | valueRef
  | pushBack | pushFront | reservePairs | reserveData | iterLength
  | rangeNext | valueOf | pairLength | bufferFront | storePair
  | clearVec | keyData | boundaryKey | panicArgs | optionMut
  | arcView | cloneRange | closedTracker | collectionRoot | collectionSize
  | collectionType | collectionValue | fullEnd | fullStart | inlineCount | inlineRange
  | membersFromBounds | newArc | newBox | newLeafKeys | pairCount | signedIndex
  | sliceIndex | unitWidth
  | allNext | allPages | appendKey | asInline | copyLeaf | findKey
  | freeMember | grantPage | groupErase | groupGet | groupInsertInner
  | groupPut | groupRange | groupRemoveInner | isOk | keyLength | leafBuilder
  | leafLength | leafPosition | makeInline | makeSubtree | memberHeader
  | memberRoot | memberTree | mutNumber | pageMut | pageSize | requiredBytes
  | shortCount | sliceMut | unitBytes | wrapGroup | zeros
  | entryLookup | entryBorrowMut | entryReserve | entryPut | entryErase
  | entryDefault | entryDefaultAtKey | entryModify | ownedMessage
  | canReplace | concatEntry | decodeEntry | entryLeaf | entryLeafMut | initializeBytes
  | entryPrefix | entrySuffix | readLeafEntry | rebuildValue | replaceValue | valueOffset
  | viewBytes

inductive Site where
  | service (s : Service)
  | invoke (m : Method)
  | mapOption (m : Method)
  | mapFunction (m : Method)
  | mapResult (m : Method)
  | bindResult (m : Method)
  | mapBound (m : Method)
  | mapOr (m : Method)
  | callOnce (m : Method)
  | okOrElse (m : Method)

inductive Term where
  | jump (pc : Nat)
  | switch (x : Scan.Arg) (cases : List (Nat × Nat)) (fallback : Nat)
  | call (site : Site) (args : List Scan.Arg) (dst pc : Nat)
  | drop (p : Scan.Place) (replace : Bool) (pc : Nat)
  | check (cond : Scan.Arg) (expected : Bool) (pc : Nat)
  | abort (args : List Scan.Arg)
  | done
  | dead

structure Block where
  statements : List Scan.Statement
  exit : Term

structure Instance where
  definition : String
  name : String
  method : Method
  arguments : Nat
  types : List String
  targets : List (Nat × String)
  blocks : List Block

end TableApi
