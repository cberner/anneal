-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowMir

-- Call numbers are local to one capture. RouteCode binds each
-- name to its body, instantiated Rust path and external marker.
namespace TreeFlow.Site

def applyDeletion : Nat := 0
def delete : Nat := 1
def deleteKey : Nat := 2
def deleteEntries : Nat := 3
def deleteLeaf : Nat := 4
def deleteIndexes : Nat := 5
def finish : Nat := 6
def insert : Nat := 7
def insertBytes : Nat := 8
def inPlace : Nat := 9
def inPlaceHelper : Nat := 10
def pop : Nat := 11
def replaceLeaves : Nat := 12
def splice : Nat := 13
def number : Nat := 14
def keyWidth : Nat := 15
def childCount : Nat := 16
def newBranch : Nat := 17
def child : Nat := 18
def checksum : Nat := 19
def pushChild : Nat := 20
def pageSize : Nat := 21
def key : Nat := 22
def valueWidth : Nat := 23
def newLeafView : Nat := 24
def pairCount : Nat := 25
def removedCount : Nat := 26
def getPage : Nat := 27
def memory : Nat := 28
def isLarge : Nat := 29
def newLeaf : Nat := 30
def buildLeaf : Nat := 31
def pushAll : Nat := 32
def builtNumber : Nat := 33
def replaceChild : Nat := 34
def exceptOne : Nat := 35
def splitLeafTest : Nat := 36
def splitBranchTest : Nat := 37
def splitBranch : Nat := 38
def buildBranch : Nat := 39
def pathLength : Nat := 40
def pathStep : Nat := 41
def uncommitted : Nat := 42
def samePlan : Nat := 43
def getMutable : Nat := 44
def memoryMut : Nat := 45
def leafMut : Nat := 46
def removeIndices : Nat := 47
def share : Nat := 48
def copyIndices : Nat := 49
def newRoot : Nat := 50
def pushPair : Nat := 51
def writtenMemory : Nat := 52
def firstValue : Nat := 53
def entry : Nat := 54
def value : Nat := 55
def replace : Nat := 56
def branchMut : Nat := 57
def writeChild : Nat := 58
def bufferedCount : Nat := 59
def bufferedBytes : Nat := 60
def below : Nat := 61
def extend : Nat := 62
def ownBytes : Nat := 63
def routes : Nat := 64
def ownBound : Nat := 65
def redirect : Nat := 66
def equal : Nat := 67
def release : Nat := 68
def releaseIf : Nat := 69
def branchView : Nat := 70
def readPage : Nat := 71
def openBranch : Nat := 72
def pushSlice : Nat := 73
def sliceBytes : Nat := 74
def addKey : Nat := 75
def finalize : Nat := 76
def singleChild : Nat := 77
def branchSize : Nat := 78
def takeParts : Nat := 79
def exceptDeleted : Nat := 80
def exceptIndexes : Nat := 81
def splitLeaf : Nat := 82
def divideLeaf : Nat := 83
def pushOwned : Nat := 84
def vectorBytes : Nat := 85
def pushBorrowed : Nat := 86
def borrowedBytes : Nat := 87
def descendDelete : Nat := 88
def position : Nat := 89
def search : Nat := 90
def removeAt : Nat := 91
def valueRange : Nat := 92
def entryKey : Nat := 93
def entryRanges : Nat := 94
def free : Nat := 95
def clonePage : Nat := 96
def defer : Nat := 97
def window : Nat := 98
def plan : Nat := 99
def retained : Nat := 100
def buildExcept : Nat := 101
def descendInsert : Nat := 102
def lastEntry : Nat := 103
def canReplace : Nat := 104
def canInsert : Nat := 105
def insertPair : Nat := 106
def valueOffset : Nat := 107
def allocate : Nat := 108
def lengths : Nat := 109
def splitRequired : Nat := 110
def writableGuard : Nat := 111
def writeGuard : Nat := 112
def branchWriteView : Nat := 113
def readMutable : Nat := 114
def childForKey : Nat := 115
def choose : Nat := 116
def replacement : Nat := 117
def pack : Nat := 118
def entryAt : Nat := 119
def earlier : Nat := 120
def fill : Nat := 121
def rebuildLevel : Nat := 122
def preserved : Nat := 123
def packNodes : Nat := 124
def bound : Nat := 125
def requiredBranch : Nat := 126
def deleteBranch : Nat := 127
def savedKey : Nat := 128
def ownedGuard : Nat := 129
def removeLater : Nat := 130
def deferredRemove : Nat := 131
def sharedKey : Nat := 132
def sharedGuard : Nat := 133
def sharedValue : Nat := 134
def keyGuard : Nat := 135
def pageGuard : Nat := 136
def valueGuard : Nat := 137
def separator : Nat := 138
def separateKey : Nat := 139
def savedValue : Nat := 140

end TreeFlow.Site
