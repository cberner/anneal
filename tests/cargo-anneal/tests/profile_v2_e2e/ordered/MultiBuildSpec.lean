-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiResizeSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

def tick (m : Nat) (out : Data) :=
  get .rangeNext (.fields [.word 0, .word m]) out

def entry (i : Nat) (x : Bytes) :=
  Data.fields [.word i, .bytes x, .bytes []]

def fetch (i : Nat) (x : Bytes) :=
  [event .entryAt [view, .word i] (present (entry i x)),
   get .keyOf (entry i x) (.bytes x)]

def copyEntry (i : Nat) (x : Bytes) :=
  fetch i x ++ [get .valueOf (entry i x) (.bytes []), append x]

-- The range service yields exactly the old indexes, starting at zero.
-- The terminal iteration tests for an insertion after the last entry.
def rebuild (add : Bool) (m pos : Nat) (v : Bytes) :
    Nat → List Bytes → List TableApi.Event
  | _, [] =>
    tick m absent :: if add then num m :: (if pos = m then [append v] else []) else []
  | i, x :: xs =>
    let more := rebuild add m pos v (i+1) xs
    let old := copyEntry i x ++ more
    tick m (present (.word i)) ::
      if i = pos then (if add then append v :: old else more) else old

def appended : List TableApi.Event → List Bytes
  | [] => []
  | ⟨.appendKey, [_, .bytes x, _], _⟩ :: es => x :: appended es
  | _ :: es => appended es

def closes (k : Data) := [release builder, release prior] ++ save k (present prior)

variable {f : Bool}

def makeBigger (k v : Key f) (raw : Bytes) (pos m len req cap : Nat) :=
  measure k v raw pos m len req cap ++ [short m (Point.ok (.word (m+1)))] ++
  build f (m+1) (len+(bytes f v).length) req ++ [num m]

def makeSmaller (k v : Key f) (raw : Bytes) (pos m len req : Nat) :=
  let x := bytes f v
  found (value f k) raw 0 ++ leaf f raw ++ [find v (present (.word pos)), num m,
    lengthCall .pairLength m len] ++ fetch pos x ++
    [width f, need f (m-1) (len-x.length) req, event .zeros [.word 0, .word req] buffer,
     lengthCall .keyLength m len, width f,
     event .leafBuilder [buffer, .word (m-1), fixed f, .column (some 0), .word (len-x.length)]
       builder]

def Grow (n : Nat) (k v : Key f) (raw : Bytes) (pos len req cap : Nat) (xs : List Bytes) :=
  let es := rebuild true xs.length pos (bytes f v) 0 xs
  Insert n (n+1) 0 (value f k) (value f v)
    (makeBigger k v raw pos xs.length len req cap ++ es ++ closes (value f k))

def Shrink (n : Nat) (k v : Key f) (raw : Bytes) (pos len req : Nat) (xs : List Bytes) :=
  let es := rebuild false xs.length pos (bytes f v) 0 xs
  Remove (n+1) n 1 (value f k) (value f v)
    (makeSmaller k v raw pos xs.length len req ++ es ++ closes (value f k))

def Rebuilds := ∀ (l r : List Bytes) (v : Bytes),
  let xs := l ++ r
  let ys := l ++ v :: r
  appended (rebuild true xs.length l.length v 0 xs) = ys ∧
    appended (rebuild false ys.length l.length v 0 ys) = xs

end TableProgress.Multi.Map
