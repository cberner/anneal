-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiEditSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi
variable {f : Bool}

def need (f : Bool) (n len req : Nat) :=
  event .requiredBytes [.word n, .word len, fixed f, .column (some 0)] (.word req)

def capacity (cap : Nat) := get .pageSize allocator (.word cap)

def build (f : Bool) (n len req : Nat) :=
  [event .zeros [.word 0, .word req] buffer, width f,
   event .leafBuilder [buffer, .word n, fixed f, .column (some 0), .word len] builder]

def append (x : Bytes) := event .appendKey [builder, .bytes x, .bytes []] unit

def save (k old : Data) := get .makeInline buffer resultGroup :: putGroup k old

def first (k v : Key f) (req cap : Nat) :=
  [validate k v, lookupCall .groupGet (value f k) absent, release absent,
    width f, need f 1 (bytes f v).length req, capacity cap]

def singleton (n : Nat) (k v : Key f) (req cap : Nat) :=
  let a := value f k
  let b := value f v
  let init := first k v req cap
  (req < cap / 2 → Insert n (n+1) 0 a b
    (init ++ build f 1 (bytes f v).length req ++ [append (bytes f v), release builder] ++
      save a absent)) ∧
  (¬req < cap / 2 → Insert n (n+1) 0 a b
    (init ++ openTree absent ++ [putMember b absent] ++ finishTree a absent))

def lengthCall (op : Service) (m len : Nat) :=
  event op [view, .word 0, .word m] (.word len)

def measure (k v : Key f) (raw : Bytes) (pos m len req cap : Nat) :=
  start k v raw 0 ++ leaf f raw ++
    [position v pos 0, num m, num m, lengthCall .pairLength m len, num m,
      lengthCall .keyLength m len, width f, need f (m+1) (len+(bytes f v).length) req,
      capacity cap]

def header (sum n : Nat) := event .memberHeader [number, .word sum, .word n] freshRoot

-- The new page starts with an exact copy of the old inline payload.
-- The subsequent member insertion uses that page and its old count.
def payloadBytes (raw : Bytes) := raw.drop 1

def promote (k v : Data) (bs : Bytes) (m : Nat) :=
  [event .grantPage [allocator, .word bs.length, tracker] (Point.ok page),
   get .pageMut page buffer, event .sliceMut [buffer, .fields [.word bs.length]] buffer,
   event .copyLeaf [buffer, .bytes bs] unit, get .mutNumber page number,
   release page, release prior, event .memberHeader [number, .word 999, .word m] root] ++
   openTree (present root) ++
   [putMember v absent] ++ finishTree k (present prior)

def short (m : Nat) (out : Data) := get .shortCount (.word (m+1)) out

def promotion (n : Nat) (k v : Key f) (raw : Bytes) (pos m len req cap : Nat) :=
  let a := value f k
  let b := value f v
  let init := measure k v raw pos m len req cap
  let calls := promote a b (payloadBytes raw) m
  (¬req < cap / 2 → Insert n (n+1) 0 a b (init ++ calls)) ∧
  (req < cap / 2 → 65536 ≤ m + 1 →
    Insert n (n+1) 0 a b (init ++ [short m (Point.err unit)] ++ calls))

def shrink (k v : Data) (raw bs : Bytes) (sum m : Nat) :=
  let h := Data.fields [number, .word sum, .word m]
  found k raw 1 ++ fromTree raw ++ [delMember v (present unit), get .memberRoot tree (present h),
    event .getPage [allocator, number, .tagged 0 []] (Point.ok page),
    get .pageBytes page (.bytes bs)]

def leafSize (f : Bool) (bs : Bytes) (len cap : Nat) :=
  [get .pageBytes page (.bytes bs), width f, access f bs, get .leafLength view (.word len),
    capacity cap]

def keep (k : Data) (sum m : Nat) :=
  [header sum m, get .makeSubtree freshRoot resultGroup] ++ putGroup k (present prior)

-- A depth-one root can be copied back inline. Only its used prefix is
-- copied. Free the old root after installing the replacement.
def usedBytes (bs : Bytes) (len : Nat) := bs.take len

def collapse (k : Data) (bs : Bytes) (len : Nat) :=
  [get .pageBytes page (.bytes bs),
    event .sliceIndex [.bytes bs, .fields [.word len]] (.bytes (usedBytes bs len)),
    get .makeInline (.bytes (usedBytes bs len)) resultGroup] ++ putGroup k (present prior) ++
  [release page, get .lock queue (Point.ok lock),
    event .freeMember [allocator, number, tracker, lock] unit]

def reduction (n : Nat) (k v : Key f) (raw tail : Bytes) (sum m len cap : Nat) :=
  let a := value f k
  let b := value f v
  let bs : Bytes := 1 :: tail
  let init := shrink a b raw bs sum m ++ leafSize f bs len cap
  Remove (n+1) n 1 a b (shrink a b raw (2 :: tail) sum m ++ keep a sum m) ∧
  (¬len < cap / 2 → Remove (n+1) n 1 a b (init ++ num m :: keep a sum m)) ∧
  (len < cap / 2 → Remove (n+1) n 1 a b (init ++ collapse a bs len))

end TableProgress.Multi.Map
