-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiMapSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- Successful storage and allocation service traces. Each token stands
-- for a live handle. A new root and a rebuilt collection get distinct
-- handles from the ones looked up. Payloads below are the actual bytes
-- passed to the accessor, builder, and subtree copy.
def prior := Data.token 10
def root := Data.token 11
def freshRoot := Data.token 12
def tree := Data.token 13
def resultGroup := Data.token 14
def view := Data.token 15
def builder := Data.token 16
def buffer := Data.token 17
def page := Data.token 18
def number := Data.token 19
def lock := Data.token 20

def event (op : Service) (args : List Data) (out : Data) : TableApi.Event :=
  ⟨op, args, out⟩

def release (h : Data) := get .dropValue h unit

def wrapped (outer : Method) (inner : Service) (n m : Nat) (k v out : Data) :=
  let args := [write n, k, v]
  let guard := Data.token 21
  Writes outer args [get .arm transaction guard,
    event inner args (.fields [out, write m]), get .disarm guard unit] out (write m)

def Insert (n m flag : Nat) (k v : Data) (es : List TableApi.Event) :=
  let out := Point.ok (.word flag)
  Writes .groupInsertInner [write n, k, v] es out (write m) ∧
    wrapped .groupInsert .groupInsertInner n m k v out

def Remove (n m flag : Nat) (k v : Data) (es : List TableApi.Event) :=
  let out := Point.ok (.word flag)
  Writes .groupRemoveInner [write n, k, v] es out (write m) ∧
    wrapped .groupRemove .groupRemoveInner n m k v out

variable {f : Bool}

def validate (k v : Key f) :=
  event .validate [.word (bytes f k).length, .word (bytes f v).length] (Point.ok unit)

def found (k : Data) (raw : Bytes) (tag : Nat) :=
  [lookupCall .groupGet k (present prior), get .collectionValue prior (.bytes raw),
    get .collectionType (.bytes raw) (.tagged tag [])]

def start (k v : Key f) (raw : Bytes) (tag : Nat) :=
  validate k v :: found (value f k) raw tag ++ [get .collectionValue prior (.bytes raw)]

def fixed (f : Bool) := Data.column (fieldWidth f)
def width (f : Bool) := event .fixed [] (fixed f)
def access (f : Bool) (bs : Bytes) :=
  event .accessor [.bytes bs, fixed f, .column (some 0)] view

def leaf (f : Bool) (raw : Bytes) :=
  [get .asInline (.bytes raw) (.bytes (raw.drop 1)), width f, access f (raw.drop 1)]

def position (v : Key f) (pos hit : Nat) :=
  event .leafPosition [view, .bytes (bytes f v)] (.fields [.word pos, .word hit])

def find (v : Key f) (out : Data) :=
  event .findKey [view, .bytes (bytes f v)] out

def num (n : Nat) := get .pairCount view (.word n)

def erase (k : Data) := lookupCall .groupErase k (present prior)

def putGroup (k old : Data) :=
  [get .wrapGroup resultGroup resultGroup,
    event .groupPut [directory, k, resultGroup] (Point.ok old)]

def openTree (r : Data) :=
  [borrowTx, get .cloneAllocator allocator allocator, get .cloneTx queue queue,
   get .cloneTx tracker tracker, event .memberTree [r, transaction, allocator, queue, tracker] tree]

def fromTree (bs : Bytes) :=
  get .collectionRoot (.bytes bs) root :: openTree (present root) ++ [release prior]

def putMember (v old : Data) := event .groupPut [tree, v, unit] (Point.ok old)
def delMember (v old : Data) := event .groupErase [tree, v] (Point.ok old)

def finishTree (k old : Data) :=
  [get .memberRoot tree (present freshRoot), get .makeSubtree freshRoot resultGroup] ++
    putGroup k old

def duplicate (n : Nat) (k v : Key f) (raw : Bytes) (pos : Nat) :=
  Insert n n 1 (value f k) (value f v)
    (start k v raw 0 ++ leaf f raw ++ [position v pos 1])

def treeInsert (n m flag : Nat) (k v : Key f) (raw : Bytes) (old : Data) :=
  Insert n m flag (value f k) (value f v)
    (start k v raw 1 ++ fromTree raw ++ [putMember (value f v) old] ++
      finishTree (value f k) (present prior))

def miss (n : Nat) (k v : Key f) (raw : Bytes) :=
  let a := value f k
  let b := value f v
  Remove n n 0 a b [lookupCall .groupGet a absent] ∧
  Remove n n 0 a b (found a raw 0 ++ leaf f raw ++ [find v absent, release prior]) ∧
  Remove n n 0 a b (found a raw 1 ++ fromTree raw ++ [delMember b absent])

def last (n : Nat) (k v : Key f) (raw : Bytes) :=
  let a := value f k
  let b := value f v
  Remove (n+1) n 1 a b (found a raw 0 ++ leaf f raw ++
    [find v (present (.word 0)), num 1, release prior, erase a]) ∧
  Remove (n+1) n 1 a b (found a raw 1 ++ fromTree raw ++
    [delMember b (present unit), get .memberRoot tree absent, erase a])

end TableProgress.Multi.Map
