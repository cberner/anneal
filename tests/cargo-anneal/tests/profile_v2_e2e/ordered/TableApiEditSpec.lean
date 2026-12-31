-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiRunSpec
import WriteSpec

namespace TableApi
open Spec Dispatch Point

-- redb bounds individual fields before adding their lengths. A fixed
-- width must agree with the encoded field. A slice may be empty.
def maxValue := 3221225472
def maxPair := 4026531840

def tooLarge (n : Nat) := err (.tagged 1 [.word n])

def checkedSize (k v : Nat) :=
  if maxValue < v then tooLarge v
  else if maxValue < k then tooLarge k
  else if maxPair < v + k then tooLarge (v + k)
  else ok unit

def Checked (k v : Nat) :=
  Returns .checkLengths [.word k, .word v]
    [⟨.width, [.word k], unit⟩, ⟨.width, [.word v], unit⟩] (checkedSize k v)

-- Use exactly the receiver and helper from the native write programs.
-- The table holds the transaction that owns the BtreeMut root slot.
def writeTable (name : Data) (c : Config) (before : Data) :=
  Data.fields [name, .token 4, Update.account c before]

def setup (c : Config) (before : Data) : Event :=
  ⟨.newEdit, Update.loans c before, Update.operation c before⟩

def merge : Event := ⟨.merge, [.fields [.token 8], .token 5], unit⟩

def validate (k v : Bytes) (out : Data) : Event :=
  ⟨.validate, [.word k.length, .word v.length], out⟩

def inserting (c : Config) (before key value result : Data) : Event :=
  ⟨.insert, [Update.operation c before, key, value], result⟩

def deleting (c : Config) (before key result : Data) : Event :=
  ⟨.delete, [Update.operation c before, key], result⟩

-- Check the rejection branch *before* asking for any storage grants.
-- After calling the helper, merge the local frees even on an error.
def WriteErrors (f : Bool) (c : Config) (before : Data) (k v : Bytes) :=
  Checked k.length v.length ∧
  ∀ name e,
    let a := asValue f k
    let b := asValue f v
    let table := writeTable name c before
    Run .writeInsert [table, a, b] [validate k v (err e)] (err e) ∧
    Run .writeInsert [table, a, b]
      [validate k v (ok unit), setup c before, inserting c before a b (err e), merge] (err e) ∧
    Run .writeRemove [table, a] [setup c before, deleting c before a (err e), merge] (err e)

def Insert (f : Bool) (c : Config) (before : Data) (k v : Bytes) (old : Data) :=
  WriteErrors f c before k v ∧
  ∀ name,
    let a := asValue f k
    let b := asValue f v
    let reply := ok (.fields [old, TreeFlow.guard 0])
    let sizes := checkedSize k.length v.length
    (sizes = ok unit → Run .writeInsert [writeTable name c before, a, b]
      [validate k v sizes, setup c before, inserting c before a b reply, merge] (ok old)) ∧
    (∀ e, sizes = err e → Run .writeInsert [writeTable name c before, a, b]
      [validate k v sizes] (err e))

def Remove (f : Bool) (c : Config) (before : Data) (k : Bytes) (old : Data) :=
  ∀ name,
    let a := asValue f k
    let args := [writeTable name c before, a]
    Run .writeRemove args [setup c before, deleting c before a (ok old), merge] (ok old) ∧
    ∀ e, Run .writeRemove args [setup c before, deleting c before a (err e), merge] (err e)

def EditLaw := (∀ k v, Checked k v) ∧
  ∀ f k v, typed f k → typed f v → ∀ c root, WriteErrors f c root k v

end TableApi
