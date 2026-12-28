-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowSpec
import GuardSpec

namespace Point
open Spec Dispatch

def ok (v : Data) := Data.tagged 0 [v]
def err (e : Data) := Data.tagged 1 [e]

-- A fault is an error returned by the page resolver on this descent.
abbrev Fault := Page → Option Data

def resolvePage (s : Store) (fault : Fault) (p : Page) : Option Data :=
  match fault p with
  | some e => some (err e)
  | none => (s p).map (fun bs => ok (immutable p bs))

def sliceAt (bs : Bytes) (off : Nat → Nat) (i : Nat) :=
  Data.bytes ((bs.drop (off i)).take (off (i + 1) - off i))

-- Leaf and branch accessors read the image in their argument. These
-- are the byte operations of the separately checked field contracts.
-- Only the resolver can supply a new page. No response is indexed by
-- the logical contents or by a purported path through the tree.
def primitive (c : Config) (cmp : Compare) (s : Store) (fault : Fault) :
    Nat → List Data → Option Data
  | 12, [.fields [.page bs, _]] => some (.page bs)
  | 13, [] | 17, [] => some (widthValue c.keyWidth)
  | 14, [.page bs, _, _] => some (leafArgs c bs (readNat 2 (bs.drop 2)))
  | 15, [_, .fields [.word r, .word i, .word o], _] =>
      resolvePage s fault ⟨r, i, o⟩
  | 16, [_] => some unit
  | 25, [.fields [.page bs, _, _, .word n], .word i] =>
      let off := Fields.boundary bs c.valueWidth (Fields.valueTable c n)
        (Fields.valueStart c bs n)
      some (present (.fields [.word (off i), .word (off (i + 1))]))
  | 26, [a] => some a
  | 29, [.fields [_, _, _, n]] => some n
  | 32, [h@(.fields [.page bs, _]), w] =>
      some (.fields [h, .word (readNat 2 (bs.drop 2)), w])
  | 34, [.bytes a, .bytes b] | 38, [.bytes a, .bytes b] =>
      some (comparison (cmp a b))
  | 40, [.fields [.page bs, _, _, .word n], .word i] =>
      some (sliceAt bs (Fields.boundary bs c.keyWidth 4 (keyStart c n)) i)
  | 42, [.fields [_, n, _]] => some n
  | 43, [.fields [.fields [.page bs, _], .word n, _], .word i] =>
      some (present (sliceAt bs (Fields.boundary bs c.keyWidth
        (Fields.branchTable n) (Fields.branchKeyStart c n)) i))
  | 44, [.fields [.fields [.page bs, _], .word n, _], .word i] =>
      some (present (number (readNumber (bs.drop (Fields.childPos n i)))))
  | _, _ => none

def services (c : Config) (cmp : Compare) (s : Store) (fault : Fault) : Answers :=
  fun id args out => primitive c cmp s fault id args = some out

def withinLeaf (fixed : Bool) (raw : Answers) :=
  install (if fixed then 47 else 39) (positionBody fixed) probeMask raw raw

def withinMap (fixed : Bool) (raw : Answers) :=
  install (if fixed then 9 else 8) (withPage fixed) straight raw raw

def withinHelper (fixed : Bool) (raw : Answers) :=
  install (if fixed then 35 else 23) (findBody fixed) straight
    (withinLeaf fixed raw)
    (install (if fixed then 37 else 33) (branchBody fixed) probeMask raw
      (install (if fixed then 36 else 24) (mapper fixed) straight
        (withinMap fixed raw) raw))

def withinGet (fixed : Bool) (raw : Answers) :=
  install (if fixed then 3 else 2) (helper fixed) readMask
    (withinHelper fixed raw)
    (install (if fixed then 11 else 10)
      (if fixed then GetMir.body_11 else GetMir.body_10) straight raw raw)

def Execution (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (fault : Fault) (tree : Data) (q : Bytes) :=
  Full (withinGet fixed (services c cmp s fault)) (getBody fixed) straight
    [tree, asValue fixed q]

end Point
