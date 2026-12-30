-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCalls

namespace MVCC.SchemaCalls
open Flow MirEvidenceSchemaMir
open MirView (Calls target)

-- TableTree first reads the name using an &str key. The directory and
-- the &[u8] specialization call the same comparison on slice bytes.
def Compare : List Event :=
  [.call 0 "core::cmp::Ord::cmp" [.input 1, .input 2], .returned (.result 0)]

def missing : Value := .op "core::prelude::v1::None" []

def Columns :=
  target body_strOrder 0 = target body_bytesOrder 0 ∧
    MirView.trace body_strOrder [] = some Compare ∧
    MirView.trace body_bytesOrder [] = some Compare ∧
    MirView.trace body_strWidth [] = some [.returned missing] ∧
    MirView.trace body_bytesWidth [] = some [.returned missing] ∧
    MirView.trace body_tableWidth [] = some [.returned missing] ∧
    MirView.trace body_strBytes [] = some [.returned (.input 1)] ∧
    MirView.trace body_sliceBytes [] = some [.returned (.input 1)] ∧
    MirView.trace body_readBytes [] = some [.returned (.input 1)] ∧
    MirView.trace body_sliceName [] =
      some [.call 0 "types::TypeName::internal" [.name "\"&[u8]\""], .returned (.result 0)]

def Parse :=
  Calls MirEvidenceTxReadMir.body_openTable 1 body_resolve ∧
    Calls body_resolve 0 body_resolveUntyped ∧
    Calls body_resolve 8 body_checkMatch ∧
    Calls body_resolveUntyped 9 body_checkNormal ∧
    Calls body_checkMatch 0 body_checkNormal ∧
    Calls body_tableFrom 29 body_headerFrom ∧
    Calls body_headerFrom 4 MirEvidenceBitmapMir.body_pageId ∧
    Calls body_tableTo 10 body_headerTo ∧
    Calls body_tableTo 49 body_typeName ∧ Calls body_tableTo 59 body_typeName

def fetchName : Event :=
  .call 0 "tree_store::btree::Btree::<K, V>::get" [member 1 0, .input 2]

def findName : Event :=
  .call 0 SchemaMir.resolveUntyped.path [.input 1, .input 2, .input 3]

def got (first : Event) (hit : Nat) : List Event :=
  [first, tried 1 0, arm 1 0, .branch (.tag (payload 1)) hit]

def readHeader : List Event :=
  got fetchName 1 ++ [
    .call 8 "tree_store::btree_base::AccessGuard::<'a, V>::value" [component 1 0],
    .call 9 SchemaMir.checkNormal.path [.result 8, .input 3, .input 2],
    tried 10 9]

def typed : List Event :=
  got findName 1 ++ [
    .call 8 SchemaMir.checkMatch.path [component 1 0, .input 3, .input 2],
    tried 9 8]

-- A hit passes the decoded descriptor through the type check. The
-- guard is dropped before returning it. A miss skips both checks.
def Lookup :=
  MirView.trace body_resolveUntyped [0, 1, 0] = some
    (readHeader ++ [arm 10 0, .drop (component 1 0), ok (just (.result 8))]) ∧
  MirView.trace body_resolveUntyped [0, 0] = some (got fetchName 0 ++ [ok missing]) ∧
  MirView.trace body_resolveUntyped [1] = some
    [fetchName, tried 1 0, arm 1 1, errorExit 5 1, .returned (.result 5)] ∧
  MirView.trace body_resolve [0, 1, 0] =
    some (typed ++ [arm 9 0, ok (just (component 1 0))]) ∧
  MirView.trace body_resolve [0, 0] = some (got findName 0 ++ [ok missing]) ∧
  MirView.trace body_resolve [0, 1, 1] = some
    (typed ++ [arm 9 1, errorExit 12 9, .drop (component 1 0),
      .returned (.result 12)]) ∧
  MirView.trace body_resolve [1] = some
    [findName, tried 1 0, arm 1 1, errorExit 5 1, .returned (.result 5)]

def Law := Columns ∧ Parse ∧ Lookup

end MVCC.SchemaCalls
