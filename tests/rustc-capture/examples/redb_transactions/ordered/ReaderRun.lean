-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagRun

namespace MVCC.ReaderRun
open MirEvidenceTxReadMir TypedCalls TagRun

-- Failures from the two no_std spin locks are conservative service
-- cases. The concrete lock returns Ok whenever it returns. The
-- tracker acquires its lock before reading the current snapshot.
inductive Fault where
  | header
  | tracker
  | snapshot
  | pin
  | success

def Fault.replies : Fault → List (Nat × Bool)
  | .header => [(0, true)]
  | .tracker => [(0, false), (30, true)]
  | .snapshot => [(0, false), (30, false), (31, true)]
  | .pin => [(0, false), (30, false), (31, false), (18, true)]
  | .success => [(0, false), (30, false), (31, false), (18, false)]

def Fault.failed : Fault → Bool
  | .success => false
  | _ => true

def Fault.drops : Fault → List Nat
  | .header => []
  | .tracker => [3]
  | _ => [12, 3]

def outer (lost failed : Bool) : Case :=
  let replies := if lost then [(1, true)] else [(1, false), (8, failed)]
  ⟨body_beginRead, TxReadMir.beginRead, ⟨blank, returns replies⟩, [digit lost],
    ⟨.result (lost || failed), replies, [], []⟩⟩

def acquire (lost : Bool) : Case :=
  ⟨body_allocateRead, TxReadMir.allocateRead, ⟨blank, returns [(2, lost)]⟩, [digit lost],
    ⟨.result lost, [(2, lost)], if lost then [1] else [], []⟩⟩

def register (r : Fault) : Case :=
  ⟨body_registerRead, TxReadMir.registerRead, ⟨blank, returns r.replies⟩,
    r.replies.map fun p => digit p.2, ⟨.result r.failed, r.replies, r.drops, []⟩⟩

def snapshot (failed : Bool) : Case :=
  ⟨body_snapshot, TxReadMir.snapshot,
    ⟨blank, put (returns [(4, failed)]) 0 (.scalar 0)⟩, [0, digit failed],
    ⟨.result failed, [(4, failed)], if failed then [] else [9], []⟩⟩

def tree (present failed : Bool) : Case :=
  let replies := if present then [(1, failed)] else []
  ⟨body_btree, TxReadMir.btree,
    ⟨put blank 1 (.variant (digit present)), returns replies⟩,
    if present then [1, digit failed] else [0],
    ⟨.result (present && failed), replies, if present && failed then [4, 3] else [], []⟩⟩

def directory (failed : Bool) : Case :=
  ⟨body_tableTree, TxReadMir.tableTree, ⟨blank, returns [(1, failed)]⟩, [digit failed],
    ⟨.result failed, [(1, failed)], if failed then [4] else [], []⟩⟩

def build (failed : Bool) : Case :=
  ⟨body_transaction, TxReadMir.transaction, ⟨blank, returns [(3, failed)]⟩, [digit failed],
    ⟨.result failed, [(3, failed)], if failed then [10] else [], []⟩⟩

def guard : Case :=
  ⟨body_newRead, TxReadMir.newRead, ⟨blank, blank⟩, [], ⟨.guard 1, [], [], []⟩⟩

def destructor : Case :=
  ⟨body_guardDrop, TxReadMir.guardDrop, ⟨put blank 1 guard.expected.result, blank⟩,
    [0, 1], ⟨.plain, [], [], []⟩⟩

def deallocate : Case :=
  ⟨body_deallocate, TxReadMir.deallocate, ⟨blank, returns [(0, false)]⟩, [],
    ⟨.plain, [(0, false)], [4], []⟩⟩

def Law :=
  (∀ lost failed, (outer lost failed).Proven) ∧ (∀ lost, (acquire lost).Proven) ∧
    (∀ r, (register r).Proven) ∧ (∀ failed, (snapshot failed).Proven) ∧
    (∀ present failed, (tree present failed).Proven) ∧ (∀ failed, (directory failed).Proven) ∧
    (∀ failed, (build failed).Proven) ∧ guard.Proven ∧ destructor.Proven ∧ deallocate.Proven

end MVCC.ReaderRun
