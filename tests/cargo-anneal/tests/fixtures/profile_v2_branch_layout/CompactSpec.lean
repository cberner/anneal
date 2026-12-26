-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseMir
import PageInputSpec

namespace Compact
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

-- The last argument is the hole range or the end of the live data.
-- The tail helper leaves the source cursor unchanged.
inductive Site where
  | hole
  | tail

abbrev fn : Site → Nat
  | .hole => 17
  | .tail => 18

def name : Site → String
  | .hole =>
    "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::compact_before_hole"
  | .tail =>
    "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::compact_tail"

structure Input where
  page : Bytes
  src : Nat
  dst : Nat
  stop : Nat
  resume : Nat

structure Bounded (a : Input) : Prop where
  small : a.page.length < 2 ^ 63
  dest : a.dst ≤ a.src
  order : a.src ≤ a.stop
  limit : a.stop ≤ a.resume
  bound : a.resume ≤ a.page.length

def cursor (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

noncomputable def cell (id n : Nat) : Allocation :=
  ⟨id, 3, .mut, (encodeUInt profileV2TargetEndian 8 n).map
    (fun b => AllocByte.init b none), true⟩

noncomputable def memory (page : Bytes) (src dst : Nat) : CallerMemory :=
  ⟨[⟨1, 0, .mut, storage page, true⟩, cell 2 src, cell 3 dst]⟩

def arg (c : Site) (a : Input) : Val :=
  match c with
  | .hole => .range (UInt64.ofNat a.stop) (UInt64.ofNat a.resume)
  | .tail => word a.stop

noncomputable def query (c : Site) (a : Input) : Query :=
  ⟨[view a.page, .ptr (cursor 2), .ptr (cursor 3), arg c a],
    memory a.page a.src a.dst⟩

def next (c : Site) (a : Input) :=
  match c with
  | .hole => a.resume
  | .tail => a.src

-- Read the complete run from the original page even on overlapping moves.
def moved (a : Input) : Bytes :=
  let len := a.stop - a.src
  a.page.take a.dst ++ (a.page.drop a.src).take len ++
    a.page.drop (a.dst + len)

noncomputable def output (c : Site) (a : Input) :=
  memory (moved a) (next c a) (a.dst + (a.stop - a.src))

structure Returns (c : Site) (a : Input) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? EraseMir.program.bodies
    (fn c) = some b ∧ b.identity = name c ∧
      BodyStaticAdmittedTb EraseMir.program b = true ∧
      ValidEntryArgsTb b (query c a)
  exactResult :
    let p := entryProgForBody EraseMir.program (fn c)
    let mi := EraseMir.tbProgramMeta
    let q := query c a
    let result := TerminalOut.returned ⟨.unit, output c a⟩
    WellFormedTbWith p mi q ∧ ¬ DivergesTbWith p mi q ∧
      BehaviorTbWith p mi q result ∧
      ∀ o, BehaviorTbWith p mi q o → o = result

def Law (c : Site) : Prop := ∀ a, Bounded a → Returns c a

end Compact
