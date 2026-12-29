-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteSpec
import WriteSeq
import ProfileSpec
import GetSeq
import EntryCheckSpec

namespace Update
open Trusted.MirAst

-- Follow both native controller roots through every direct call
-- and callback in their transitive closure. The 227 sentinel for
-- unselected indices intentionally cannot match a well-formed call.
-- In particular, changing a recursive helper while keeping its ABI
-- must invalidate the comparison.
def wordSlots : List Nat :=
  [35, 194, 90, 104, 40, 56, 57, 117, 227, 227, 45, 98, 97,
   188, 14, 17, 72, 62, 223, 222, 224, 218, 171, 169, 153, 138,
   91, 148, 165, 164, 227, 227, 227, 166, 133, 206, 132, 204, 48,
   49, 192, 202, 118, 131, 51, 103, 124, 107, 83, 42, 80, 81,
   123, 146, 152, 129, 82, 122, 79, 102, 195, 105, 128, 112, 69,
   55, 89, 189, 190, 52, 53, 178, 177, 176, 185, 199, 184, 227,
   227, 109, 227, 227, 125, 127, 126, 111, 136, 110, 227, 227, 227,
   227, 227, 227, 227, 227, 227, 227, 60, 76, 77, 68, 66, 75,
   65, 78, 67, 167, 101, 209, 130, 113, 227, 210, 208, 142, 227,
   227, 227, 220, 221, 227, 168, 227, 181, 227, 227, 227, 227, 115,
   64, 139, 151, 70, 150, 198, 183, 182, 149, 96, 227, 227, 227,
   227, 227, 227, 205, 74, 73, 58, 203, 227, 227, 227, 71, 119,
   61, 63, 59, 50, 121, 170, 54, 219, 216, 144, 116, 163, 162,
   172, 47, 108, 100, 120, 114, 227, 227, 217, 227, 106, 197, 180,
   227, 137, 84, 227, 227, 227, 215, 196, 179, 143, 86, 227, 227,
   227, 227, 227]

def byteSlots : List Nat :=
  [93, 156, 155, 227, 41, 32, 194, 90, 104, 40, 56, 57, 117,
   227, 14, 17, 72, 62, 223, 222, 224, 211, 160, 158, 147, 134,
   91, 148, 165, 164, 227, 227, 227, 166, 133, 206, 132, 204, 48,
   49, 192, 202, 118, 131, 51, 103, 124, 107, 83, 42, 80, 81,
   123, 146, 145, 129, 82, 122, 79, 102, 195, 105, 128, 112, 69,
   55, 89, 186, 187, 52, 53, 178, 177, 176, 185, 199, 184, 227,
   227, 109, 227, 227, 125, 127, 126, 111, 136, 110, 227, 227, 227,
   227, 227, 227, 227, 227, 227, 227, 60, 76, 77, 68, 66, 75,
   65, 78, 67, 154, 101, 209, 130, 113, 227, 210, 208, 142, 227,
   227, 227, 213, 214, 227, 157, 227, 175, 227, 227, 227, 227, 115,
   64, 135, 151, 70, 150, 198, 183, 182, 149, 92, 227, 227, 227,
   227, 227, 227, 205, 74, 73, 58, 203, 227, 227, 227, 71, 119,
   61, 63, 59, 50, 121, 159, 54, 212, 201, 141, 116, 163, 162,
   161, 47, 108, 100, 120, 114, 227, 227, 207, 227, 106, 193, 174,
   227, 99, 46, 227, 227, 227, 200, 191, 173, 140, 85, 227, 227,
   227, 227, 227]

-- Split before renumbering. The largest bodies contain nearly
-- 500 blocks, so mapping the entire list in one reduction exceeds
-- the elaborator's recursion budget.
def chunk (b : Body) (i : Nat) :=
  { b with basicBlocks := (b.basicBlocks.drop i).take 32 }

def Complete (slots : List Nat) (b d : Body) :=
  let target := fun i => slots[i]?.getD 227
  let Same := fun i => Dispatch.renumber target (chunk b i) = chunk d i
  b.basicBlocks[512]? = none ∧ d.basicBlocks[512]? = none ∧
  Same 0 ∧ Same 32 ∧ Same 64 ∧ Same 96 ∧
  Same 128 ∧ Same 160 ∧ Same 192 ∧ Same 224 ∧
  Same 256 ∧ Same 288 ∧ Same 320 ∧ Same 352 ∧
  Same 384 ∧ Same 416 ∧ Same 448 ∧ Same 480

def longBody (p : Program) (slots : List Nat) (i : Nat) :=
  ∃ b d, p.bodies[i]? = some b ∧
    WriteSeq.program.bodies[slots[i]?.getD 227]? = some d ∧ Complete slots b d

def closureSlice (p : Program) (slots : List Nat) (start : Nat) :=
  let dest := fun i => slots[i]?.getD 227
  let hits := (List.range' start 6).filter fun i =>
    dest i != 227 && ![85, 86, 180, 183, 189].contains i
  hits.map (fun i => WriteSeq.program.bodies[dest i]?) =
    hits.map (fun i => p.bodies[i]?.map (Dispatch.renumber dest))

def Matched (p : Program) (slots : List Nat) :=
  let Same := closureSlice p slots
  slots.length = 198 ∧ (slots.filter (fun i => i != 227)).length = 148 ∧
  Same 0 ∧ Same 6 ∧ Same 12 ∧ Same 18 ∧ Same 24 ∧
  Same 30 ∧ Same 36 ∧ Same 42 ∧ Same 48 ∧ Same 54 ∧
  Same 60 ∧ Same 66 ∧ Same 72 ∧ Same 78 ∧ Same 84 ∧
  Same 90 ∧ Same 96 ∧ Same 102 ∧ Same 108 ∧ Same 114 ∧
  Same 120 ∧ Same 126 ∧ Same 132 ∧ Same 138 ∧ Same 144 ∧
  Same 150 ∧ Same 156 ∧ Same 162 ∧ Same 168 ∧ Same 174 ∧
  Same 180 ∧ Same 186 ∧ Same 192 ∧
  longBody p slots 85 ∧ longBody p slots 86 ∧
  longBody p slots 180 ∧ longBody p slots 183 ∧ longBody p slots 189

-- Direct also inspects raw continuations outside Dispatch.step.
-- Compare all targets, operands and cleanup bits. Vec::with_capacity
-- for two slices uses a different synthetic layout id between profiles.
-- Compare the actual layout and field types in that case.
def continuation : TerminatorKind → TerminatorKind
  | .coreCall (.vecWithCapacity (.struct_ layout fields)) args dst k u =>
    .coreCall (.vecWithCapacity (.struct_ { layout with id := 0 } fields)) args dst k u
  | term => term

-- V2 uses the general Vec operations for owned byte copies and
-- forward iteration. Tree Borrows still names the specialized operations.
-- Translate just these V2 spellings when comparing continuations.
-- Dispatch.Agree checks the original steps separately in both profiles.
def tbOp : TerminatorKind → TerminatorKind
  | .coreCall (.vec (.fromSlice (.int .i8 false) true)) args dst k u =>
    .coreCall .sliceToVecBytes args dst k u
  | .coreCall op args dst k u =>
    .coreCall (Dispatch.forwardOp op) args dst k u
  | term => term

def frames (term : TerminatorKind → TerminatorKind) (body : Body) :=
  body.basicBlocks.map fun bb =>
    ((fun s => Dispatch.statements s bb.statements), bb.cleanup,
      continuation (term bb.terminator))

def compatible (start : Nat) :=
  let group := fun (p : Program) => (List.range' start 6).filterMap
    (fun i => p.bodies[i]?)
  Dispatch.Agree (group WriteMir.program) (group WriteSeq.program) ∧
  (group WriteMir.program).map (frames id) = (group WriteSeq.program).map (frames tbOp)

def Profiles :=
  let EqAt := compatible
  WriteMir.program.bodies.length = 227 ∧
  EqAt 0 ∧ EqAt 6 ∧ EqAt 12 ∧ EqAt 18 ∧ EqAt 24 ∧
  EqAt 30 ∧ EqAt 36 ∧ EqAt 42 ∧ EqAt 48 ∧ EqAt 54 ∧
  EqAt 60 ∧ EqAt 66 ∧ EqAt 72 ∧ EqAt 78 ∧ EqAt 84 ∧
  EqAt 90 ∧ EqAt 96 ∧ EqAt 102 ∧ EqAt 108 ∧ EqAt 114 ∧
  EqAt 120 ∧ EqAt 126 ∧ EqAt 132 ∧ EqAt 138 ∧ EqAt 144 ∧
  EqAt 150 ∧ EqAt 156 ∧ EqAt 162 ∧ EqAt 168 ∧ EqAt 174 ∧
  EqAt 180 ∧ EqAt 186 ∧ EqAt 192 ∧ EqAt 198 ∧ EqAt 204 ∧
  EqAt 210 ∧ EqAt 216 ∧ EqAt 222

def Recursive :=
  (wordSlots[184]?, wordSlots[192]?) = (some 84, some 86) ∧
  (byteSlots[184]?, byteSlots[192]?) = (some 46, some 85) ∧
  Matched WordProgram.program wordSlots ∧
  Matched ByteProgram.program byteSlots ∧ Profiles

-- The wrapper and controller captures number the same calls differently.
-- Only callees in the checked table can match a controller call. A missing
-- id maps beyond the end of the program, so a new call fails the check.
def wordPorts : List (Nat × Nat) :=
  [(14, 14), (17, 15), (35, 0), (42, 49), (45, 10), (47, 170),
   (48, 38), (49, 39), (50, 159), (51, 44), (52, 69), (53, 70),
   (54, 162), (55, 65), (56, 5), (57, 6), (133, 34), (137, 183),
   (138, 25), (139, 131), (143, 191), (144, 165), (224, 20)]

def bytePorts : List (Nat × Nat) :=
  [(14, 14), (17, 15), (32, 5), (41, 4), (42, 49), (47, 170),
   (48, 38), (49, 39), (50, 159), (51, 44), (52, 69), (53, 70),
   (54, 162), (55, 65), (56, 10), (57, 11), (99, 183), (133, 34),
   (134, 25), (135, 131), (140, 191), (141, 165), (224, 20)]

def port (id : Nat) : List (Nat × Nat) → Nat
  | [] => 198
  | (src, dst) :: ps => if src = id then dst else port id ps

def signature (b : Body) :=
  (b.identity, b.argumentCount, b.locals.take (b.argumentCount + 1),
    b.isUnsafe, b.isExternal)

def Bound (p : Program) (ports : List (Nat × Nat)) :=
  p.bodies.length = 198 ∧
  ports.all (fun x => decide (x.1 < 227 ∧ x.2 < 198)) = true ∧
  ports.map (fun x => WriteSeq.program.bodies[x.1]?.map signature) =
    ports.map (fun x => p.bodies[x.2]?.map signature)

def Controllers :=
  WriteSeq.program.bodies.length = 227 ∧
  Bound WordProgram.program wordPorts ∧ Bound ByteProgram.program bytePorts ∧
  Dispatch.renumber (fun i => port i wordPorts) WriteSeq.body_84 =
    WordProgram.body_184 ∧
  Dispatch.renumber (fun i => port i wordPorts) WriteSeq.body_86 =
    WordProgram.body_192 ∧
  Dispatch.renumber (fun i => port i bytePorts) WriteSeq.body_46 =
    ByteProgram.body_184 ∧
  Dispatch.renumber (fun i => port i bytePorts) WriteSeq.body_85 =
    ByteProgram.body_192

-- One capture contains the mutable and immutable read paths beside
-- the controller entry points. Match every direct callee of new, get
-- and get_helper against the point proof, including closure bodies.
def readPorts : List (Nat × Nat) :=
  [(12, 15), (13, 18), (14, 16), (23, 10), (27, 11), (39, 2),
   (40, 12), (41, 13), (42, 14), (44, 3), (45, 17), (87, 23),
   (88, 24), (91, 32), (92, 33), (94, 35), (95, 36), (96, 37),
   (226, 53)]

-- A mutable tree does not select AccessGuard::value or
-- EitherPage::memory. Every other reader body must match.
def editSlots : List Nat :=
  [22, 26, 39, 44, 2, 3, 227, 227, 147, 153, 23, 27,
   40, 41, 42, 12, 14, 45, 13, 227, 227, 98, 57, 87,
   88, 89, 90, 79, 82, 80, 81, 83, 91, 92, 93, 94,
   95, 96, 97, 145, 146, 123, 148, 149, 150, 70, 151, 152,
   182, 183, 165, 198, 223, 226]

def editReaders :=
  Dispatch.Embedded editSlots [6, 7, 19, 20]
    GetSeq.program WriteSeq.program ∧
  Dispatch.Embedded editSlots [6, 7, 19, 20]
    GetMir.program WriteMir.program

def Readers :=
  editReaders ∧
  GetSeq.program.bodies.length = 54 ∧
  readPorts.all (fun x => decide (x.1 < 227 ∧ x.2 < 54)) = true ∧
  readPorts.map (fun x => WriteSeq.program.bodies[x.1]?.map signature) =
    readPorts.map (fun x => GetSeq.program.bodies[x.2]?.map signature) ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_2 = GetSeq.body_4 ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_3 = GetSeq.body_5 ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_22 = GetSeq.body_0 ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_26 = GetSeq.body_1 ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_39 = GetSeq.body_2 ∧
  Dispatch.renumber (fun i => port i readPorts) WriteSeq.body_44 = GetSeq.body_3

-- Pin the complete set of published entry points and their boundary
-- with the reader and recursive controllers. Include the code that
-- opens a temporary tree and releases its cached page on return.
def Code : Prop :=
  let p := WriteMir.program
  let rust := stringAppend "rust-path-v1::"
  let tree := stringAppend "tree_store::btree::Btree::<"
  let table := stringAppend "tree_store::btree::BtreeMut::<"
  let run := stringAppend "tree_store::btree_mutator::MutateHelper::<'_, '_, "
  let page := stringAppend "tree_store::page_store::page_manager::PageResolver"
  let base := stringAppend "<tree_store::page_store::base::ScopedBorrow"
  let drop := stringAppend "<tree_store::btree_base::AccessGuardMutInPlace<'_, "
  let selected := fun (prog : Program) =>
    [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19,
   29, 30, 31, 23, 32, 33, 34, 27, 35, 36, 37, 46, 84, 45, 85,
   86, 4, 5, 8, 9, 14, 20, 21, 22, 24, 25, 26, 28, 38, 39,
   43, 44, 225, 226].filterMap (fun i => prog.bodies[i]?)
  let wrappers := selected p
  p.pointerWidthBits = 64 ∧ p.mirProfileVersion = 3 ∧
  wrappers = [
   WriteMir.body_0, WriteMir.body_1, WriteMir.body_2, WriteMir.body_3,
   WriteMir.body_6, WriteMir.body_7, WriteMir.body_10, WriteMir.body_11,
   WriteMir.body_12, WriteMir.body_13, WriteMir.body_15, WriteMir.body_16,
   WriteMir.body_17, WriteMir.body_18, WriteMir.body_19, WriteMir.body_29,
   WriteMir.body_30, WriteMir.body_31, WriteMir.body_23, WriteMir.body_32,
   WriteMir.body_33, WriteMir.body_34, WriteMir.body_27, WriteMir.body_35,
   WriteMir.body_36, WriteMir.body_37, WriteMir.body_46, WriteMir.body_84,
   WriteMir.body_45, WriteMir.body_85, WriteMir.body_86, WriteMir.body_4,
   WriteMir.body_5, WriteMir.body_8, WriteMir.body_9, WriteMir.body_14,
   WriteMir.body_20, WriteMir.body_21, WriteMir.body_22, WriteMir.body_24,
   WriteMir.body_25, WriteMir.body_26, WriteMir.body_28, WriteMir.body_38,
   WriteMir.body_39, WriteMir.body_43, WriteMir.body_44, WriteMir.body_225,
   WriteMir.body_226] ∧
  wrappers.filter (fun b => b.isExternal) =
   [WriteMir.body_12, WriteMir.body_13, WriteMir.body_15, WriteMir.body_17,
   WriteMir.body_14, WriteMir.body_21, WriteMir.body_225, WriteMir.body_226] ∧
  wrappers.map (fun b => b.identity) = List.map rust [
    tree "&[u8], &[u8]>::len",
    tree "u64, u64>::len",
    tree "&[u8], &[u8]>::new",
    tree "u64, u64>::new",
    table "&[u8], &[u8]>::insert",
    table "u64, u64>::insert",
    table "&[u8], &[u8]>::remove",
    table "u64, u64>::remove",
    page "::get_page",
    stringAppend "drop-glue::<" (page ">"),
    "tree_store::btree::merge_freed_pages",
    base "<'_> as core::ops::drop::Drop>::drop",
    "drop-glue::<tree_store::page_store::base::PageMut>",
    tree "&[u8], &[u8]>::len::{closure#0}",
    tree "u64, u64>::len::{closure#0}",
    run "&[u8], &[u8]>::new",
    base "<'a> as core::default::Default>::default",
    run "&[u8], &[u8]>::insert",
    "<&[u8] as types::Value>::as_bytes",
    drop "&[u8]> as core::ops::drop::Drop>::drop",
    run "u64, u64>::new",
    run "u64, u64>::insert",
    "<u64 as types::Value>::as_bytes",
    drop "u64> as core::ops::drop::Drop>::drop",
    run "&[u8], &[u8]>::delete",
    run "u64, u64>::delete"] ++ [
    Direct.Calls.insertBytes.identity,
    Direct.Calls.insertWord.identity,
    rust "<u64 as types::Value>::fixed_width",
    Direct.Calls.deleteBytes.identity,
    Direct.Calls.deleteWord.identity] ++ List.map rust [
    table "&[u8], &[u8]>::get",
    table "u64, u64>::get",
    table "&[u8], &[u8]>::len",
    table "u64, u64>::len",
    "drop-glue::<tree_store::page_store::base::PageImpl>",
    table "&[u8], &[u8]>::read_tree",
    "tree_store::page_store::page_manager::PageAllocator::resolver",
    tree "&[u8], &[u8]>::get",
    "<tree_store::btree::Btree<&[u8], &[u8]> as core::ops::drop::Drop>::drop",
    table "u64, u64>::read_tree",
    tree "u64, u64>::get",
    "<tree_store::btree::Btree<u64, u64> as core::ops::drop::Drop>::drop",
    table "&[u8], &[u8]>::get_root",
    tree "&[u8], &[u8]>::get_helper",
    table "u64, u64>::get_root",
    tree "u64, u64>::get_helper",
    "shared::<db::TransactionGuard>::clone",
    "shared::<db::TransactionGuard>::drop"] ∧
  WriteSeq.program.pointerWidthBits = 64 ∧ WriteSeq.program.mirProfileVersion = 2 ∧
  Dispatch.Agree wrappers (selected WriteSeq.program) ∧
  Recursive ∧ Controllers ∧ Readers

end Update
