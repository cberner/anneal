-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanLinksSpec
import RangeMir
import RangeSeq

namespace Scan.NativeView
open Trusted.MirAst

def Shape (p : Program) (version : Nat) : Prop :=
  p.pointerWidthBits = 64 ∧ p.mirProfileVersion = version ∧
  p.overflowChecks = true ∧ p.panicStrategy = .abort ∧
  (p.bodies.filter Body.isExternal).length = 13

def Dependency (p : Program) (i : Nat) (external : Bool) (path : String) :=
  p.bodies[i]?.map (fun b => (b.isExternal, b.identity)) =
    some (external, stringAppend "rust-path-v1::" path)

-- Most compiler names match directly. For paths with different lifetime
-- spelling, trait qualification or closure notation, record both names.
def AtPath (p : Program) (i : Nat) (x : Instance) (path : String) :=
  Dependency p i false path ∧ Matches p i x

-- Split the longest UTF-8 names at the outer stringAppend boundary
-- used by capture so the comparison stays within kernel recursion limits.
def AtLong (p : Program) (i : Nat) (x : Instance) (a b : String) :=
  p.bodies[i]?.map (fun v => (v.isExternal, v.identity)) =
    some (false, stringAppend a b) ∧ Matches p i x

def At (p : Program) (i : Nat) (x : Instance) := AtPath p i x x.name

def calls0 (p : Program) : Prop :=
  Dependency p 93 true
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" ∧
  Dependency p 94 false
    "<&[u8] as types::Value>::fixed_width" ∧
  Dependency p 95 false
    "tree_store::btree_base::LeafAccessor::<'a>::new" ∧
  Dependency p 96 true
    "tree_store::page_store::page_manager::PageResolver::get_page" ∧
  Dependency p 97 true
    "drop-glue::<tree_store::page_store::base::PageImpl>" ∧
  Dependency p 98 false
    "<u64 as types::Value>::fixed_width" ∧
  Dependency p 99 true
    "drop-glue::<tree_store::page_store::page_manager::PageResolver>" ∧
  Dependency p 100 true
    "<tree_store::page_store::page_manager::PageResolver as core::clone::Clone>::clone" ∧
  Dependency p 104 false
    "<tree_store::page_store::base::PageNumber as core::cmp::PartialEq>::eq"

def calls1 (p : Program) : Prop :=
  Dependency p 105 true
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number" ∧
  Dependency p 106 false
    "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" ∧
  Dependency p 107 false
    "<&[u8] as types::Key>::compare" ∧
  Dependency p 108 false
    "<u64 as types::Key>::compare" ∧
  Dependency p 109 true
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory" ∧
  Dependency p 110 false
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::new" ∧
  Dependency p 111 false
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::count_children" ∧
  Dependency p 112 false
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_page" ∧
  Dependency p 118 true
    "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone"

def calls2 (p : Program) : Prop :=
  Dependency p 119 false
    "tree_store::btree_base::LeafAccessor::<'a>::value_start" ∧
  Dependency p 120 false
    "tree_store::btree_base::LeafAccessor::<'a>::value_end" ∧
  Dependency p 121 false
    "tree_store::btree_base::LeafAccessor::<'a>::key_end" ∧
  Dependency p 123 false
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<&[u8]>" ∧
  Dependency p 126 false
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<u64>" ∧
  Dependency p 136 false
    "tree_store::btree_base::LeafAccessor::<'a>::key_start" ∧
  Dependency p 148 false
    "tree_store::btree_base::LeafAccessor::<'_>::position::<&[u8]>" ∧
  Dependency p 150 false
    "tree_store::btree_base::LeafAccessor::<'_>::position::<u64>" ∧
  Dependency p 176 true
    "snapshot::<alloc::sync::Arc<[u8]>>::bytes"

def calls3 (p : Program) : Prop :=
  Dependency p 177 true
    "shared::<db::TransactionGuard>::drop" ∧
  Dependency p 178 true
    "path::<tree_store::btree_cursor::Branch>::clear" ∧
  Dependency p 179 true
    "path::<tree_store::btree_cursor::Branch>::truncate" ∧
  Dependency p 180 true
    "path::<tree_store::btree_cursor::Branch>::drop"

def instances0 (p : Program) : Prop :=
  AtLong p 6 Mir.words0
    "rust-path-v1::<tree_store::btree_cursor_range::BtreeCursorRange<"
    "u64, u64> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back" ∧
  At p 66 Mir.words1 ∧
  At p 68 Mir.words2 ∧
  At p 70 Mir.words3 ∧
  At p 52 Mir.words4

def instances1 (p : Program) : Prop :=
  At p 42 Mir.words5 ∧
  At p 137 Mir.words6 ∧
  At p 86 Mir.words7 ∧
  AtPath p 135 Mir.words8
    "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges" ∧
  At p 26 Mir.words9

def instances2 (p : Program) : Prop :=
  AtLong p 133 Mir.words10
    "rust-path-v1::tree_store::btree_cursor::prepare_leaf::<u64, u64, {closure@tree_s"
    "tore::btree_cursor::Cursor::<u64, u64>::ensure_has_entry::{closure#0}}>" ∧
  AtLong p 160 Mir.words11
    "rust-path-v1::tree_store::btree_cursor::move_to_adjacent_leaf::<u64, u64, {closu"
    "re@tree_store::btree_cursor::Cursor::<u64, u64>::ensure_has_entry::{closure#0}}>" ∧
  At p 131 Mir.words12 ∧
  AtLong p 172 Mir.words13
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<u64, u64, {closure"
    "@tree_store::btree_cursor::Cursor::<u64, u64>::ensure_has_entry::{closure#0}}>" ∧
  At p 171 Mir.words14

def instances3 (p : Program) : Prop :=
  At p 0 Mir.words15 ∧
  At p 46 Mir.words16 ∧
  At p 48 Mir.words17 ∧
  At p 2 Mir.words18 ∧
  At p 132 Mir.words19

def instances4 (p : Program) : Prop :=
  At p 22 Mir.words20 ∧
  At p 30 Mir.words21 ∧
  At p 50 Mir.words22 ∧
  At p 152 Mir.words23 ∧
  At p 76 Mir.words24

def instances5 (p : Program) : Prop :=
  At p 56 Mir.words25 ∧
  At p 24 Mir.words26 ∧
  At p 40 Mir.words27 ∧
  At p 34 Mir.words28 ∧
  At p 32 Mir.words29

def instances6 (p : Program) : Prop :=
  AtLong p 143 Mir.words30
    "rust-path-v1::tree_store::btree_cursor::Cursor::<u64, u64>::latc"
    "h_errors::<core::option::Option<tree_store::btree_cursor::Leaf>>" ∧
  AtLong p 142 Mir.words31
    "rust-path-v1::tree_store::btree_cursor::move_to_adjacent_leaf::<u64, u64, {closu"
    "re@tree_store::btree_cursor::Cursor::<u64, u64>::normalize_forward_gap::{closure#1}}>" ∧
  AtLong p 164 Mir.words32
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<u64, u64, {closure"
    "@tree_store::btree_cursor::Cursor::<u64, u64>::normalize_forward_gap::{closure#1}}>" ∧
  At p 163 Mir.words33 ∧
  At p 141 Mir.words34

def instances7 (p : Program) : Prop :=
  At p 54 Mir.words35 ∧
  At p 60 Mir.words36 ∧
  At p 82 Mir.words37 ∧
  At p 154 Mir.words38 ∧
  At p 72 Mir.words39

def instances8 (p : Program) : Prop :=
  At p 156 Mir.words40 ∧
  At p 74 Mir.words41 ∧
  At p 64 Mir.words42 ∧
  At p 44 Mir.words43 ∧
  At p 147 Mir.words44

def instances9 (p : Program) : Prop :=
  At p 146 Mir.words45 ∧
  AtLong p 166 Mir.words46
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<u64, u64, {closure"
    "@tree_store::btree_cursor::Cursor::<u64, u64>::seek_to::{closure#0}::{closure#0}}>" ∧
  At p 174 Mir.words47 ∧
  At p 28 Mir.words48 ∧
  AtLong p 8 Mir.words49
    "rust-path-v1::<tree_store::btree_cursor_range::BtreeCursorRange<"
    "u64, u64> as core::iter::traits::iterator::Iterator>::next"

def instances10 (p : Program) : Prop :=
  At p 16 Mir.words50 ∧
  At p 62 Mir.words51 ∧
  At p 58 Mir.words52 ∧
  At p 90 Mir.words53 ∧
  At p 128 Mir.words54

def instances11 (p : Program) : Prop :=
  AtLong p 5 Mir.slices0
    "rust-path-v1::<tree_store::btree_cursor_range::BtreeCursorRange<&[u8], &[u8]> as"
    " core::iter::traits::double_ended::DoubleEndedIterator>::next_back" ∧
  At p 65 Mir.slices1 ∧
  At p 67 Mir.slices2 ∧
  At p 69 Mir.slices3 ∧
  At p 51 Mir.slices4

def instances12 (p : Program) : Prop :=
  At p 41 Mir.slices5 ∧
  At p 134 Mir.slices6 ∧
  At p 85 Mir.slices7 ∧
  AtPath p 135 Mir.slices8
    "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges" ∧
  At p 25 Mir.slices9

def instances13 (p : Program) : Prop :=
  AtLong p 130 Mir.slices10
    "rust-path-v1::tree_store::btree_cursor::prepare_leaf::<&[u8], &[u8], {closure@tr"
    "ee_store::btree_cursor::Cursor::<&[u8], &[u8]>::ensure_has_entry::{closure#0}}>" ∧
  AtLong p 159 Mir.slices11
    "rust-path-v1::tree_store::btree_cursor::move_to_adjacent_leaf::<&[u8], &[u8], {c"
    "losure@tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::ensure_has_entry::{closure#0}}>" ∧
  At p 131 Mir.slices12 ∧
  AtLong p 170 Mir.slices13
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<&[u8], &[u8], {clo"
    "sure@tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::ensure_has_entry::{closure#0}}>" ∧
  At p 169 Mir.slices14

def instances14 (p : Program) : Prop :=
  At p 0 Mir.slices15 ∧
  At p 45 Mir.slices16 ∧
  At p 47 Mir.slices17 ∧
  At p 2 Mir.slices18 ∧
  At p 129 Mir.slices19

def instances15 (p : Program) : Prop :=
  At p 21 Mir.slices20 ∧
  At p 29 Mir.slices21 ∧
  At p 49 Mir.slices22 ∧
  At p 151 Mir.slices23 ∧
  At p 75 Mir.slices24

def instances16 (p : Program) : Prop :=
  At p 55 Mir.slices25 ∧
  At p 23 Mir.slices26 ∧
  At p 39 Mir.slices27 ∧
  At p 33 Mir.slices28 ∧
  At p 31 Mir.slices29

def instances17 (p : Program) : Prop :=
  AtLong p 140 Mir.slices30
    "rust-path-v1::tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::"
    "latch_errors::<core::option::Option<tree_store::btree_cursor::Leaf>>" ∧
  AtLong p 139 Mir.slices31
    "rust-path-v1::tree_store::btree_cursor::move_to_adjacent_leaf::<&[u8], &[u8], {c"
    "losure@tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::normalize_forward_gap::{closure#1}}>" ∧
  AtLong p 162 Mir.slices32
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<&[u8], &[u8], {clo"
    "sure@tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::normalize_forward_gap::{closure#1}}>" ∧
  At p 161 Mir.slices33 ∧
  At p 138 Mir.slices34

def instances18 (p : Program) : Prop :=
  At p 53 Mir.slices35 ∧
  At p 59 Mir.slices36 ∧
  At p 81 Mir.slices37 ∧
  AtLong p 153 Mir.slices38
    "rust-path-v1::tree_store::btree_cursor_range::Slot::<tree_store:"
    ":btree_cursor::Cursor<&[u8], &[u8]>>::is_uninitialized" ∧
  At p 71 Mir.slices39

def instances19 (p : Program) : Prop :=
  At p 155 Mir.slices40 ∧
  At p 73 Mir.slices41 ∧
  At p 63 Mir.slices42 ∧
  At p 43 Mir.slices43 ∧
  At p 145 Mir.slices44

def instances20 (p : Program) : Prop :=
  At p 144 Mir.slices45 ∧
  AtLong p 165 Mir.slices46
    "rust-path-v1::tree_store::btree_cursor::descend_to_position::<&[u8], &[u8], {clo"
    "sure@tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::seek_to::{closure#0}::{closure#0}}>" ∧
  At p 173 Mir.slices47 ∧
  At p 27 Mir.slices48 ∧
  AtLong p 7 Mir.slices49
    "rust-path-v1::<tree_store::btree_cursor_range::BtreeCursorRange<"
    "&[u8], &[u8]> as core::iter::traits::iterator::Iterator>::next"

def instances21 (p : Program) : Prop :=
  At p 15 Mir.slices50 ∧
  At p 61 Mir.slices51 ∧
  At p 57 Mir.slices52 ∧
  At p 89 Mir.slices53 ∧
  At p 127 Mir.slices54

def Linked (p : Program) (version : Nat) : Prop :=
  Shape p version ∧
  calls0 p ∧ calls1 p ∧ calls2 p ∧ calls3 p ∧
  instances0 p ∧ instances1 p ∧ instances2 p ∧ instances3 p ∧
  instances4 p ∧ instances5 p ∧ instances6 p ∧ instances7 p ∧
  instances8 p ∧ instances9 p ∧ instances10 p ∧ instances11 p ∧
  instances12 p ∧ instances13 p ∧ instances14 p ∧ instances15 p ∧
  instances16 p ∧ instances17 p ∧ instances18 p ∧ instances19 p ∧
  instances20 p ∧ instances21 p

def Both := Linked RangeSeq.program 2 ∧ Linked RangeMir.program 3

end Scan.NativeView
