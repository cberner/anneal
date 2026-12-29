-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanNativeSpec
import ScanMir

namespace Scan.NativeView
open Trusted.MirAst

-- Callee indices in the complete native programs. A missing site blocks
-- the comparison. Closure adapters have their own call conventions.
def direct : Nat → Option Site
  | 0 => some (.invoke .branch)
  | 2 => some (.invoke .adjacent)
  | 21 | 22 => some (.invoke .check)
  | 23 | 24 => some (.invoke .compare)
  | 25 | 26 => some (.invoke .ensure)
  | 27 | 28 => some (.invoke .newCursor)
  | 29 | 30 => some (.invoke .forward)
  | 31 | 32 => some (.invoke .normalize)
  | 33 | 34 => some (.invoke .number)
  | 39 | 40 => some (.invoke .position)
  | 41 | 42 => some (.invoke .backward)
  | 43 | 44 => some (.invoke .seek)
  | 45 | 46 => some (.invoke .child)
  | 47 | 48 => some (.invoke .lowerEntry)
  | 49 | 50 => some (.invoke .cursorMut)
  | 51 | 52 => some (.invoke .advance)
  | 53 | 54 => some (.invoke .close)
  | 55 | 56 => some (.invoke .remaining)
  | 57 | 58 => some (.invoke .empty)
  | 59 | 60 => some (.invoke .within)
  | 61 | 62 => some (.invoke .fromBounds)
  | 63 | 64 => some (.invoke .initSide)
  | 69 | 70 => some (.invoke .nextFrom)
  | 71 | 72 => some (.invoke .inner)
  | 73 | 74 => some (.invoke .opposite)
  | 75 | 76 => some (.invoke .prepare)
  | 77 | 78 => some (.invoke .slot)
  | 79 | 80 => some (.invoke .slotMut)
  | 85 | 86 => some (.invoke .keyBytes)
  | 89 | 90 => some (.invoke .guard)
  | 93 | 94 => some (.invoke .boundsEmpty)
  | 101 => some .memory
  | 102 | 106 => some .width
  | 103 => some .leafNew
  | 104 => some .getPage
  | 108 => some .cloneResolver
  | 112 => some .pageEq
  | 113 => some .pageNo
  | 114 => some .pairs
  | 115 | 116 => some .keyCmp
  | 118 => some .branchNew
  | 119 => some .children
  | 120 => some .childPage
  | 126 => some .clonePage
  | 127 => some .valueStart
  | 128 => some .valueEnd
  | 129 => some .keyEnd
  | 131 | 134 => some .childForKey
  | 137 | 140 | 148 | 151 | 153 | 155 => some (.invoke .latch)
  | 138 | 141 => some (.invoke .prepareLeaf)
  | 139 => some (.invoke .isNext)
  | 142 | 145 => some (.invoke .entry)
  | 143 => some (.invoke .ranges)
  | 144 => some .keyStart
  | 147 | 150 | 171 | 172 => some (.invoke .moveLeaf)
  | 152 | 154 => some (.invoke .seekBody)
  | 156 | 158 => some .find
  | 159 | 160 => some (.invoke .activeMut)
  | 161 | 162 => some (.invoke .pending)
  | 163 | 164 => some (.invoke .active)
  | 173 | 175 | 181 | 183 | 185 | 186 => some (.invoke .fetch)
  | 174 | 176 | 177 | 178 | 182 | 184 => some (.invoke .descend)
  | 190 => some .clear
  | 191 => some .truncate
  | _ => none

def via : CallVia → Nat → Option Site
  | .optionMap, 135 | .optionMap, 136 => some .mapRoot
  | .optionNoneOr, 146 | .optionNoneOr, 149 => some .noneOr
  | _, _ => none

def sites : Native.Sites Site where
  direct := direct
  via := via
  core := core
  release := fun
    | 105 | 107 | 192 => true
    | _ => false
  unpackArgs := fun
    | 173 | 175 | 181 | 183 | 185 | 186 => true
    | _ => false

-- compare_position's final panic_fmt block has no incoming edges in
-- the native program. Its predecessor has already called panicAbort.
def tail : Method → Option Nat
  | .compare => some 25
  | _ => none

-- Bind each resolved call to the name in the source projection.
-- At, AtPath and Dependency check the corresponding native slot.
-- Spell out the target when the compiler uses a different notation
-- or the implementation is a primitive. The two Option adapters
-- have the same closure location at both key types, so also check
-- the caller that instantiated them.
def sourceName (caller : Nat) : Nat → String
  | 0 => Mir.slices15.name
  | 2 => Mir.slices18.name
  | 21 => Mir.slices20.name
  | 22 => Mir.words20.name
  | 23 => Mir.slices26.name
  | 24 => Mir.words26.name
  | 25 => Mir.slices9.name
  | 26 => Mir.words9.name
  | 27 => Mir.slices48.name
  | 28 => Mir.words48.name
  | 29 => Mir.slices21.name
  | 30 => Mir.words21.name
  | 31 => Mir.slices29.name
  | 32 => Mir.words29.name
  | 33 => Mir.slices28.name
  | 34 => Mir.words28.name
  | 39 => Mir.slices27.name
  | 40 => Mir.words27.name
  | 41 => Mir.slices5.name
  | 42 => Mir.words5.name
  | 43 => Mir.slices43.name
  | 44 => Mir.words43.name
  | 45 => Mir.slices16.name
  | 46 => Mir.words16.name
  | 47 => Mir.slices17.name
  | 48 => Mir.words17.name
  | 49 => Mir.slices22.name
  | 50 => Mir.words22.name
  | 51 => Mir.slices4.name
  | 52 => Mir.words4.name
  | 53 => Mir.slices35.name
  | 54 => Mir.words35.name
  | 55 => Mir.slices25.name
  | 56 => Mir.words25.name
  | 57 => Mir.slices52.name
  | 58 => Mir.words52.name
  | 59 => Mir.slices36.name
  | 60 => Mir.words36.name
  | 61 => Mir.slices51.name
  | 62 => Mir.words51.name
  | 63 => Mir.slices42.name
  | 64 => Mir.words42.name
  | 69 => Mir.slices1.name
  | 70 => Mir.words1.name
  | 71 => Mir.slices2.name
  | 72 => Mir.words2.name
  | 73 => Mir.slices3.name
  | 74 => Mir.words3.name
  | 75 => Mir.slices39.name
  | 76 => Mir.words39.name
  | 77 => Mir.slices41.name
  | 78 => Mir.words41.name
  | 79 => Mir.slices24.name
  | 80 => Mir.words24.name
  | 85 => Mir.slices37.name
  | 86 => Mir.words37.name
  | 89 => Mir.slices7.name
  | 90 => Mir.words7.name
  | 93 => Mir.slices53.name
  | 94 => Mir.words53.name
  | 101 => "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory"
  | 102 => "<&[u8] as types::Value>::fixed_width"
  | 103 => "tree_store::btree_base::LeafAccessor::<'_>::new"
  | 104 => "tree_store::page_store::page_manager::PageResolver::get_page"
  | 106 => "<u64 as types::Value>::fixed_width"
  | 108 => "<tree_store::page_store::page_manager::PageResolver as core::clone::Clone>::clone"
  | 112 => "<tree_store::page_store::base::PageNumber as core::cmp::PartialEq>::eq"
  | 113 => "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number"
  | 114 => "tree_store::btree_base::LeafAccessor::<'_>::num_pairs"
  | 115 => "<&[u8] as types::Key>::compare"
  | 116 => "<u64 as types::Key>::compare"
  | 118 => "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::new"
  | 119 => "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::count_children"
  | 120 => "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_page"
  | 126 => "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone"
  | 127 => "tree_store::btree_base::LeafAccessor::<'_>::value_start"
  | 128 => "tree_store::btree_base::LeafAccessor::<'_>::value_end"
  | 129 => "tree_store::btree_base::LeafAccessor::<'_>::key_end"
  | 131 => "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<&[u8]>"
  | 134 => "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<u64>"
  | 135 => if caller = 15 then
      "core::option::Option::<tree_store::btree_base::BtreeHeader>::map::<tree_store::page_store::base::PageNumber, {closure@src/tree_store/btree.rs:1321:27: 1321:30}>"
    else ""
  | 136 => if caller = 16 then
      "core::option::Option::<tree_store::btree_base::BtreeHeader>::map::<tree_store::page_store::base::PageNumber, {closure@src/tree_store/btree.rs:1321:27: 1321:30}>"
    else ""
  | 137 => Mir.slices19.name
  | 138 => Mir.slices10.name
  | 139 => Mir.slices12.name
  | 140 => Mir.words19.name
  | 141 => Mir.words10.name
  | 142 => Mir.slices6.name
  | 143 => Mir.slices8.name
  | 144 => "tree_store::btree_base::LeafAccessor::<'_>::key_start"
  | 145 => Mir.words6.name
  | 146 => if caller = 31 then
      "core::option::Option::<&tree_store::btree_cursor::Leaf>::is_none_or::<{closure@src/tree_store/btree_cursor.rs:557:25: 557:31}>"
    else ""
  | 147 => Mir.slices31.name
  | 148 => Mir.slices30.name
  | 149 => if caller = 32 then
      "core::option::Option::<&tree_store::btree_cursor::Leaf>::is_none_or::<{closure@src/tree_store/btree_cursor.rs:557:25: 557:31}>"
    else ""
  | 150 => Mir.words31.name
  | 151 => Mir.words30.name
  | 152 => Mir.slices45.name
  | 153 => Mir.slices44.name
  | 154 => Mir.words45.name
  | 155 => Mir.words44.name
  | 156 => "tree_store::btree_base::LeafAccessor::<'_>::position::<&[u8]>"
  | 158 => "tree_store::btree_base::LeafAccessor::<'_>::position::<u64>"
  | 159 => Mir.slices23.name
  | 160 => Mir.words23.name
  | 161 => Mir.slices38.name
  | 162 => Mir.words38.name
  | 163 => Mir.slices40.name
  | 164 => Mir.words40.name
  | 171 => Mir.slices11.name
  | 172 => Mir.words11.name
  | 173 => Mir.slices33.name
  | 174 => Mir.slices32.name
  | 175 => Mir.words33.name
  | 176 => Mir.words32.name
  | 177 => Mir.slices46.name
  | 178 => Mir.words46.name
  | 181 => Mir.slices14.name
  | 182 => Mir.slices13.name
  | 183 => Mir.words14.name
  | 184 => Mir.words13.name
  | 185 => Mir.slices47.name
  | 186 => Mir.words47.name
  | 190 => "alloc::vec::Vec::<tree_store::btree_cursor::Branch>::clear"
  | 191 => "alloc::vec::Vec::<tree_store::btree_cursor::Branch>::truncate"
  | _ => ""

def Matches (p : Program) (i : Nat) (x : Instance) : Prop :=
  Native.named sites.release x.blocks.length p i (sourceName i) x.targets ∧
  (p.bodies[i]?).bind
    (Native.project sites (tail x.method) x.arguments
      (Native.countLocals x.types) x.blocks.length) =
    some (x.blocks.map (fun b => some (block x.method b)))

end Scan.NativeView
