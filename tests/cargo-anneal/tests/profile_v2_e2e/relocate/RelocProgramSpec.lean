-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocLinksSpec
import MoveMir
import MoveSeq

namespace Reloc.NativeView
open Trusted.MirAst

def Shape (p : Program) (version : Nat) : Prop :=
  p.pointerWidthBits = 64 ∧ p.mirProfileVersion = version ∧
  p.overflowChecks = true ∧ p.panicStrategy = .abort ∧
  (p.bodies.filter Body.isExternal).length = 28

def Dependency (p : Program) (i : Nat) (external : Bool) (path : String) :=
  p.bodies[i]?.map (fun b => (b.isExternal, b.identity)) =
    some (external, stringAppend "rust-path-v1::" path)

-- Most compiler names match directly. For paths with different lifetime
-- spelling, trait qualification or closure notation, record both names.
def AtPath (p : Program) (i : Nat) (x : Instance) (path : String) :=
  Dependency p i false path ∧ Matches p i x

def At (p : Program) (i : Nat) (x : Instance) := AtPath p i x x.identity

def calls0 (p : Program) : Prop :=
  Dependency p 12 true
    "tree_store::page_store::page_manager::PageAllocator::get_page" ∧
  Dependency p 13 true
    "tree_store::page_store::page_manager::PageAllocator::get_page_mut" ∧
  Dependency p 14 true
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" ∧
  Dependency p 15 true
    "tree_store::page_store::base::PageMut::<'_>::memory_mut" ∧
  Dependency p 18 true
    "tree_store::page_store::base::PageTracker::ignore" ∧
  Dependency p 19 true
    "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted" ∧
  Dependency p 20 true
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number" ∧
  Dependency p 21 true
    "drop-glue::<tree_store::page_store::base::PageTracker>" ∧
  Dependency p 22 true
    "drop-glue::<tree_store::page_store::base::PageMut>"

def calls1 (p : Program) : Prop :=
  Dependency p 23 true
    "drop-glue::<tree_store::page_store::base::PageImpl>" ∧
  Dependency p 24 true
    "drop-glue::<tree_store::page_store::page_manager::PageResolver>" ∧
  Dependency p 25 true
    "<tree_store::page_store::page_manager::PageAllocator as core::clone::Clone>::clone" ∧
  Dependency p 28 true
    "drop-glue::<tree_store::page_store::page_manager::PageAllocator>" ∧
  Dependency p 34 false
    "tree_store::page_store::base::PageNumber::serialized_size" ∧
  Dependency p 35 false
    "tree_store::page_store::base::PageNumber::to_le_bytes" ∧
  Dependency p 36 true
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory" ∧
  Dependency p 40 false
    "tree_store::page_store::base::PageNumber::from_le_bytes" ∧
  Dependency p 42 true
    "tree_store::page_store::page_manager::PageAllocator::resolver"

def calls2 (p : Program) : Prop :=
  Dependency p 54 true
    "tree_store::page_store::page_manager::PageResolver::get_page" ∧
  Dependency p 62 true
    "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone" ∧
  Dependency p 82 true
    "snapshot::<alloc::sync::Arc<[u8]>>::bytes" ∧
  Dependency p 83 true
    "shared::<db::TransactionGuard>::clone" ∧
  Dependency p 84 true
    "shared::<db::TransactionGuard>::drop" ∧
  Dependency p 85 true
    "index::<tree_store::page_store::base::PageNumber>::get" ∧
  Dependency p 86 true
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::clone" ∧
  Dependency p 87 true
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::deref" ∧
  Dependency p 88 true
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::drop"

def calls3 (p : Program) : Prop :=
  Dependency p 89 true
    "queue::<sync::spin::Mutex, tree_store::page_store::base::PageNumber>::lock" ∧
  Dependency p 90 true
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::deref_mut" ∧
  Dependency p 91 true
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::unwrap" ∧
  Dependency p 92 true
    "guard::<sync::spin::MutexGuard, tree_store::page_store::base::PageNumber>::drop"

def instances0 (p : Program) : Prop :=
  At p 38 Input.childCount ∧
  At p 39 Input.childPage ∧
  At p 10 Input.getRoot ∧
  At p 11 Input.header ∧
  At p 1 Input.helper

def instances1 (p : Program) : Prop :=
  At p 27 Input.newTree ∧
  At p 37 Input.openReader ∧
  AtPath p 16 Input.openWriter
    "tree_store::btree_base::BranchMutator::<'b>::new" ∧
  At p 52 Input.readCount ∧
  At p 5 Input.typedWord

def instances2 (p : Program) : Prop :=
  At p 4 Input.typedBytes ∧
  At p 51 Input.typedRootWord ∧
  At p 50 Input.typedRootBytes ∧
  At p 0 Input.untyped ∧
  At p 26 Input.widthBytes

def instances3 (p : Program) : Prop :=
  At p 29 Input.widthWord ∧
  AtPath p 17 Input.writeChild
    "tree_store::btree_base::BranchMutator::<'b>::write_child_page" ∧
  AtPath p 33 Input.writeCount
    "tree_store::btree_base::BranchMutator::<'b>::num_keys"

def Linked (p : Program) (version : Nat) : Prop :=
  Shape p version ∧
  calls0 p ∧ calls1 p ∧ calls2 p ∧ calls3 p ∧
  instances0 p ∧ instances1 p ∧ instances2 p ∧ instances3 p

-- Renumbering is unnecessary. The three codec bodies are leaves
-- with identical arguments, statements and terminators.
def Codecs (p : Program) :=
  p.bodies[34]? = some MoveSeq.body_34 ∧
  p.bodies[35]? = some MoveSeq.body_35 ∧
  p.bodies[40]? = some MoveSeq.body_40

def Both := Linked MoveSeq.program 2 ∧ Linked MoveMir.program 3 ∧
  Codecs MoveSeq.program ∧ Codecs MoveMir.program

end Reloc.NativeView
