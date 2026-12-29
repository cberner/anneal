-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocNativeSpec
import RelocInput

namespace Reloc.NativeView
open Trusted.MirAst

-- Callee indices in the complete native programs. A missing site blocks
-- the comparison. Closure adapters have their own call conventions.
def direct : Nat → Option Site
  | 0 => some .untyped
  | 1 => some .helper
  | 10 => some .getRoot
  | 11 => some .header
  | 12 => some .getPage
  | 13 => some .getMut
  | 14 => some .memory
  | 15 => some .memoryMut
  | 16 => some .openWriter
  | 17 => some .writeChild
  | 18 => some .ignoreTracker
  | 19 => some .free
  | 20 => some .number
  | 25 => some .cloneAllocator
  | 26 | 29 => some .width
  | 27 => some .newTree
  | 33 => some .writeCount
  | 34 => some .pageSize
  | 35 => some .encode
  | 37 => some .openReader
  | 38 => some .childCount
  | 39 => some .childPage
  | 40 => some .decode
  | 50 | 51 => some .typedRoot
  | 52 => some .readCount
  | 85 => some .lookup
  | 86 => some .cloneQueue
  | 87 => some .lockRef
  | 89 => some .lock
  | 90 => some .listRef
  | 91 => some .unlockResult
  | _ => none

def sites : Native.Sites Site where
  direct := direct
  via := fun _ _ => none
  core := core
  release := fun
    | 21 | 22 | 23 | 28 | 88 | 92 => true
    | _ => false
  unpackArgs := fun _ => false

-- Bind each resolved call to the name in the source projection.
-- At, AtPath and Dependency check the corresponding native slot.
-- Spell out the target when the compiler uses a different notation
-- or the implementation is a primitive.
def sourceName : Nat → String
  | 0 => Input.untyped.identity
  | 1 => Input.helper.identity
  | 10 => Input.getRoot.identity
  | 11 => Input.header.identity
  | 12 => "tree_store::page_store::page_manager::PageAllocator::get_page"
  | 13 => "tree_store::page_store::page_manager::PageAllocator::get_page_mut::<'_>"
  | 14 => "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory"
  | 15 => "tree_store::page_store::base::PageMut::<'_>::memory_mut"
  | 16 => Input.openWriter.identity
  | 17 => Input.writeChild.identity
  | 18 => "tree_store::page_store::base::PageTracker::ignore"
  | 19 => "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted"
  | 20 => "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number"
  | 25 => "<tree_store::page_store::page_manager::PageAllocator as core::clone::Clone>::clone"
  | 26 => Input.widthBytes.identity
  | 27 => Input.newTree.identity
  | 29 => Input.widthWord.identity
  | 33 => Input.writeCount.identity
  | 34 => "tree_store::page_store::base::PageNumber::serialized_size"
  | 35 => "tree_store::page_store::base::PageNumber::to_le_bytes"
  | 37 => Input.openReader.identity
  | 38 => Input.childCount.identity
  | 39 => Input.childPage.identity
  | 40 => "tree_store::page_store::base::PageNumber::from_le_bytes"
  | 50 => Input.typedRootBytes.identity
  | 51 => Input.typedRootWord.identity
  | 52 => Input.readCount.identity
  | 85 => "alloc::collections::BTreeMap::<tree_store::page_store::base::PageNumber, tree_store::page_store::base::PageNumber>::get::<tree_store::page_store::base::PageNumber>"
  | 86 => "<alloc::sync::Arc<sync::spin::Mutex<alloc::vec::Vec<tree_store::page_store::base::PageNumber>>> as core::clone::Clone>::clone"
  | 87 => "<alloc::sync::Arc<sync::spin::Mutex<alloc::vec::Vec<tree_store::page_store::base::PageNumber>>> as core::ops::Deref>::deref"
  | 89 => "sync::spin::Mutex::<alloc::vec::Vec<tree_store::page_store::base::PageNumber>>::lock"
  | 90 => "<sync::spin::MutexGuard<'_, alloc::vec::Vec<tree_store::page_store::base::PageNumber>> as core::ops::DerefMut>::deref_mut"
  | 91 => "core::result::Result::<sync::spin::MutexGuard<'_, alloc::vec::Vec<tree_store::page_store::base::PageNumber>>, sync::spin::PoisonError<sync::spin::MutexGuard<'_, alloc::vec::Vec<tree_store::page_store::base::PageNumber>>>>::unwrap"
  | _ => ""

def Matches (p : Program) (i : Nat) (x : Instance) : Prop :=
  Native.named sites.release x.blocks.length p i sourceName x.symbols ∧
  (p.bodies[i]?).bind
    (Native.project sites none x.arity
      (Native.countLocals x.types) x.blocks.length) =
    some (x.blocks.map (fun b => some (block x.types b)))

end Reloc.NativeView
