-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeBlockSpec
import RelocCode

namespace Reloc.NativeView

def part : Part → Native.Part
  | .deref => .deref
  | .field i => .field i
  | .variant i => .variant i
  | .index i => .index i

def address (p : Place) : Native.Address := ⟨p.slot, p.parts.map part⟩

def arg : Operand → Native.Arg
  | .copy p => .copy (address p)
  | .move p => .move (address p)
  | .bits n => .bits n
  | .unit => .unit
  | .byteRef n => .byteRef n

def binary : Bin → Trusted.MirAst.BinOp
  | .add => .addWithOverflow
  | .mul => .mulWithOverflow
  | .eq => .eq
  | .lt => .lt
  | .le => .le
  | .ge => .ge

def expr : Expr → Native.Expr
  | .use x _ => .use (arg x)
  | .borrow p m => .borrow (address p) m
  | .metadataPtr p => .metadataPtr (address p)
  | .len x => .len (arg x)
  | .widen x => .widen (arg x)
  | .unsize x => .unsize (arg x)
  | .variant p => .variant (address p)
  | .binary op x y => .binary (binary op) (arg x) (arg y)
  | .fields (.tagged i) xs => .fields (some i) (xs.map arg)
  | .fields _ xs => .fields none (xs.map arg)

def statements : List Stmt → Native.Code
  | [] => []
  | .bind p x :: xs => .assign (address p) (expr x) :: statements xs
  | .live i :: xs => .live i :: statements xs
  | .dead i :: xs => .dead i :: statements xs
  | .mention _ :: xs => .nop :: statements xs

-- A projected drop may refer to a late local of a large function.
def localType : List String → Nat → Option String
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs, n+8 => localType xs n
  | xs, i => xs[i]?

-- Use the local type from the independent rustc view. Dependency in
-- RelocProgramSpec checks each destructor identity in both captures.
def releases (types : List String) (a : Native.Address) (pc : Nat) : Native.Glue :=
  match a.parts, localType types a.slot with
  | [], some "tree_store::page_store::base::PageTracker" =>
    .send 21 (.original a) (.done pc)
  | [], some "tree_store::page_store::base::PageMut<'_>" =>
    .send 22 (.original a) (.done pc)
  | [], some "tree_store::page_store::base::PageImpl" =>
    .send 23 (.original a) (.done pc)
  | [], some "sync::spin::MutexGuard<'_, alloc::vec::Vec<tree_store::page_store::base::PageNumber>>" =>
    .send 92 (.original a) (.done pc)
  | [], some "tree_store::btree::UntypedBtreeMut" =>
    -- Drop the allocator before the deferred-free queue.
    .move (.original ⟨a.slot, [.field 0]⟩) (.send 28 (.saved 0 [])
      (.move (.original ⟨a.slot, [.field 2]⟩) (.send 88 (.saved 1 []) (.done pc))))
  | _, _ => .unknown

def block (types : List String) (b : Block) : Native.Block Site :=
  let code := statements b.code
  match b.exit with
  | .jump pc => (code, .jump pc)
  | .switch x arms last => (code, .switch (arg x) arms last)
  | .check x expect pc => (code, .check (arg x) expect pc)
  | .call site args dst pc => (code, .call site (args.map arg) dst pc)
  | .drop p pc => (code, .release (releases types (address p) pc))
  | .return_ => (code, .done)
  | .unreachable_ => (code, .dead)
  | .halted => ([], .aborted)

def core : Trusted.MirAst.CoreCallOp → Option Site
  | .memSizeOf (.int .i64 false) => some .wordSize
  | .memSizeOf (.int .i128 false) => some .sumSize
  | .sliceIndexRange .shared (.int .i8 false) => some .index
  | .sliceIndexRange .mut (.int .i8 false) => some .indexMut
  | .arrayTryFromSlice (.int .i8 false) 2 => some .array2
  | .arrayTryFromSlice (.int .i8 false) 8 => some .array8
  | .resultUnwrap (.array (.int .i8 false) 2) _ => some .unwrap2
  | .resultUnwrap (.array (.int .i8 false) 8) _ => some .unwrap8
  | .tryBranchResult _ _ => some .branch
  | .fromResidualResult _ _ => some .residual
  | .sliceCopyFromSlice (.int .i8 false) => some .copySlice
  | .rangeIntoIter => some .iter
  | .rangeNext => some .next
  | .optionUnwrap _ => some .unwrapPage
  | .vecPush => some .push
  | .intFromLeBytes .i16 false => some .read16
  | .intToLeBytes .i128 false => some .write128
  | _ => none

end Reloc.NativeView
