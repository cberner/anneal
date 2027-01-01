-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeBlockSpec
import ScanCodeSpec

namespace Scan.NativeView

def part : Projection → Native.Part
  | .deref => .deref
  | .field i => .field i
  | .variant i => .variant i
  | .index i => .index i

def address (p : Place) : Native.Address := ⟨p.slot, p.parts.map part⟩

def arg : Arg → Native.Arg
  | .copy p => .copy (address p)
  | .move p => .move (address p)
  | .bits n => .bits n
  | .unit | .asSlice | .someFn => .unit
  | .ordering n => .byteRef n
  | .text => .text

def binary : Binary → Trusted.MirAst.BinOp
  | .add => .addWithOverflow
  | .sub => .subWithOverflow
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .gt => .gt
  | .ge => .ge
  | .div => .div

def expr : Expr → Native.Expr
  | .use x _ => .use (arg x)
  | .borrow p m => .borrow (address p) m
  | .discr p => .variant (address p)
  | .len x => .len (arg x)
  | .binary op x y => .binary (binary op) (arg x) (arg y)
  | .aggregate tag xs => .fields tag (xs.map arg)
  | .closure _ xs => .fields none (xs.map arg)

-- Only compare_position's unit temporary 41 belongs exclusively to
-- the formatting tail. PanicFormatErasure replaces its two storage
-- markers outside that tail with Nops. Require both in place.
def statements (m : Method) : List Statement → Native.Code
  | [] => []
  | .assign p x :: xs => .assign (address p) (expr x) :: statements m xs
  | .live i :: xs =>
    (match m, i with | .compare, 41 => .nop | _, _ => .live i) :: statements m xs
  | .dead i :: xs =>
    (match m, i with | .compare, 41 => .nop | _, _ => .dead i) :: statements m xs
  | .mention _ :: xs => .nop :: statements m xs

def below (p : Native.Address) (path : List Native.Part) : Native.Source :=
  .original ⟨p.slot, p.parts ++ path⟩

-- Cursor owns its path, an optional leaf and a resolver. An enclosing
-- Option copies the active payload into the first scratch slot. Check
-- the nested leaf discriminant before releasing its page, and require
-- both branches to release the same resolver.
def cursorDrop (field : List Native.Part → Native.Source)
    (first pc : Nat) : Native.Glue :=
  let resolver (i : Nat) :=
    Native.Glue.move (field [.field 3]) (.send 107 (.saved i []) (.done pc))
  let leaf := Native.Glue.move (field [.field 2, .variant 1, .field 0])
    (.move (.saved (first+1) [.field 0]) (.send 105 (.saved (first+2) [])
      (resolver (first+3))))
  .move (field [.field 1]) (.send 192 (.saved first [])
    (.someCase (field [.field 2]) leaf (resolver (first+1))))

def releases (m : Method) (p : Native.Address) (replace : Bool)
    (pc : Nat) : Native.Glue :=
  match m, replace with
  | .fromBounds, false => .raw p pc
  | .descend, false => .send 105 (.original p) (.done pc)
  | .inner, false =>
    .move (below p [.field 0]) (.send 105 (.saved 0 []) (.done pc))
  | .initSide, false => cursorDrop (below p) 0 pc
  | .initSide, true | .close, true =>
    .someCase (.original p) (.copy (below p [.variant 1, .field 0])
      (cursorDrop (.saved 0) 1 pc)) (.done pc)
  | .normalize, true | .prepareLeaf, true | .seekBody, true =>
    .someCase (.original p) (.copy (below p [.variant 1, .field 0])
      (.move (.saved 0 [.field 0]) (.send 105 (.saved 1 []) (.done pc)))) (.done pc)
  | _, _ => .unknown

-- A zero-argument callback has no native tuple operand. Check that
-- the final source assignment initializes exactly the moved tuple.
def emptyTuple (slot : Nat) (xs : List Statement) : Bool :=
  match xs.reverse with
  | .assign ⟨i, []⟩ (.aggregate none []) :: _ => slot == i
  | _ => false

-- The function items and the empty FnMut argument tuple are implicit in
-- the respective native operations. A formatting call immediately before
-- a panic has no successful successor in either value semantics.
def block (m : Method) (b : Block) : Native.Block Site :=
  let code := statements m b.statements
  match b.exit with
  | .jump pc => (code, .jump pc)
  | .switch x arms last => (code, .switch (arg x) arms last)
  | .check x expect pc => (code, .check (arg x) expect pc)
  | .call .boundMap [x, .asSlice] dst pc => (code, .call .boundMap [arg x] dst pc)
  | .call .mapSome [x, .someFn] dst pc => (code, .call .mapSome [arg x] dst pc)
  | .call (.invoke .seekBody) [x, .move ⟨i, []⟩] dst pc =>
    let args := if emptyTuple i b.statements then [arg x] else [arg x, .move ⟨i, []⟩]
    (code, .call (.invoke .seekBody) args dst pc)
  | .call .abort [.text] 68 25 => ([], .aborted)
  | .call site args dst pc => (code, .call site (args.map arg) dst pc)
  | .drop p r pc => (code, .release (releases m (address p) r pc))
  | .done => (code, .done)
  | .dead => (code, .dead)
  | .abort _ => ([], .aborted)

def core : Trusted.MirAst.CoreCallOp → Option Site
  | .tryBranchResult _ _ => some .resBranch
  | .fromResidualResult _ _ => some .resResidual
  | .optionExpect _ => some .expect
  | .optionBorrow .mut _ => some .asMut
  | .optionBorrow .shared _ => some .asRef
  | .tryBranchOption _ => some .optBranch
  | .fromResidualOption _ => some .optResidual
  | .vecLen => some .len
  | .rangeRev => some .rev
  | .rangeIntoIter => some .rangeIntoIter
  | .sliceIntoIter => some .zipIntoIter
  | .rangeNext => some .revNext
  | .vecIndex => some .index
  | .vecIndexMut => some .indexMut
  | .resultMapSome => some .mapSome
  | .optionUnwrap _ => some .unwrap
  | .strToString => some .abort
  | .vecPushPath => some .push
  | .numCheckedSub .isize false => some .checkedSub
  | .boolThenSome => some .thenSome
  | .resultIsErr _ _ => some .errTest
  | .orderingEq false => some .orderEq
  | .refIntOrdCmp .isize false => some .indexCmp
  | .vecDeref => some .deref
  | .sliceIter => some .iter
  | .sliceZip => some .zip
  | .sliceNext => some .zipNext
  | .boundAsRef => some .boundRef
  | .boundMapBytes => some .boundMap
  | .orderingTest .ge => some .ge
  | .orderingTest .gt => some .gt
  | .orderingTest .le => some .le
  | .orderingTest .lt => some .lt
  | .rangeClone => some .cloneSpan
  | .sliceIndexRange .shared (.int .i8 false) => some .slice
  | .optionIsSome _ => some .someTest
  | .optionIsNone _ => some .noneTest
  | .vecNew _ => some .newPath
  | _ => none

end Scan.NativeView
