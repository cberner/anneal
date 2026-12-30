-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowMath
import DeviceCall
import ExtendMir
import MirEvidenceExtendMir

namespace MVCC.GrowOps
open FileGrowth MirView ControllerPath

inductive Failure where
  | resize
  | sync

abbrev Reply := Option Failure

inductive Cell where
  | plain
  | memory (f : Format)
  | file
  | state (f : Format) (x : Layout)
  | header (f : Format) (x : Layout)
  | allocators
  | layout (f : Format) (x : Layout)
  | region (f : Format) (pages : Nat)
  | optional (f : Format) (pages : Nat)
  | number (n : Nat)
  | arithmetic (n : Nat) (condition : Prop)
  | flag (n : Nat) (condition : Prop)
  | reply (failed : Reply)
  | control (failed : Reply)
  | error (failure : Failure)

inductive Effect where
  | calculate (n : Nat) (f : Format)
  | resize (n : Nat)
  | sync
  | allocators (f : Format) (x : Layout)
  | install (f : Format) (x : Layout)

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  effects : List Effect
  due : Prop

-- Keep the caller arguments separate from temporaries. A read
-- of the header near the end should not traverse a list containing
-- assignments to all preceding locals.
def State.locals (s : State) (i : Nat) :=
  if i < 4 then s.initial i else ReplayDevice.resolve s.writes s.initial i

def State.put (s : State) (i : Nat) (v : Cell) : State :=
  let ⟨args, writes, log, due⟩ := s
  if i < 4 then ⟨fun j => bif i == j then v else args j, writes, log, due⟩
  else ⟨args, (i, v) :: writes, log, due⟩

def State.note (s : State) (e : Effect) : State :=
  let ⟨args, writes, log, due⟩ := s
  ⟨args, writes, e :: log, due⟩

def start (f : Format) (x : Layout) (k : Nat) : State :=
  ⟨(fun | 1 => .memory f | 2 => .state f x | 3 => .number k | _ => .plain), [], [], True⟩

def load (s : State) (p : Place) : Cell :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.deref, .field 1 _], .memory _ => .file
  | [.deref, .field 9 _], .memory f => .number f.size
  | [.deref, .field 0 _], .state f x => .header f x
  | [.field 0 _], .arithmetic n _ => .number n
  | [.field 1 _], .arithmetic _ test => .flag 0 test
  | [.variant 1, .field 0 _], .optional f n => .region f n
  | [.variant 1, .field 0 _], .control (some e) => .error e
  | _, _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .flag n _ | .number n => some n
  | _ => none

-- Use symbolic branches to evaluate open terms in the kernel.
-- Each comparison, including Option presence and the length
-- assertion, incurs its actual condition on the operands. A
-- successful report has to prove every one of those conditions.
def compare (r : Route) : String → Nat → Nat → Cell
  | "Gt", x, y =>
    match r with
    | .first => .flag 0 (x ≤ y)
    | _ => .flag 1 (y < x)
  | "Lt", x, y =>
    match r with
    | .fill => .flag 1 (x < y)
    | _ => .flag 0 (y ≤ x)
  | "Ge", x, y => .flag 1 (y ≤ x)
  | "MulWithOverflow", x, y => .arithmetic (x * y) (x * y < GrowMath.word)
  | "AddWithOverflow", x, y => .arithmetic (x + y) (x + y < GrowMath.word)
  | "SubWithOverflow", x, y => .arithmetic (x - y) (y ≤ x)
  | _, _, _ => .plain

def tag (r : Route) : Cell → Cell
  | .optional _ n =>
    match r with
    | .whole => .flag 0 (n = 0)
    | _ => .flag 1 (0 < n)
  | .control none => .number 0
  | .control (some _) => .number 1
  | _ => .plain

def evaluate (r : Route) (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .tag p => tag r (load s p)
  | .binary op a b =>
    match read s a, read s b with
    | .number x, .number y => compare r op x y
    | _, _ => .plain
  | .aggregate "core::prelude::v1::Ok" _ [_] => .reply none
  | _ => .plain

def resize : Reply → Reply
  | some .resize => some .resize
  | _ => none

def primitive (y : Layout) (failure : Reply) (s : State) (i : Nat) :
    String → List Cell → Option State
  | "tree_store::page_store::header::DatabaseHeader::layout", [.header f x] =>
    some (s.put i (.layout f x))
  | "tree_store::page_store::header::DatabaseHeader::page_size", [.header f _] =>
    some (s.put i (.number f.size))
  | "core::convert::Into::into", [.number n]
  | "core::convert::From::from", [.number n] => some (s.put i (.number n))
  | "core::num::<impl u64>::pow", [.number a, .number k] =>
    some (s.put i (.number (a ^ k)))
  | "core::cmp::max", [.number a, .number b] => some (s.put i (.number (max a b)))
  | "tree_store::page_store::layout::DatabaseLayout::full_region_layout", [.layout f _] =>
    some (s.put i (.region f f.capacity))
  | "tree_store::page_store::layout::DatabaseLayout::trailing_region_layout",
      [.layout f x] => some (s.put i (.optional f x.tail))
  | "tree_store::page_store::layout::DatabaseLayout::num_full_regions", [.layout _ x] =>
    some (s.put i (.number x.full))
  | "tree_store::page_store::layout::RegionLayout::num_pages", [.region _ n] =>
    some (s.put i (.number n))
  | "tree_store::page_store::layout::RegionLayout::get_header_pages", [.region f _] =>
    some (s.put i (.number f.header))
  | "tree_store::page_store::layout::RegionLayout::usable_bytes", [.region f n] =>
    some (s.put i (.number (n * f.size)))
  | "tree_store::page_store::layout::DatabaseLayout::usable_bytes", [.layout f x] =>
    some (s.put i (.number (GrowMath.current f x)))
  | "tree_store::page_store::layout::DatabaseLayout::calculate",
      [.number n, .number cap, .number header, .number size] =>
    let f := Format.mk size cap header
    some ((s.put i (.layout f y)).note (.calculate n f))
  | "tree_store::page_store::layout::DatabaseLayout::len", [.layout f x] =>
    some (s.put i (.number (x.len f)))
  | "core::ops::Deref::deref", [.file] => some (s.put i .file)
  | "tree_store::page_store::cached_file::PagedCachedFile::resize", [.file, .number n] =>
    some ((s.put i (.reply (resize failure))).note (.resize n))
  | "tree_store::page_store::cached_file::PagedCachedFile::sync_file", [.file] =>
    some ((s.put i (.reply failure)).note .sync)
  | "core::ops::Try::branch", [.reply e] => some (s.put i (.control e))
  | "core::ops::FromResidual::from_residual", [.error e] =>
    some (s.put i (.reply (some e)))
  | "tree_store::page_store::page_manager::InMemoryState::allocators_mut", [.state ..] =>
    some (s.put i .allocators)
  | "tree_store::page_store::region::Allocators::resize_to", [.allocators, .layout f x] =>
    some ((s.put i .plain).note (.allocators f x))
  | "tree_store::page_store::header::DatabaseHeader::set_layout",
      [.header .., .layout f x] => some ((s.put i .plain).note (.install f x))
  | _, _ => none

def step (r : Route) (y : Layout) (failure : Reply)
    (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (evaluate r s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call f args i _) => primitive y failure s i f.path (args.map (read s))
  | .edge (.check a _ _ _ _) | .edge (.switch a _ _) =>
    match read s a with
    | .flag _ test => some { s with due := s.due ∧ test }
    | .number _ => some s
    | _ => none
  | .edge (.jump _) | .edge .done => some s
  | _ => none

def device (r : Route) (y : Layout) (failure : Reply) : MirEval.Device State :=
  ⟨scalar, step r y failure⟩

end MVCC.GrowOps
