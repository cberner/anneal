-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryGateSpec

namespace Direct.Resume
open Spec Dispatch TreeFlow PlanDelete Trusted.MirAst

abbrev Next := Nat → Regs → Prop

-- Run the original block up to a core call outside Dispatch's
-- fragment. Check the operation and all the inputs before resuming
-- at its own return target, with just the destination changed.
def core (b : Body) (op : CoreCallOp) (args : List Data) (out : Data)
    (next : Next) (pc : Nat) (s : Regs) :=
  ∃ block t ops dst k,
    b.basicBlocks[pc]? = some block ∧
    statements s block.statements = some t ∧
    block.terminator =
      .coreCall op ops ⟨dst, []⟩ (some k) .unreachable ∧
    operands t ops = some args ∧ next k (put t dst (some out))

-- TrivialClone on u8 copies every initialized byte of the slice.
-- The value projection records the contents of the fresh allocation.
def copyBytes (b : Body) (bs : Bytes) :=
  core b (.vec (.fromSlice (.int .i8 false) true)) [.bytes bs] (.bytes bs)

-- Arc::deref lends the same tracker. The vector of pages to free
-- belongs to the transaction. Each push reserves one slot and adds
-- exactly the recorded page to that list. Its contents are private.
def borrow (b : Body) :=
  core b .arcServiceRef [tracking] tracking

def queue (b : Body) (p : Page) :=
  core b .vecPush [.token 5, num p] unit

-- delete_key requests no key guard. Evaluate the captures too, but
-- check that bool::then skips its closure and returns None.
def skip (b : Body) (id : Nat) (args : List Data)
    (next : Next) (pc : Nat) (s : Regs) :=
  ∃ block t ops dst k,
    b.basicBlocks[pc]? = some block ∧
    statements s block.statements = some t ∧
    block.terminator =
      .callVia .boolThen id ops ⟨dst, []⟩ (some k) .unreachable ∧
    operands t ops = some [boolean false, .fields args] ∧
    next k (put t dst (some absent))

def untilCall (b : Body) (es : List Event) (next : Next) : Next :=
  fun pc s => Dispatch.Path b (fun _ => False) next pc s es

def returned (b : Body) (es : List Event) (value : Data) : Next :=
  fun pc s => Dispatch.Run b value pc s es

end Direct.Resume
