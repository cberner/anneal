-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ByteMir
public import Anneal.MirWp.TbCalls
public import Anneal.Redb.PrefixCompare

@[expose] public section

namespace RedbPredicate

open Trusted.MirAst Trusted.MirSemantics ByteMir
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Anneal.Redb.KeyOrder.Prefix

/-!
The predicate of the pinned byte separator holds two promoted locals
with pointers into the current pair. Both arguments are moved into the
monomorphized equality operation. Its Boolean result is returned directly.
-/

structure Pair where
  k : Link
  arg : Val
  tag : TbTagVal
  first : MemPlace
  second : MemPlace
  t : TbTagVal
  u : TbTagVal

abbrev receiver : Val := .ptr ⟨none,1,.isize⟩

abbrev Pair.pc (p : Pair) (s : StateTb) (b i : Nat) (out l r : LocalSlot)
    (lt rt : TbTagVal) :=
  p.k.atPc s 4 b i
    [out, live receiver, live p.arg, .indirect p.first, .indirect p.second, l, r]
    [.none, .ptrTag none, p.tag, p.t, p.u, lt, rt]

abbrev Pair.call (p : Pair) (s : StateTb) (l r : Val) (lt rt : TbTagVal) :=
  p.pc s 0 8 unset (live l) (live r) lt rt

abbrev Pair.done (p : Pair) (s : StateTb) (b : Bool) :=
  p.pc s 1 0 (flag b) unset unset .none .none

private theorem preserve {s u : StateTb} {v : Val} {t : TbTagVal} {x : UInt8}
    (vld : ByteArg s v t x) (h : Preserve s u) : ByteArg u v t x := by
  let ⟨a, b, c, d, e, f⟩ := vld
  exact .intro (a.keep h) (b.keep h) (c.keep h) (d.keep h) (e.keep h) (f.keep h)

/-- The exact `PartialEq` terminator of the predicate, at either
overlapping or disjoint input addresses. The stored result agrees
with the branch used by the common-prefix traversal. -/
theorem predicate (pair : Pair) {s : StateTb} {l r : Val} {lt rt : TbTagVal} {x y : UInt8}
    (left : ByteArg s l lt x) (right : ByteArg s r rt y)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ t, evalStepTbWith program tbProgramMeta 0 (pair.call s l r lt rt) =
        .step (pair.done t (equalByte x y)) ∧ Stable s t := by
  let q := pair.call s l r lt rt
  have view : Stable s q := overlay _ _
  let ⟨t, eq, pres⟩ := compareEq (preserve left view.toPreserve)
    (preserve right view.toPreserve) below
  refine ⟨t, ?_, view.trans pres⟩
  exact eval_core (s' := q) (s'' := t) (d := 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl eq
    (write_at rfl rfl rfl rfl rfl)

/-- Instantiate the static facts needed by the traversal at this
`zip` and `take_while` call. The closure is the fifth captured body. -/
def site (caller : FrameTb) (rest : List FrameTb)
    (l r : PtrVal) (n m : UInt64) (lt rt : TbTagVal) : Site where
  tm := tbProgramMeta
  p := program
  body := body_3
  caller := caller
  rest := rest
  callee := 4
  cb := body_4
  dst := localPlace 12
  target := 10
  layout := ⟨8179579019, 56, 3, [0,16,32]⟩
  pair := ty_7
  env := ty_3
  self := receiver
  l := l
  r := r
  n := n
  m := m
  lt := lt
  rt := rt
  recognized := rfl
  arity := rfl
  locals := ⟨[two, two, three, three], rfl⟩
  receiver := rfl

theorem cursor_type (caller : FrameTb) (rest : List FrameTb)
    (l r : PtrVal) (n m : UInt64) (lt rt : TbTagVal) :
    (site caller rest l r n m lt rt).ty = ty_4 := rfl

end RedbPredicate
