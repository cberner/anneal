-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Replacing one function by another (`Trusted.MirSemantics.Equivalence`)

`ReplacesV2 old f new g` says that the function `g` of the program `new` can
take the place of the function `f` of the program `old`. A specification states
it in `SpecsV2.property`, for example for a function and an optimized version of
it: `property p := ReplacesV2 p "rust-path-v1::f" p "rust-path-v1::g"`.

Both functions get the same arguments and the same caller memory, and these are
arbitrary ones that `ValidEntryArgsV2` admits. Every such call of either
function is safe: it has no undefined behavior, and it leaves its caller no
dangling reference (`AlwaysSafeV2`). What else `g` guarantees depends on what
`f` does:

- `f` returns: `g` returns, too, in every execution. The return value and the
  complete memory of the caller afterwards are the same.
- `f` panics, by an abort or by unwinding: `g` may panic, return any result, or
  run forever.
- `f` runs forever: `g` may do anything that is safe, as for a panic.

So `g` may return where `f` panics, for example because it skips an index
operation that is out of bounds. If `ReplacesV2 new g old f` holds as well, both
return for the same arguments, with the same results. Even then, `g` may run
forever where `f` panics, or panic in another way.

All this holds on every machine of the target. A program for x86 can ask at run
time which CPU features the machine has. The answers can be any, but both
programs get the same ones.

These definitions mention only one kind of outcome, `TerminalOut.returned`.
Every other way to end an execution counts as a panic here.

`ReplacesV2` compares values, not what callers do with them:

- A struct or an enum has the same key, layout and field types in both programs.
  The key is a 32-bit hash of its path, and capture refuses two types with one
  key only within a program. The model does not record the names of fields and
  variants. If `new` declares two fields in another order, equal values can have
  another meaning. Review changes of the types in the signature.
- If the result has methods, or is a closure, their code can be different in
  `new`. State a claim for each of these functions too.

The model has no limit for the heap or the call stack, so `g` may need more of
both than `f`.

The model numbers allocations in the order in which a function makes them, and a
box or a vector contains the number of its buffer. Constants and locals have
numbers as well if a function takes references or raw pointers to them, moves or
drops only a part of them, or changes the variant of an enum in place. So if `f`
gives its caller a new buffer, `g` can replace it only if `g` allocates the same
number of times before that buffer.

The model gives allocation `n` the address `n * 2^32` (`allocBaseAddr`), but no
claim depends on that, because such an address can only be cast back to a
pointer (`bodyConfinesAddressesV2`). `ReplacesV2` even holds for no function
that can reach a cast of a pointer into an allocation to an integer:
`AlwaysSafeV2` covers callers with allocations of any number, and from `2^32`
on, the model refuses this cast. So neither function exposes an allocation. A
bound on the numbers in `validCallerMemory` would change this.

`ReplacesV2` also refuses programs that cast an integer to a pointer
(`noIntToPtrCastV2`). Such a pointer can access the allocation at this address
only if a cast to an integer has exposed it before. The executions that a claim
is about start without exposed allocations, but a caller may have exposed some
(#221). `ValidEntryArgsV2` leaves out a few more states that a caller can reach
only with unsafe code, such as an enum whose tag is a byte of a stored pointer.
No claim covers a call in such a state.

Profile v2 does not check Rust's aliasing rules. So `g` may read or write memory
that `f` leaves alone, if the contents are the same in the end. If unsafe code
of a caller has other pointers to this memory, such an access can lead to
undefined behavior.
-/

mutual
  /-- Whether a value of type `ty` can hold or point to something that
  `ReplacesV2` cannot compare, unless it is behind a trait object
  (`tyListHasDynV2`). `SameInterfaceV2` refuses such types, because equal
  values can have different effects:

  - A function pointer is the index of a body in its own program
    (`Rvalue.reifyFnPtr`), and the same index can be another function in
    another program. A function item stands for the code of its program, too.
  - The model does not record the text that a function writes to a
    `core::fmt::Formatter` (`CoreCallOp.fmtWriteStr`).
  - Two functions that return `UnsafeCell::new(&1)` and `UnsafeCell::new(&2)`
    have the same `Out`, because it has only the numbers of these constants.
    The step that returns refuses a pointer to a constant
    (`hasEscapingRodataPtr`), but it does not look inside a cell or an atomic.
    So all cells and atomics are refused, even those with plain data.
  - The type of an opaque handle (`MirTy.opaqueHandle`) shows the size of a
    struct, but not its fields. The struct can have other fields in another
    program, and then equal bytes have another meaning.

  A boxed error (`MirTy.opaqueBoxedError`) and a panic location
  (`MirTy.opaquePanicLocation`) are opaque, too, but a function can only hand on
  the ones that it gets from its caller. So equal ones are the same object. -/
  noncomputable def tyHasIncomparableV2 : MirTy → Bool
    | .fnDef _ | .fnPtr _ | .fmtFormatter | .unsafeCell _ | .atomic _
    | .opaqueHandle _ => true
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasIncomparableV2 fs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p | .recAdt _ p =>
      tyHasIncomparableV2 p
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .simd _ _ _ | .unit | .never
    | .char | .str | .ordering | .enum _ | .recSelf _ | .dynTrait _
    | .dynMetadata _ | .opaqueBoxedError | .opaquePanicLocation
    | .unsupported => false

  /-- Elementwise `tyHasIncomparableV2`. -/
  noncomputable def tyListHasIncomparableV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasIncomparableV2 t || tyListHasIncomparableV2 ts
end

/-- Whether `body` casts no integer to a pointer. No other operation depends on
which allocations are exposed (`findExposedAllocAt`).

For example, `a as *const u8` and `core::ptr::null::<u8>().wrapping_add(a)` give
the same pointer in every execution that a claim is about, because nothing is
exposed there. But if a caller has exposed the allocation at the address `a`, it
can read this allocation only through the first pointer. -/
noncomputable def noIntToPtrCastV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign _ (.cast .intToPtr _ _) => false
      | _ => true))

/-- The execution `(p, q)` returns `out`, and nothing else can happen: it has no
undefined behavior, every outcome that it reaches is `.returned out`, it does
not run forever, and it does reach `.returned out`. -/
noncomputable def AlwaysReturnsV2 (p : Program) (q : Query) (out : Out) :
    Prop :=
  SatisfiesPostV2 p q (fun outcome => outcome = .returned out) ∧
  ¬ DivergesV2 p q ∧
  BehaviorV2 p q (.returned out)

/-- Every valid call of `body`, at index `defId` in `p`, is safe for its caller,
even if `body` is an `unsafe fn`. The call has no undefined behavior
(`BodyVerifiedV2`), and it leaves no dangling reference in the memory of the
caller (`BodyLeavesCallerSafeV2`). As in `LeavesCallersSafeV2`, the second part
only concerns a body that can store a reference there.

`ReplacesV2` also needs the second part to compare results. An `Out` has the
number of the allocation that a stored reference points to, but the bytes of
this allocation only if the caller can use it. Two functions that store
references to different constants would have the same `Out`.

A function whose calls are all safe cannot store a raw pointer there, if
`SameInterfaceV2` admits its parameters. Behind a reference, the type of an
ordinary local (`isSupportedV2LocalTy`) has a raw pointer only in an atomic, and
atomics are refused. A raw pointer argument may dangle, so a write through it
has undefined behavior in some valid call. -/
noncomputable def AlwaysSafeV2 (p : Program) (defId : DefId) (body : Body) :
    Prop :=
  BodyVerifiedV2 p defId body (fun _ => True) ∧
  (bodyStoresRefsV2 body = true →
    BodyLeavesCallerSafeV2 p defId body (fun _ => True))

/-- `old` and `new` were compiled for the same target and CPU features, with the
same overflow checks and the same panic strategy. -/
noncomputable def SameBuildV2 (old new : Program) : Prop :=
  old.target = new.target ∧
  old.targetFeature = new.targetFeature ∧
  old.overflowChecks = new.overflowChecks ∧
  old.panicStrategy = new.panicStrategy

/-- Code that calls the function `a` can call the function `b` instead, in an
`unsafe` block if `b` is an `unsafe fn`: both have the same return type,
parameter types and calling convention, and `b` needs no CPU feature that `a`
does not need. A `MirTy` has no lifetimes and no trait bounds, and capture gives
some types of the library the `MirTy` of another one, such as that of `*mut T`
to a `NonNull<T>`. So the compiler can still refuse the new call.

Only types that any local may have (`isSupportedV2LocalTy`) are admitted. The
model also runs functions with a few special signatures that have other types
(`byteViewLocalsV2`, `prefixLocalsV2`), such as a `Vec` of pairs of `&[u8]`.
The step that returns refuses a pointer to a constant (`hasEscapingRodataPtr`),
but it does not look into the buffer of a `Vec`, because an ordinary one has no
references there. So two functions that return such pairs of different constants
could have the same `Out`.

Trait objects are refused, too, because what they mean depends on the vtables of
each program. `tyHasIncomparableV2` names the remaining types that are
refused. -/
noncomputable def SameInterfaceV2 (a b : Body) : Prop :=
  a.argumentCount = b.argumentCount ∧
  a.locals.take (a.argumentCount + 1) = b.locals.take (b.argumentCount + 1) ∧
  (a.locals.take (a.argumentCount + 1)).all isSupportedV2LocalTy = true ∧
  tyListHasDynV2 (a.locals.take (a.argumentCount + 1)) = false ∧
  tyListHasIncomparableV2 (a.locals.take (a.argumentCount + 1)) = false ∧
  a.abi = b.abi ∧
  coversX86 a.targetFeature b.targetFeature = true

/-- `ReplacesV2` on one machine. On x86, it is one where every detector of a CPU
feature gives the answer that `old` and `new` record in it. Names are
`Body.identity` keys, and each names one body.

1. The programs come from the same build and cast no integer to a pointer, and
   the functions have the same interface.
2. Every valid call of either function is safe (`AlwaysSafeV2`).
3. Whenever `f` returns `out`, `g` always returns `out`.

The introduction of this module spells out what follows when `f` panics or runs
forever. -/
noncomputable def ReplacesOnMachineV2 (old : Program) (f : String)
    (new : Program) (g : String) : Prop :=
  SameBuildV2 old new ∧
  bodiesHaveUniqueIdentities old.bodies = true ∧
  bodiesHaveUniqueIdentities new.bodies = true ∧
  old.bodies.all noIntToPtrCastV2 = true ∧
  new.bodies.all noIntToPtrCastV2 = true ∧
  ∃ (i : DefId) (a : Body) (j : DefId) (b : Body),
    stringBeq a.identity f = true ∧
    stringBeq b.identity g = true ∧
    SameInterfaceV2 a b ∧
    AlwaysSafeV2 old i a ∧
    AlwaysSafeV2 new j b ∧
    ∀ (q : Query) (out : Out),
      ValidEntryArgsV2 a q →
      BehaviorV2 (entryProgForBody old i) q (.returned out) →
      AlwaysReturnsV2 (entryProgForBody new j) q out

/-- The function named `g` in `new` can replace the function named `f` in `old`,
on every machine (`ReplacesOnMachineV2`).

Capture records the answer `false` in every detector of an x86 feature, and
`everyX86Machine` puts the answers of each machine into the captured program,
but not into the program of another revision. So this definition does it for
both programs. It changes nothing in a program without detectors. -/
noncomputable def ReplacesV2 (old : Program) (f : String) (new : Program)
    (g : String) : Prop :=
  ∀ has : X86Feature → Bool,
    ReplacesOnMachineV2 (onX86Machine old has) f (onX86Machine new has) g

end Trusted.MirSemantics

end
