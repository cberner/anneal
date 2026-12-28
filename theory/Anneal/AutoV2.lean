-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.AutoV2.Infer
public import Anneal.AutoV2.Program

public section

/-!
# Automatic safety proofs for Profile v2 (`Anneal.AutoV2`)

`programVerified_auto` proves `ProgramVerifiedV2` for a whole program, and
`safe_auto` proves `BodyVerifiedV2` for one body:

```lean
open Anneal.AutoV2

public theorem verify : Expected.claim := by
  refine ⟨rfl, programVerified_auto (autoProgram_each (by decide +kernel) ?_)
    True.intro⟩
  repeat (first | exact .nil | refine .cons (by decide +kernel) ?_)
```

`True.intro` proves the property of the specification. Loops need no invariant
from the user. This proof checks each body in a declaration of its own. If the
checker rejects a body, the goal that remains is a list that starts with it. For
a program with few bodies, `programVerified_auto (by decide +kernel) True.intro`
does the same in one step.

## Method

For every body, the checker computes a certificate: a description of the frame
on entry to each block (`Infer`). `acceptAll` then runs every block once from
its description (`Check`). A certificate that passes is an invariant of
execution (`Sound`, `Preserve`, `PreserveCall`), so the body is safe for every
valid `Query` (`Verify`). Only the check matters for soundness, and the kernel
evaluates it.

* `Frame` says what a description means. A local holds a value with known
  facts, or lives in an allocation of its own. The memory of the caller is
  described only by the types of the references that point to it.
* `Leaves` and `Pointee` take the memory behind a reference apart, down to
  integers, arrays of integers and `Vec`s of integers. A part of any other type
  is one leaf: it is valid, and the checker lets nothing change it. `Owned`
  shows that such a part stays valid, since the trusted walk over what it owns
  reads only allocations that do not change. An enum is such a part, so it keeps
  its variant. After a branch on the variant, the body may borrow the payload
  (`Tagged`, `EnumRef`).
* `Load`, `Operand`, `Scalar`, `ScalarRvalue`, `Aggregate`, `Borrow`,
  `SliceIndex`, `Unsize` and `ConstRef` read places and evaluate rvalues.
  `Table` finds the least and the greatest entry of a constant array, because an
  entry may be the next index. `Stmt`, `Write` and `Hazard` execute statements.
* `Core` dispatches core library calls to `CoreScalar`, `CoreConvert`,
  `CoreVec`, `VecOwned`, `CoreRange`, `CoreSlice`, `CoreSub`, `CoreSwap`,
  `CoreZip` and `CoreTable`. `Item` takes the items of a zipped iterator apart.
  `StepCall`, `CallArgs` and `MutSpans` handle calls between bodies, whose
  callees are checked for every valid argument.
* `Entry`, `EntryArgs`, `EntryApart` and `OwnerArgs` show that the frame of
  every valid `Query` fits the description of block 0. They choose the positions
  of the caller's memory that the body may write. A slice that is `Apart` has
  none of them, so it can be zipped with a `&mut` slice.

## What decides that an outcome is safe

Returning, panicking and running forever are all safe, because `WellFormedV2`
only excludes undefined behavior. `StepOk` in `Sound` is the only place that
states this. `unwindOk` in `Panic` is the only place that decides which unwind
actions the checker can follow after a panic.

## Limits

The theorems are about the default machine of `Trusted.MirSemantics.Boundary`:
little-endian, with the data layout of x86-64. They do not fit a program for any
other machine, and `cargo anneal verify` refuses to use them for one.

The checker answers `false` for whatever it does not know, so a new statement,
rvalue, type or core call stays sound without a change here. It covers integers,
`bool`, `char`, structs, tuples, `Option`, references, and arrays, slices and
`Vec`s of integers. A struct may have fields of other types if the body does not
use them. The elements of a `Vec` may themselves be structs or `Vec`s, which the
body can read but not change. If a field of a struct behind a reference is an
enum whose variants have fields, the body can match on it and take a shared
reference to a field of the variant, as in `if let Some(ref tail) = self.tail`.
This includes an `Option` if its payload is a struct.

It rejects raw pointers other than `Vec` buffers, closures, trait objects, and
also:

* Calls of `unsafe` library functions, except for `get_unchecked` with an index
  on a constant array of unsigned integers that has at most 1024 bytes. The
  range of the index must show that it is in bounds. The checker computes ranges
  for constants, for entries of such an array, and for casts, `+`, `-` and `*`.
  An `if` before the call does not help, because it compares a copy of the
  index.
* Programs with a call of one of their own `unsafe` functions, because
  `programVerified_auto` does not prove `CallSiteSafetyV2`. `safe_auto` accepts
  such a call. It checks the callee for every valid argument, but it only proves
  `BodyVerifiedV2`.
* An assignment through a reference that changes more than one integer. The
  integer may be a field, or an element of an array, a slice or a `Vec`.
* Local arrays that start as `[x; N]` or whose elements are assigned, and arrays
  and slices of anything but integers.
* Locals that hold another enum than `Option`, references to an `Option` or an
  enum, and `Box`.
* A change of an enum behind a reference, and a copy of a field of its variant
  or a `&mut` to it.
* References to a type that can contain a `Box<dyn Error + Send + Sync>`, even
  if the body does not use this field.
* Functions that take or return a `Vec` by value, functions that return
  references, and parameters with a reference inside, such as `Option<&T>`.
  If a function can store a reference in the memory of its caller, for example
  through a `&mut Option<&T>`, the claim also contains `LeavesCallersSafeV2`,
  which this module does not prove.
* Borrows of a local that holds a byte slice and counters, such as
  `struct Reader<'a> { bytes: &'a [u8], position: usize }`, because the
  semantics also checks the slice behind such a borrow.
* Two parameters of which one gives access to a `Vec` through `&mut`, and the
  other is a `&mut` or reaches a `Vec`.
* A call from one body to another that passes a `&mut` together with another
  reference.
* Every core call that `absCore` in `Core` does not list, such as `checked_add`,
  `wrapping_add`, `Vec::push`, `slice::get`, and adapters of slice iterators
  other than `zip`. A `&mut` slice can be zipped only with a shared slice that
  is a parameter or a part of one, and only in a body that no other body calls.
-/
