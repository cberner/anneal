-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.EquivV2.Direct.Auto
public import Anneal.EquivV2.Replace

public section

/-!
# Equivalence proofs for Profile v2 (`Anneal.EquivV2`)

`replaces_auto` proves `ReplacesV2 old f new g`: the function named `g` in the
program `new` can take the place of the function named `f` in `old`. If both
functions are in the captured program, the proof of a specification that states
this is

```lean
public theorem verify : Expected.claim := by
  have safe : Anneal.AutoV2.autoProgram Captured.program = true := by
    decide +kernel
  have property : Spec.specs.property Captured.program :=
    Anneal.EquivV2.replaces_auto safe safe (.inl rfl) (by decide +kernel)
  exact ⟨rfl, Anneal.AutoV2.programVerified_auto safe property⟩
```

If `Anneal.AutoV2` does not support one of the functions, `replaces_of_safe`
takes proofs of `BodyVerifiedV2` for both instead. For two programs, the third
argument is `.inr ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩`.
`Anneal.AutoV2.autoProgram_each` proves `safe` with less memory if the program
has many bodies.

`Direct.replaces_direct_auto` proves the same for more functions: those that
take references to their own locals in different places, for example because
one of them computes a value before a loop, and the other one in the loop with
a method that takes `&self`. It also accepts `TABLE.get_unchecked(i)` in place
of `TABLE[i]` for a constant array. All its hypotheses except `SameBuildV2` have
the proof `by decide +kernel`.

Where the original panics or runs forever, `ReplacesV2` only says that the
replacement is safe. The checker makes use of this: after an assertion of the
original, it knows that the condition was true.

## Method

The checker runs both bodies side by side. It is a relational symbolic executor
whose relation is always the same: both sides have the same memory, and one
table describes the values in the locals of both frames.

* `Table` has one entry for each value. An entry records the right-hand side or
  the core operation that computes its value from other entries. Two locals that
  are computed in the same way get the same entry (`Intern`), whichever side
  they are on. `Normal` puts a right-hand side into a standard form first. It
  sorts the operands of commutative operations, looks through copies, and gets
  the components of a value that was just built (`Built`). It replaces shifts
  and masks (`Shift`), operations with 0 and 1 that return an operand
  (`Neutral`), and comparisons of unsigned integers with zero (`Zero`). `Flat`
  gives an operand that is read through a reference its own entry, so
  `*x ^= y` is the same as `*x = *x ^ y`, and it reads and borrows through the
  first of several references to the same place. `Part` takes the item of an
  iterator apart. `Facts` and `Negated` add what a branch says about its
  condition, and `Known` uses this to give equal booleans the same entry.
* One side may run ahead while it leaves memory unchanged (`Silent`, `Solo`).
  This includes core operations that only read memory (`Reads`, `Nums`), and
  small functions that it calls (`Passed`, `Alone`). A change of memory must be
  the same on both sides (`Effect`, `Prepare`, `Core`, `Together`).
* A change of memory ends what the table says about values in memory, unless it
  is known to be in another allocation (`After`). A store, a step of an iterator
  and a new local each change at most one allocation (`Changes`). A field that
  was read through an argument of the two functions therefore keeps its value
  (`Loads`) while they write to their own locals (`Given`), or to an element of
  a `Vec` in the same struct. So a load can move out of a loop.
* `Explore` follows all pairs of paths. They wait for each other where paths
  join. If both sides wait and only one of them is at the head of a loop, the
  other one goes on, so a loop is matched head to head. If only one side waits,
  the other one may go through its loop again, so an unrolled loop matches the
  original.
* `Infer` finds what is known at each pair of blocks: it starts with the first
  arrival and keeps what all arrivals have in common: which locals are equal,
  how their values were computed, and which conditions hold. This is the
  coupling invariant of a loop. The search ends when all paths from each
  description end at descriptions that it covers. This test (`Check`) is what
  soundness needs, and `Traced` proves that it looked at all paths.
* A call of the same function on both sides, or of two functions that match in
  turn, has the same result. The certificate has one part for each such pair.
  If the sides call different functions, or only one side calls one, then the
  bodies of small functions without loops are entered instead.
* `Sound` proves by induction on the steps of the original that the replacement
  returns the same. `Replace` connects this with `ReplacesV2`.
* A local moves into memory when the first reference to it is taken. So both
  sides have the same memory only if they do this in the same order. `Direct`
  removes the difference first: `Direct.direct p f` is the program `p` in which
  `f`, and the functions that it calls, use such locals without a reference. A
  function that is called with a reference to a local gets its value instead,
  and `next` for a range is a comparison and an addition. A reference to a
  constant also takes memory, so the constant replaces it. `get_unchecked` for a
  constant array becomes a check of the index and a read of the entry, which is
  what `TABLE[i]` is. `Direct.Find` finds the locals. `Direct.Gen` makes the
  program and checks that this is possible, and `Direct.Sound` proves that it
  returns the same as `p`. Then the checker compares two such programs. It also
  has to check that they are safe.

## Limits

As in `Anneal.AutoV2`, the theorems are about little-endian machines with the
data layout of x86-64.

The checker refuses functions that can store a reference in the memory of their
caller, for example through a `&mut Option<&T>`. It also answers `false` for
whatever it does not know, so a new statement, rvalue, type or core call stays
sound without a change here. `opCode` in `Ops` lists the core operations that it
can match, `isCalm` and `readsOnly` in `Reads` those that only read memory, and
`arity` in `Nums` those that only compute a value from integers. Only the last
three may run on one side alone, and if they can panic, only on the side of the
original. The checker does not support unwind edges that run cleanup, drops that
run code, trait objects, indirect calls, or moves out of a part of a local other
than the payload of an `Option`, such as the result of arithmetic with overflow
checks. It reasons about values only as described above. It does not know, for
example, that `(x + y) + z` equals `x + (y + z)`, that `&v[i]` and `&mut v[i]`
are the same address, that `&s[..s.len()]` is all of `s`, or that an iterator
that has returned `None` does so again. After a call that both sides make
together, it knows nothing about memory.

`Direct` supports a reference to a local that is an integer, an array of
integers, a `Range<usize>`, or a struct of these. The function may only read
through the reference, pass it to a function that does so, or call `next` with
it if the local is a range. A constant may have the same types. The function may
read all of it through a reference, or one entry of an array of integers with
`get_unchecked`, but not pass the reference to a function. `okCore` in
`Direct.Core` lists the core operations that the function may call otherwise. A
`for` loop over a range still does not match a `while` loop that counts.
-/
