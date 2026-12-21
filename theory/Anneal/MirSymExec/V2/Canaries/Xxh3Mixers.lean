-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common
public import Anneal.FixedWidth.Exec

/-!
# xxh3 Mixer Canaries (`Anneal.MirSymExec.V2.Canaries.Xxh3Mixers`)

Verifies xxh3's avalanche step against a one-line specification in the
`Anneal.FixedWidth` vocabulary. The proof evaluates the symbolic return value
with `simp` and the vocabulary's `@[simp]` lemmas; it states no bridging
lemma of its own.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries.Xxh3Mixers

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2
open Anneal.FixedWidth

/-- `xxh3_avalanche` from redb's `xxh3.rs`:

```rust
fn xxh3_avalanche(mut x: u64) -> u64 {
    x = xorshift(x, 37);
    x = x.wrapping_mul(0x165667919E3779F9);
    x = xorshift(x, 32);
    x
}
```
-/
@[expose] def xxh3Avalanche (x : U64) : U64 :=
  xorshift (wrappingMul (xorshift x 37) 0x165667919E3779F9) 32

/-- `x >> k` for a `u64` local: Rust types the amount as `i32`. -/
@[expose] def shrConst (l : LocalId) (k : Nat) : Rvalue :=
  .binaryOp .shr (.move ⟨l, []⟩)
    (.constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 k)⟩)

/-- The MIR `anneal-rustc-capture` emits for `xxh3_avalanche` with `xorshift`
inlined: the shift amounts are `i32` constants, and `wrapping_mul` is a
`sysrootCall` that continues in a second block. -/
@[expose] def avalancheBody : Body :=
  mkCanaryBody "rust-path-v1::xxh3_avalanche"
    [u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty] 1
    [ { statements :=
          [ .storageLive 2, .storageLive 3
          , .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨2, []⟩ (shrConst 3 37)
          , .storageDead 3
          , .assign ⟨1, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.move ⟨2, []⟩))
          , .storageDead 2, .storageLive 4, .storageLive 5
          , .assign ⟨5, []⟩ (.use (.copy ⟨1, []⟩)) ]
        terminator := .sysrootCall ⟨.wrappingMul, .i64, false⟩
          [ .move ⟨5, []⟩
          , .constant ⟨u64Ty, .scalar (BitVec.ofNat 128 0x165667919E3779F9)⟩ ]
          ⟨4, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .storageDead 5
          , .assign ⟨1, []⟩ (.use (.move ⟨4, []⟩))
          , .storageDead 4, .storageLive 6, .storageLive 7
          , .assign ⟨7, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨6, []⟩ (shrConst 7 32)
          , .storageDead 7
          , .assign ⟨1, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.move ⟨6, []⟩))
          , .storageDead 6
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
        terminator := .return_ } ]

/-- `xxh3_avalanche` returns `xxh3Avalanche x` for every argument `x`. -/
theorem xxh3_avalanche_verified (q : Query)
    (hv : ValidEntryArgsV2 avalancheBody q) :
    ∃ x : U64, q.args = [u64 x] ∧
      WellFormedV2 (mkCanaryProg avalancheBody) q ∧
      BehaviorV2 (mkCanaryProg avalancheBody) q
        (.returned ⟨u64 (xxh3Avalanche x), q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg avalancheBody) q
        (fun o => o = .returned ⟨u64 (xxh3Avalanche x), q.callerMem⟩) := by
  let ⟨x, ha⟩ := args_u64_of_checkArgs hv.2.1
  refine ⟨x, ha, verify_int_return (p := mkCanaryProg avalancheBody)
    (defId := 0) (fuel := 40) rfl (by decide) hv rfl ha (Nat.le_refl _) rfl
    ?_ ?_⟩ <;> simp [xxh3Avalanche, xorshift]

/-! ## The 64x64 -> 128 multiply

`mul128_and_xor` (`Canaries.IntegerConversions`) widens both operands, takes
the full product, and recombines its halves. These check that each piece
evaluates to its vocabulary term with a plain `simp`. -/

/-- `(x as u128) * (y as u128)` evaluates to `mulWide x y`. -/
theorem eval_mulWide (x y : U64) (base : MemoryState) :
    (SymValV2.binOp .mul (.intCast u128Ty (.arg 0))
        (.intCast u128Ty (.arg 1))).evalFrom [u64 x, u64 y] base =
      some (u128 (mulWide x y)) := by
  simp

/-- `((z >> 64) as u64) ^ (z as u64)` on a `u128` evaluates to
`bxor (u128Hi z) (u128Lo z)`; the shift amount is an `i32` constant, as
rustc emits for `>> 64`. -/
theorem eval_foldHalves (z : U128) (base : MemoryState) :
    (SymValV2.binOp .bitXor
        (.intCast u64Ty (.binOp .shr (.arg 0)
          (.conc (.scalar ⟨.i32, false, BitVec.ofNat 128 64⟩))))
        (.intCast u64Ty (.arg 0))).evalFrom [u128 z] base =
      some (u64 (bxor (u128Hi z) (u128Lo z))) := by
  simp

end Anneal.MirSymExec.V2.Canaries.Xxh3Mixers

end
