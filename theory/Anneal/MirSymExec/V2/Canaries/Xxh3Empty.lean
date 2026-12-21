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
public import Anneal.MirSymExec.V2.Canaries.GetU64
public import Anneal.FixedWidth.Exec
public import Anneal.Xxh3.Spec

/-!
# xxh3's Empty-Input Hash (`Anneal.MirSymExec.V2.Canaries.Xxh3Empty`)

Proves redb's `hash64_0`, the XXH3-64 branch for empty input, equal to
`Anneal.Xxh3.xxh3_64 []`:

```rust
fn hash64_0(secret: &[u8], seed: u64) -> u64 {
    let mut result = seed;
    result ^= get_u64(secret, 7);
    result ^= get_u64(secret, 8);
    xxh64_avalanche(result)
}
```

The symbolic executor does not step into callees, so the proof has two
parts:

* The two calls: the captured `get_u64` body (`Canaries.GetU64`), run on the
  default secret, returns the specification's `read64 defaultSecret 56` and
  `read64 defaultSecret 64`. `get_u64` reads only the first 72 bytes, so the
  run uses that prefix of the secret.
* The rest: `hash64_0` with both calls replaced by arguments holding their
  results, and `xxh64_avalanche` inlined, returns
  `avalancheXXH64 (seed ^ w7 ^ w8)` for all `seed`, `w7` and `w8`.

`hash64_0_verified` puts the two together.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries.Xxh3Empty

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2
open Anneal.FixedWidth Anneal.Xxh3

/-! ## The two `get_u64` calls -/

/-- The first 72 bytes of the default secret: as far as `get_u64(secret, 8)`
reads. -/
@[expose] noncomputable def secretPrefix : List AllocByte :=
  ((defaultSecretRows.take 9).flatten).map
    (fun b => .init (UInt8.ofBitVec b) none)

/-- Caller memory holding `secretPrefix` in allocation 1. -/
@[expose] noncomputable def secretMem : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .shared,
      bytes := secretPrefix }]⟩

/-- The call `get_u64(secret, i)`, with `secret` the 72 bytes of
`secretMem`. -/
@[expose] noncomputable def readQuery (i : Nat) : Query :=
  { args := [.slicePtr ⟨some 1, 0, .isize⟩ 72, GetU64.usizeVal i]
    callerMem := secretMem }

/-- `get_u64(secret, 7)` returns secret word 7. -/
theorem read7 :
    execProgV2 GetU64.prog 64 (readQuery 7)
      (fun o => o = .returned ⟨u64 (read64 defaultSecret 56), secretMem⟩) := by
  rfl

/-- `get_u64(secret, 8)` returns secret word 8. -/
theorem read8 :
    execProgV2 GetU64.prog 64 (readQuery 8)
      (fun o => o = .returned ⟨u64 (read64 defaultSecret 64), secretMem⟩) := by
  rfl

/-! ## The rest of `hash64_0` -/

/-- A `u64 >> k` shift amount: an `i32` literal, as Rust types it. -/
@[expose] def shiftBy (k : Nat) : Operand :=
  .constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 k)⟩

/-- A `u64` literal. -/
@[expose] def lit64 (k : Nat) : Operand :=
  .constant ⟨u64Ty, .scalar (BitVec.ofNat 128 k)⟩

/-- `x ^= x >> k` on local `x`, through temporary `t`. -/
@[expose] def xorShiftStmts (x t : LocalId) (k : Nat) : List StatementKind :=
  [ .storageLive t
  , .assign ⟨t, []⟩ (.binaryOp .shr (.copy ⟨x, []⟩) (shiftBy k))
  , .assign ⟨x, []⟩ (.binaryOp .bitXor (.copy ⟨x, []⟩) (.move ⟨t, []⟩))
  , .storageDead t ]

/-- `hash64_0` with the results of `get_u64(secret, 7)` and
`get_u64(secret, 8)` passed as arguments 2 and 3 in place of `secret`, and
`xxh64_avalanche` inlined:

```rust
fn xxh64_avalanche(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(PRIME64[1]);
    x ^= x >> 29;
    x = x.wrapping_mul(PRIME64[2]);
    x ^= x >> 32;
    x
}
```

Local 4 is `result`; locals 5-7 are the shift temporaries. -/
@[expose] def body : Body :=
  mkCanaryBody "rust-path-v1::hash64_0"
    [u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty] 3
    [ { statements :=
          [ .storageLive 4
          , .assign ⟨4, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨4, []⟩ (.binaryOp .bitXor (.copy ⟨4, []⟩) (.copy ⟨2, []⟩))
          , .assign ⟨4, []⟩ (.binaryOp .bitXor (.copy ⟨4, []⟩) (.copy ⟨3, []⟩))
          ] ++ xorShiftStmts 4 5 33 ++
          [ .assign ⟨4, []⟩ (.binaryOp .mul (.copy ⟨4, []⟩)
              (lit64 0xC2B2AE3D27D4EB4F)) ] ++
          xorShiftStmts 4 6 29 ++
          [ .assign ⟨4, []⟩ (.binaryOp .mul (.copy ⟨4, []⟩)
              (lit64 0x165667B19E3779F9)) ] ++
          xorShiftStmts 4 7 32 ++
          [ .assign ⟨0, []⟩ (.use (.copy ⟨4, []⟩))
          , .storageDead 4 ]
        terminator := .return_ } ]

/-- For all `seed`, `w7` and `w8`, the rest of `hash64_0` returns
`avalancheXXH64 (seed ^ w7 ^ w8)`. -/
theorem body_verified (q : Query) (hv : ValidEntryArgsV2 body q) :
    ∃ seed w7 w8 : U64, q.args = [u64 seed, u64 w7, u64 w8] ∧
      WellFormedV2 (mkCanaryProg body) q ∧
      BehaviorV2 (mkCanaryProg body) q
        (.returned ⟨u64 (avalancheXXH64 (bxor (bxor seed w7) w8)),
          q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg body) q
        (fun o => o = .returned
          ⟨u64 (avalancheXXH64 (bxor (bxor seed w7) w8)), q.callerMem⟩) := by
  let ⟨seed, w7, w8, ha⟩ := args_u64_u64_u64_of_checkArgs hv.2.1
  refine ⟨seed, w7, w8, ha, verify_int_return (p := mkCanaryProg body)
    (defId := 0) (fuel := 40) rfl (by decide) hv rfl ha (Nat.le_refl _) rfl
    ?_ ?_⟩ <;>
    simp [avalancheXXH64, xorshift, PRIME64_2, PRIME64_3]

/-! ## `hash64_0` -/

/-- `hash64_0(secret, seed)` with the default secret returns
`xxh3_64 [] seed`: the two `get_u64` calls return secret words 7 and 8, and
given those words the rest of the body returns the specification's
empty-input hash. -/
theorem hash64_0_verified (seed : U64) :
    execProgV2 GetU64.prog 64 (readQuery 7)
      (fun o => o = .returned ⟨u64 (read64 defaultSecret 56), secretMem⟩) ∧
    execProgV2 GetU64.prog 64 (readQuery 8)
      (fun o => o = .returned ⟨u64 (read64 defaultSecret 64), secretMem⟩) ∧
    ∀ q, ValidEntryArgsV2 body q →
      q.args = [u64 seed, u64 (read64 defaultSecret 56),
        u64 (read64 defaultSecret 64)] →
      BehaviorV2 (mkCanaryProg body) q
        (.returned ⟨u64 (xxh3_64 [] seed), q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg body) q
        (fun o => o = .returned ⟨u64 (xxh3_64 [] seed), q.callerMem⟩) := by
  refine ⟨read7, read8, fun q hv hArgs => ?_⟩
  let ⟨seed', w7, w8, ha, _, hBeh, hPost⟩ := body_verified q hv
  rw [hArgs] at ha
  have ⟨h1, h2, h3⟩ : seed = seed' ∧ read64 defaultSecret 56 = w7 ∧
      read64 defaultSecret 64 = w8 := by
    simp only [List.cons.injEq, u64_inj, and_true] at ha
    exact ha
  subst h1 h2 h3
  exact ⟨hBeh, hPost⟩

end Anneal.MirSymExec.V2.Canaries.Xxh3Empty

end
