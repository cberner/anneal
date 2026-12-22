-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirWp.V2Memory.UnalignedTransfer

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.Unaligned

private theorem lanes_eq :
    ∀ (n : Nat) (bs : List UInt8), unpack n bs = Spec.lanes n bs
  | 0, _ => rfl
  | n + 1, bs => congrArg (List.cons _) (lanes_eq n (bs.drop 8))

private theorem laneBytes_eq :
    ∀ xs : List (BitVec 64), pack xs = Spec.laneBytes xs
  | [] => rfl
  | _ :: xs => congrArg (List.append _) (laneBytes_eq xs)

private theorem loads_u64 {p : Program} {i : DefId} {name : String}
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (transfer name .baseline .shared .i8 8 (.int .i64 false)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name .baseline .shared .i8 8 (.int .i64 false)) = true) :
    Spec.Loads p i 8
      (fun bs => Spec.u64 (BitVec.ofNat 128 (decodeUInt .little bs))) := by
  unfold Spec.Loads
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, bs, hArgs, _, hRead, hBytes, result⟩ :=
    load_int_body hBody hAdm rfl rfl hValid
  exact ⟨aid, off, _, bs, hArgs, hRead, hBytes, result.behavior⟩

private theorem stores_u64 {p : Program} {i : DefId} {name : String}
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (transfer name .baseline .mut .i8 8 (.int .i64 false)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name .baseline .mut .i8 8 (.int .i64 false)) = true) :
    Spec.Stores p i Spec.StoredU64 := by
  unfold Spec.Stores
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, x, hArgs, _, hWrite, result⟩ :=
    store_int_body hBody hAdm rfl rfl hValid
  exact ⟨aid, off, _, _, _, hArgs, ⟨x, rfl, rfl⟩, hWrite, result.behavior⟩

private theorem loads_vector {p : Program} {i : DefId} {name : String}
    {feature : X86Requirement} {w : IntWidth} {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8) :
    Spec.Loads p i (n * 8) (fun bs => Spec.vector (Spec.lanes n bs)) := by
  unfold Spec.Loads
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, bs, hArgs, _, hRead, hBytes, _, result⟩ :=
    load_body hBody hAdm h hLen hSize hValid
  have hBehavior := result.behavior
  rw [lanes_eq] at hBehavior
  exact ⟨aid, off, _, bs, hArgs, hRead, hBytes, hBehavior⟩

private theorem stores_vector {p : Program} {i : DefId} {name : String}
    {feature : X86Requirement} {w : IntWidth} {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8) :
    Spec.Stores p i (Spec.StoredLanes n) := by
  unfold Spec.Stores
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, xs, hArgs, hLanes, _, hWrite, result⟩ :=
    store_body hBody hAdm h hLen hSize hValid
  exact ⟨aid, off, _, _, _, hArgs, ⟨xs, hLanes, rfl, laneBytes_eq xs⟩, hWrite,
    result.behavior⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body hBody
    match id with
    | 0 =>
      cases hBody
      exact load_bits_verified
        (name := "rust-path-v1::load") (feature := .baseline)
        (w := .i8) (k := 8) _ (.int .i64 false) rfl rfl rfl rfl
    | 1 =>
      cases hBody
      exact store_bits_verified
        (name := "rust-path-v1::store") (feature := .baseline)
        (w := .i8) (k := 8) _ (.int .i64 false) rfl rfl rfl rfl
    | 2 =>
      cases hBody
      exact load_verified
        (name := "rust-path-v1::load_bytes_avx2") (feature := .avx2)
        (w := .i8) (k := 32) (n := 4) (a := 5) _ rfl rfl rfl rfl rfl
    | 3 =>
      cases hBody
      exact store_verified
        (name := "rust-path-v1::store_bytes_avx2") (feature := .avx2)
        (w := .i8) (k := 32) (n := 4) (a := 5) _ rfl rfl rfl rfl rfl
    | 4 =>
      cases hBody
      exact load_verified
        (name := "rust-path-v1::load_u64s_avx2") (feature := .avx2)
        (w := .i64) (k := 4) (n := 4) (a := 5) _ rfl rfl rfl rfl rfl
    | 5 =>
      cases hBody
      exact store_verified
        (name := "rust-path-v1::store_u64s_avx2") (feature := .avx2)
        (w := .i64) (k := 4) (n := 4) (a := 5) _ rfl rfl rfl rfl rfl
    | 6 =>
      cases hBody
      exact load_verified
        (name := "rust-path-v1::load_bytes_avx512") (feature := .avx512f)
        (w := .i8) (k := 64) (n := 8) (a := 6) _ rfl rfl rfl rfl rfl
    | 7 =>
      cases hBody
      exact store_verified
        (name := "rust-path-v1::store_bytes_avx512") (feature := .avx512f)
        (w := .i8) (k := 64) (n := 8) (a := 6) _ rfl rfl rfl rfl rfl
    | 8 =>
      cases hBody
      exact load_verified
        (name := "rust-path-v1::load_u64s_avx512") (feature := .avx512f)
        (w := .i64) (k := 8) (n := 8) (a := 6) _ rfl rfl rfl rfl rfl
    | 9 =>
      cases hBody
      exact store_verified
        (name := "rust-path-v1::store_u64s_avx512") (feature := .avx512f)
        (w := .i64) (k := 8) (n := 8) (a := 6) _ rfl rfl rfl rfl rfl
    | _ + 10 => cases hBody
  · refine ⟨⟨loads_u64 (name := "rust-path-v1::load") rfl rfl,
        stores_u64 (name := "rust-path-v1::store") rfl rfl,
        loads_vector (name := "rust-path-v1::load_bytes_avx2")
          (feature := .avx2) (w := .i8) (k := 32) (n := 4) (a := 5)
          rfl rfl rfl rfl rfl,
        stores_vector (name := "rust-path-v1::store_bytes_avx2")
          (feature := .avx2) (w := .i8) (k := 32) (n := 4) (a := 5)
          rfl rfl rfl rfl rfl,
        loads_vector (name := "rust-path-v1::load_u64s_avx2")
          (feature := .avx2) (w := .i64) (k := 4) (n := 4) (a := 5)
          rfl rfl rfl rfl rfl,
        stores_vector (name := "rust-path-v1::store_u64s_avx2")
          (feature := .avx2) (w := .i64) (k := 4) (n := 4) (a := 5)
          rfl rfl rfl rfl rfl,
        loads_vector (name := "rust-path-v1::load_bytes_avx512")
          (feature := .avx512f) (w := .i8) (k := 64) (n := 8) (a := 6)
          rfl rfl rfl rfl rfl,
        stores_vector (name := "rust-path-v1::store_bytes_avx512")
          (feature := .avx512f) (w := .i8) (k := 64) (n := 8) (a := 6)
          rfl rfl rfl rfl rfl,
        loads_vector (name := "rust-path-v1::load_u64s_avx512")
          (feature := .avx512f) (w := .i64) (k := 8) (n := 8) (a := 6)
          rfl rfl rfl rfl rfl,
        stores_vector (name := "rust-path-v1::store_u64s_avx512")
          (feature := .avx512f) (w := .i64) (k := 8) (n := 8) (a := 6)
          rfl rfl rfl rfl rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Proof
