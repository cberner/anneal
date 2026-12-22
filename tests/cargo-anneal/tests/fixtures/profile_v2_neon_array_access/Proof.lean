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

private theorem loads {p : Program} {i : DefId} {name : String}
    {w : IntWidth} {k : Nat} {ty : MirTy} {value : List UInt8 → Val}
    (h : NeonTy .shared w k ty)
    (hv : ∀ bs : List UInt8, bs.length = 16 →
      Val.array (integers w false k bs) = value bs)
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (neonTransfer name .shared w k ty))
    (hAdm : BodyStaticAdmittedV2 p (neonTransfer name .shared w k ty) = true) :
    Spec.Loads p i value := by
  unfold Spec.Loads
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, bs, hArgs, _, hRead, hBytes, hLen, result⟩ :=
    neon_load_body h hBody hAdm hValid
  have hBehavior := result.behavior
  rw [hv bs hLen] at hBehavior
  exact ⟨aid, off, _, bs, hArgs, hRead, hBytes, hBehavior⟩

private theorem u8s_eq (bs : List UInt8) (h : bs.length = 16) :
    Val.array (integers .i8 false 16 bs) = Spec.u8s bs := by
  have hv := integers_bytes false bs
  rw [h] at hv
  exact congrArg Val.array hv

private theorem u64s_eq (bs : List UInt8) (h : bs.length = 16) :
    Val.array (integers .i64 false 2 bs) =
      Spec.u64s (Spec.word bs) (Spec.word (bs.drop 8)) :=
  congrArg Val.array (integers_words false 2 h)

private theorem append_nil : ∀ xs : List UInt8, xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (append_nil xs)

private theorem stores {p : Program} {i : DefId} {name : String}
    (hBody : Trusted.MirSemantics.getElem? p.bodies i = some
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)))
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) = true) :
    Spec.Stores p i := by
  unfold Spec.Stores
  rw [hBody]
  intro q hValid
  let ⟨aid, off, _, xs, hArgs, hLen, _, hWrite, result⟩ :=
    neon_store_body hBody hAdm hValid
  match xs, hLen, hArgs, hWrite, result with
  | [x, y], _, hArgs, hWrite, result =>
    have hPack : pack [x, y] =
        encodeUInt .little 8 x.toNat ++ encodeUInt .little 8 y.toNat :=
      congrArg (List.append _) (append_nil _)
    rw [hPack] at hWrite
    exact ⟨aid, off, x, y, _, hArgs, hWrite, result.behavior⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body hBody
    match id with
    | 0 =>
      cases hBody
      exact neon_load_verified (name := "rust-path-v1::load_bytes_neon")
        _ .bytes rfl rfl
    | 1 =>
      cases hBody
      exact neon_load_verified (name := "rust-path-v1::load_u64s_neon")
        _ (.words .shared) rfl rfl
    | 2 =>
      cases hBody
      exact neon_store_verified (name := "rust-path-v1::store_u64s_neon")
        _ rfl rfl
    | _ + 3 => cases hBody
  · exact ⟨loads (name := "rust-path-v1::load_bytes_neon")
        .bytes u8s_eq rfl rfl,
      loads (name := "rust-path-v1::load_u64s_neon")
        (.words .shared) u64s_eq rfl rfl,
      stores (name := "rust-path-v1::store_u64s_neon") rfl rfl,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Proof
