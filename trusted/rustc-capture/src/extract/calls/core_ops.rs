// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Classification of sysroot `core`/`alloc` callees into the closed
//! [`ir::CoreCallOp`] table, plus the argument-shape checks it uses.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::Result;
use crate::extract::types::{current_aliasing_mode, is_byte_cow_adt, ty, ty_in, ty_nested};
use crate::ir::{self, IntTy, IntWidth};
use crate::mir_shared::check_neon_session;

use super::{
    core_def_path, core_or_alloc_def_path, is_core_manually_drop_adt, is_core_maybe_uninit_adt, is_global_allocator, is_nonnull_ptr_ty, non_null_core_call_op, parse_core_cmp_ord_int_clamp, parse_core_num_impl_method, sysroot_core_crate, try_verify_sysroot_default_call, try_verify_sysroot_fmt_write_str_call, try_verify_sysroot_int_from_call, try_verify_sysroot_int_try_from_call, try_verify_sysroot_ord_cmp_call, try_verify_sysroot_partial_eq_call, try_verify_sysroot_slice_to_array_call,
    slice_core_call_op, structural_clone_op, structural_compare_op, unsupported_callee,
    vec_core_call_op, vec_index_range_op,
};

/// The single const argument of a stdarch intrinsic. Only values that fit in
/// 8 bits are accepted, so no negative one is.
fn immediate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Option<usize> {
    let [arg] = fn_args.as_slice() else { return None };
    let raw = ty::Unnormalized::new(arg.as_const()?);
    let ct = tcx.try_normalize_erasing_regions(typing_env, raw).ok()?;
    let ty::ConstKind::Value(v) = ct.kind() else { return None };
    let ty::ValTreeKind::Leaf(n) = *v.valtree else { return None };
    u8::try_from(n.to_bits_unchecked()).ok().map(usize::from)
}

/// Map the closed set of authenticated x86 stdarch paths to their packed
/// vector contracts. The call site checks the caller's target features
/// before classifying a core_arch call. MIR validation checks every operand
/// and the result against the concrete layout captured by `simd_ty`.
///
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, under
/// library/stdarch/crates/core_arch/src/x86/:
/// - mod.rs:59,192,309: "pub struct __m128i(2 x i64);",
///   "pub struct __m256i(4 x i64);" and "pub struct __m512i(8 x i64);".
/// - avx2.rs:84,3871 and avx512f.rs:780,30080:
///   "transmute(simd_add(a.as_i64x4(), b.as_i64x4()))",
///   "transmute(simd_add(a.as_i64x8(), b.as_i64x8()))",
///   "transmute(simd_xor(a.as_i64x4(), b.as_i64x4()))" and
///   "transmute(simd_xor(a.as_i32x16(), b.as_i32x16()))".
///   sse2.rs:863,902, avx2.rs:264 and avx512f.rs:29552:
///   "unsafe { simd_and(a, b) }", "unsafe { simd_xor(a, b) }",
///   "unsafe { transmute(simd_and(a.as_i64x4(), b.as_i64x4())) }" and
///   "unsafe { transmute(simd_and(a.as_i32x16(), b.as_i32x16())) }".
///   AND and XOR on bits are independent of the partition into lanes.
/// - avx.rs:2425,2823 and avx512f.rs:31331:
///   "const { unsafe { mem::zeroed() } }", "i64x4::splat(a).as_m256i()" and
///   "unsafe { transmute(i64x8::splat(a)) }".
/// - sse2.rs:1333-1341 and avx.rs:1723-1731: the load uses
///   "ptr::copy_nonoverlapping(" from "mem_addr as *const u8," for
///   "mem::size_of::<__m128i>()," or "mem::size_of::<__m256i>(),"
///   into a fresh vector. sse2.rs:1398 and avx.rs:1743: the store uses
///   "mem_addr.write_unaligned(a);".
///   avx512f.rs:36066,36078: "ptr::read_unaligned(mem_addr)" and
///   "ptr::write_unaligned(mem_addr, a);". Both require full-range access
///   with byte alignment. The existing unaligned contracts also check
///   initialization and validity when reading.
/// - sse2.rs:831, avx2.rs:2636,2867,3285, avx512f.rs:20343,20501,24649 and
///   gfni.rs:242: "static_assert_uimm_bits!(MASK, 8);",
///   "static_assert_uimm_bits!(IMM8, 8);" or
///   "static_assert_uimm_bits!(B, 8);". Reject unresolved constants
///   and out-of-range values, including negative signed immediates.
/// - avx.rs:2424-2426 and avx512f.rs:16684-16687: `_mm256_setzero_si256` is
///   "const { unsafe { mem::zeroed() } }" and `_mm512_setzero_si512` is
///   "unsafe { const { mem::zeroed() } }", with the comment
///   "All-0 is a properly initialized __m512i". Each has the contract of
///   `core::mem::zeroed` at its vector type, which has no heap handle and
///   no niche. MIR validation checks that type against the destination.
///
/// See `execX86V2` and `execX86OpV2` for the other operations and their
/// citations.
fn x86_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::CoreCallOp> {
    use ir::{X86Op, X86Vector};
    let error = || format!("unsupported x86 intrinsic or immediate in {path} {fn_args:?}");
    let (module, name) = path.split_once("::").ok_or_else(error)?;
    // The type of the results, except for the one integer operation.
    let vector = match name {
        _ if name.starts_with("_mm_") => X86Vector::M128i,
        _ if name.starts_with("_mm256_") => X86Vector::M256i,
        _ => X86Vector::M512i,
    };
    let ty = vector.ty();
    let immediate = || immediate(tcx, typing_env, fn_args).ok_or_else(error);
    let x86 = |op| ir::CoreCallOp::X86 { op };
    Ok(match (module, name) {
        ("sse2", "_mm_srli_epi64")
        | ("avx2", "_mm256_srli_epi64")
        | ("avx512f", "_mm512_srli_epi64") => {
            ir::CoreCallOp::X86SrliEpi64 { ty, imm: immediate()? }
        }
        ("avx2", "_mm256_slli_epi64") | ("avx512f", "_mm512_slli_epi64") => {
            ir::CoreCallOp::X86SlliEpi64 { ty, imm: immediate()? }
        }
        ("avx2", "_mm256_shuffle_epi32") | ("avx512f", "_mm512_shuffle_epi32") => {
            ir::CoreCallOp::X86ShuffleEpi32 { ty, imm: immediate()? }
        }
        ("gfni", "_mm512_gf2p8affine_epi64_epi8") => {
            x86(X86Op::Mm512Gf2p8affineEpi64Epi8 { imm: immediate()? })
        }
        _ if !fn_args.is_empty() => return Err(error()),
        ("avx2", "_mm256_add_epi64") | ("avx512f", "_mm512_add_epi64") => ir::CoreCallOp::SimdAdd { ty },
        ("sse2", "_mm_xor_si128")
        | ("avx2", "_mm256_xor_si256")
        | ("avx512f", "_mm512_xor_si512") => ir::CoreCallOp::SimdXor { ty },
        ("sse2", "_mm_and_si128")
        | ("avx2", "_mm256_and_si256")
        | ("avx512f", "_mm512_and_si512") => ir::CoreCallOp::SimdAnd { ty },
        ("avx2", "_mm256_mul_epu32") | ("avx512f", "_mm512_mul_epu32") => ir::CoreCallOp::X86MulEpu32 { ty },
        ("avx", "_mm256_set1_epi32") | ("avx512f", "_mm512_set1_epi32") => ir::CoreCallOp::X86Set1Epi32 { ty },
        ("avx", "_mm256_set_epi64x") | ("avx512f", "_mm512_set_epi64") => ir::CoreCallOp::X86SetEpi64 { ty },
        ("avx", "_mm256_set1_epi64x") | ("avx512f", "_mm512_set1_epi64") => {
            ir::CoreCallOp::SimdSplat { ty }
        }
        ("avx", "_mm256_setzero_si256") | ("avx512f", "_mm512_setzero_si512") => ir::CoreCallOp::MemZeroed { ty },
        ("sse2", "_mm_loadu_si128")
        | ("avx", "_mm256_loadu_si256")
        | ("avx512f", "_mm512_loadu_si512") => {
            ir::CoreCallOp::PtrReadUnaligned { mutability: ir::Mutability::Shared, ty }
        }
        ("sse2", "_mm_storeu_si128")
        | ("avx", "_mm256_storeu_si256")
        | ("avx512f", "_mm512_storeu_si512") => ir::CoreCallOp::PtrWriteUnaligned { ty },
        ("sse2", "_mm_set1_epi8")
        | ("avx", "_mm256_set1_epi8")
        | ("avx512f", "_mm512_set1_epi8") => x86(X86Op::Set1Epi8 { vector }),
        ("ssse3", "_mm_shuffle_epi8")
        | ("avx2", "_mm256_shuffle_epi8")
        | ("avx512bw", "_mm512_shuffle_epi8") => x86(X86Op::ShuffleEpi8 { vector }),
        ("avx2", "_mm256_andnot_si256") => x86(X86Op::Mm256AndnotSi256),
        ("avx2", "_mm256_cmpeq_epi8") => x86(X86Op::Mm256CmpeqEpi8),
        ("avx512f", "_mm512_broadcast_i32x4") => x86(X86Op::Mm512BroadcastI32x4),
        ("avx512bw", "_mm512_maskz_mov_epi8") => x86(X86Op::Mm512MaskzMovEpi8),
        ("avx512bw", "_mm512_maskz_loadu_epi8") => x86(X86Op::Mm512MaskzLoaduEpi8),
        ("avx512bw", "_mm512_mask_storeu_epi8") => x86(X86Op::Mm512MaskStoreuEpi8),
        ("bmi1", "_bextr2_u32") => x86(X86Op::Bextr2U32),
        _ => return Err(error()),
    })
}

/// Map the closed set of authenticated NEON stdarch paths to their contracts.
/// Every caller may use them, because the session enables NEON everywhere.
/// Preserve operand order on both byte orders. `execNeonV2` accounts for
/// stdarch's big-endian shuffles in `vextq_u64`, both unzips, `vget_low_u32`
/// and the high halves in `vmlal_high_u32`. MIR validation checks the operands
/// and the result against the concrete layouts captured by `simd_ty`.
///
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, under
/// library/stdarch/crates/core_arch/src/:
/// - arm_shared/neon/generated.rs:12463-12465: `vdup_n_u32` is
///   "uint32x2_t::splat(value)".
/// - arm_shared/neon/generated.rs:12715-12717: `vdupq_n_u64` is
///   "uint64x2_t::splat(value)".
/// - arm_shared/neon/mod.rs:95 declares the four-lane type as
///   "pub struct uint32x4_t(4 x pub(crate) u32);".
/// - arm_shared/neon/generated.rs:46341-46343: `vreinterpretq_u32_u8` is
///   "unsafe { transmute(a) }".
/// - aarch64/neon/generated.rs:28960-28980,29756-29776: `vuzp1q_u32` and
///   `vuzp2q_u32` use "simd_shuffle!(a, b, [0, 2, 4, 6])" and
///   "simd_shuffle!(a, b, [1, 3, 5, 7])". On big-endian targets both
///   reverse each input and the result.
/// - arm_shared/neon/generated.rs:17172-17196,15611-15639: `vget_low_u32`
///   and `vget_high_u32` use "simd_shuffle!(a, a, [0, 1])" and
///   "simd_shuffle!(a, a, [2, 3])" with the same big-endian reversals.
/// - aarch64/neon/generated.rs:13013-13017: `vmlal_high_u32` calls
///   "vmlal_u32(a, b, c)" after "let b = vget_high_u32(b);" and
///   "let c = vget_high_u32(c);".
/// - arm_shared/neon/generated.rs:13194-13196,13320-13322: `veorq_u8` and
///   `veorq_u64` are "unsafe { simd_xor(a, b) }".
/// - arm_shared/neon/generated.rs:2020-2022: `vaddq_u64` is
///   "unsafe { simd_add(a, b) }".
/// - aarch64/neon/generated.rs:10097-10099,10163-10165: `vld1q_u8` and
///   `vld1q_u64` are "crate::ptr::read_unaligned(ptr.cast())".
/// - aarch64/neon/generated.rs:24878-24880: `vst1q_u64` is
///   "crate::ptr::write_unaligned(ptr.cast(), a)".
///
/// The bounds of each immediate are those of the intrinsic's `static_assert!`.
/// They are checked here too, so that nothing depends on when the compiler
/// evaluates that assertion. See `execNeonV2` for their citations and for the
/// other operations.
fn neon_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::CoreCallOp> {
    let error = || format!("unsupported NEON intrinsic or immediate in {path} {fn_args:?}");
    check_neon_session(tcx)?;
    if current_aliasing_mode() != ir::AliasingMode::NoAliasingV2 {
        return Err(format!("NEON intrinsic {path} is modeled only in the default profile"));
    }
    let imm = |bounds: std::ops::RangeInclusive<usize>| {
        immediate(tcx, typing_env, fn_args).filter(|n| bounds.contains(n)).ok_or_else(error)
    };
    let vector = |width, lanes, align_log2| ir::Ty::Simd {
        elem: ir::SimdElemTy::Int(IntTy { width, signed: false }),
        lanes,
        align_log2,
    };
    let u8x16 = vector(IntWidth::I8, 16, 4);
    let u64x2 = vector(IntWidth::I64, 2, 4);
    Ok(match path {
        "arm_shared::neon::generated::vextq_u64" => ir::CoreCallOp::NeonExtU64 { imm: imm(0..=1)? },
        "arm_shared::neon::generated::vshrq_n_u64" => {
            ir::CoreCallOp::NeonShrU64 { imm: imm(1..=64)? }
        }
        "arm_shared::neon::generated::vshlq_n_u64" => {
            ir::CoreCallOp::NeonShlU64 { imm: imm(0..=63)? }
        }
        "arm_shared::neon::generated::vshrn_n_u64" => {
            ir::CoreCallOp::NeonShrnU64 { imm: imm(1..=32)? }
        }
        _ if !fn_args.is_empty() => return Err(error()),
        "aarch64::neon::generated::vld1q_u8" => ir::CoreCallOp::NeonLd1 { ty: u8x16 },
        "aarch64::neon::generated::vld1q_u64" => ir::CoreCallOp::NeonLd1 { ty: u64x2 },
        "aarch64::neon::generated::vst1q_u64" => ir::CoreCallOp::NeonSt1 { ty: u64x2 },
        "arm_shared::neon::generated::vreinterpretq_u64_u8" => ir::CoreCallOp::NeonReinterpretU64U8,
        "arm_shared::neon::generated::vreinterpretq_u32_u8" => ir::CoreCallOp::NeonReinterpretU32U8,
        "aarch64::neon::generated::vuzp1q_u32" => ir::CoreCallOp::NeonUzp1U32,
        "aarch64::neon::generated::vuzp2q_u32" => ir::CoreCallOp::NeonUzp2U32,
        "arm_shared::neon::generated::vget_low_u32" => ir::CoreCallOp::NeonGetLowU32,
        "arm_shared::neon::generated::vmovn_u64" => ir::CoreCallOp::NeonMovnU64,
        "arm_shared::neon::generated::vmull_u32" => ir::CoreCallOp::NeonMullU32,
        "arm_shared::neon::generated::vmlal_u32" => ir::CoreCallOp::NeonMlalU32,
        "aarch64::neon::generated::vmlal_high_u32" => ir::CoreCallOp::NeonMlalHighU32,
        "arm_shared::neon::generated::vdupq_n_u64" => ir::CoreCallOp::SimdSplat { ty: u64x2 },
        "arm_shared::neon::generated::vdup_n_u32" => {
            ir::CoreCallOp::SimdSplat { ty: vector(IntWidth::I32, 2, 3) }
        }
        "arm_shared::neon::generated::veorq_u8" => ir::CoreCallOp::SimdXor { ty: u8x16 },
        "arm_shared::neon::generated::veorq_u64" => ir::CoreCallOp::SimdXor { ty: u64x2 },
        "arm_shared::neon::generated::vaddq_u64" => ir::CoreCallOp::SimdAdd { ty: u64x2 },
        _ => return Err(error()),
    })
}

/// Verify that `rustc`'s computed layout for `raw_ty` is sized and agrees in
/// size and alignment with `ir_ty`'s modeled Profile v2 layout.
fn verify_v2_layout_matches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    raw_ty: ty::Ty<'tcx>,
    ir_ty: &ir::Ty,
    kind: &str,
) -> Result<()> {
    let Some((expected_size, expected_align_log2)) = ir_ty.v2_layout() else {
        return Err(format!("unsupported {path} {kind} {ir_ty:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized()
        || layout.size.bytes() as usize != expected_size
        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
    {
        return Err(format!(
            "{path} {kind} layout (unsized={}, size={}, align_log2={}) disagrees with \
             modeled ({expected_size}, {expected_align_log2}) for {ir_ty:?}",
            layout.is_unsized(),
            layout.size.bytes(),
            layout.align.abi.bytes().trailing_zeros(),
        ));
    }
    Ok(())
}

/// Translate `raw_ty` as a sized Profile v2 pointee type and verify that its
/// modeled Profile v2 size and alignment agree with `rustc`'s `layout_of`.
pub(in crate::extract) fn verify_pointee_v2_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    path: &str,
) -> Result<ir::Ty> {
    let ty_ir = ty(tcx, raw_ty)?;
    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_pointee() {
        return Err(format!("unsupported {path} pointee type {ty_ir:?}"));
    }
    let Some((expected_size, expected_align_log2)) = ty_ir.v2_layout() else {
        return Err(format!("unsupported {path} type {ty_ir:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized()
        || layout.size.bytes() as usize != expected_size
        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
    {
        return Err(format!(
            "{path} layout (unsized={}, size={}, align_log2={}) disagrees with \
             modeled ({expected_size}, {expected_align_log2}) for {ty_ir:?}",
            layout.is_unsized(),
            layout.size.bytes(),
            layout.align.abi.bytes().trailing_zeros(),
        ));
    }
    Ok(ty_ir)
}

/// Classify sysroot `core::mem::ManuallyDrop::<T>::{new, into_inner}` and
/// `<core::mem::ManuallyDrop<T> as Deref/DerefMut>::{deref, deref_mut}` calls
/// into [`ir::CoreCallOp`], failing closed on unsupported payloads or other
/// `ManuallyDrop` methods (such as `ManuallyDrop::drop` and `take`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/manually_drop.rs#L165-L295
fn try_manually_drop_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    // 1. Trait-level `<ManuallyDrop<T> as Deref/DerefMut>::{deref, deref_mut}`.
    if let Some(mutability) = match core_def_path(tcx, def_id).as_deref() {
        Some("core::ops::deref::Deref::deref" | "core::ops::Deref::deref") => {
            Some(ir::Mutability::Shared)
        }
        Some("core::ops::deref::DerefMut::deref_mut" | "core::ops::DerefMut::deref_mut") => {
            Some(ir::Mutability::Mut)
        }
        _ => None,
    } && let Some(self_raw) = fn_args.first().and_then(|a| a.as_type())
        && let ty::Adt(adt, adt_args) = *self_raw.kind()
        && adt_args.len() == 1
        && is_core_manually_drop_adt(tcx, adt)
    {
        let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) else {
            return Err(format!(
                "failed to resolve ManuallyDrop Deref impl for `{}`",
                tcx.def_path_str(def_id)
            ));
        };
        if inst.def_id().is_local() || Some(inst.def_id().krate) != sysroot_core_crate(tcx) {
            return Err(format!(
                "ManuallyDrop Deref resolved outside sysroot core: `{}`",
                tcx.def_path_str(inst.def_id())
            ));
        }
        let inner_raw = adt_args[0]
            .as_type()
            .ok_or_else(|| "missing ManuallyDrop inner type in Deref".to_string())?;
        let inner_raw = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
            .map_err(|_| format!("unnormalizable ManuallyDrop Deref inner type {inner_raw:?}"))?;
        let inner_ty = ty_nested(tcx, inner_raw)?;
        if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
            return Err(format!(
                "unsupported ManuallyDrop Deref inner type {inner_ty:?}"
            ));
        }
        verify_v2_layout_matches(
            tcx,
            typing_env,
            "ManuallyDrop::deref",
            inner_raw,
            &inner_ty,
            "inner",
        )?;
        return Ok(Some(ir::CoreCallOp::ManuallyDropDeref {
            mutability,
            ty: inner_ty,
        }));
    }

    // 2. Inherent `core::mem::ManuallyDrop::<T>::{new, into_inner}`.
    if !def_id.is_local()
        && Some(def_id.krate) == sysroot_core_crate(tcx)
        && tcx.trait_of_assoc(def_id).is_none()
        && let Some(impl_did) = tcx.impl_of_assoc(def_id)
        && tcx
            .type_of(impl_did)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
            .is_some_and(|adt| is_core_manually_drop_adt(tcx, adt))
    {
        let name = tcx.item_name(def_id);
        let is_new = match name.as_str() {
            "new" => true,
            "into_inner" => false,
            _ => return Ok(None),
        };
        let inner_raw = fn_args
            .first()
            .and_then(|a| a.as_type())
            .ok_or_else(|| format!("missing ManuallyDrop inner type in `{name}`"))?;
        let inner_raw = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
            .map_err(|_| format!("unnormalizable ManuallyDrop inner type {inner_raw:?}"))?;
        let inner_ty = ty_nested(tcx, inner_raw)?;
        if !inner_ty.is_sized()
            || (!inner_ty.is_owned_data() && !inner_ty.is_ptr_or_ref_struct_field_v2())
        {
            return Err(format!(
                "unsupported ManuallyDrop::{name} inner type {inner_ty:?}"
            ));
        }
        verify_v2_layout_matches(
            tcx,
            typing_env,
            "ManuallyDrop",
            inner_raw,
            &inner_ty,
            "inner",
        )?;
        return Ok(Some(if is_new {
            ir::CoreCallOp::ManuallyDropNew { ty: inner_ty }
        } else {
            ir::CoreCallOp::ManuallyDropIntoInner { ty: inner_ty }
        }));
    }

    Ok(None)
}

/// Classify the sysroot inherent `core::mem::MaybeUninit::<T>::{uninit, new,
/// zeroed, write, as_ptr, as_mut_ptr, assume_init, assume_init_read,
/// assume_init_ref, assume_init_mut}` calls into
/// [`ir::CoreCallOp`], failing closed on every other inherent
/// `MaybeUninit` method and on payloads that are not pointer-free data (the
/// `MaybeUninit<T>` type must lower through [`crate::extract::types`]'s
/// pointer-free check and satisfy [`ir::UnionTy::is_maybe_uninit_of`]).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/maybe_uninit.rs#L384-L1017
fn try_maybe_uninit_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    if def_id.is_local()
        || Some(def_id.krate) != sysroot_core_crate(tcx)
        || tcx.trait_of_assoc(def_id).is_some()
    {
        return Ok(None);
    }
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
        return Ok(None);
    };
    let impl_self = tcx.type_of(impl_did).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, impl_args) = *impl_self.kind() else {
        return Ok(None);
    };
    if !is_core_maybe_uninit_adt(tcx, adt) {
        return Ok(None);
    }
    let name = tcx.item_name(def_id);
    // Only `impl<T> MaybeUninit<T>` (`maybe_uninit.rs:384`) defines the
    // admitted methods; `impl<T, const N: usize> MaybeUninit<[T; N]>` and
    // every other inherent method stay refused.
    if impl_args.len() != 1
        || !matches!(impl_args[0].as_type().map(|t| t.kind()), Some(ty::Param(_)))
    {
        return Err(format!("unsupported MaybeUninit inherent method `{name}`"));
    }
    type MakeOp = fn(ir::Ty) -> ir::CoreCallOp;
    let make: MakeOp = match name.as_str() {
        "uninit" => |ty| ir::CoreCallOp::MaybeUninitUninit { ty },
        "new" => |ty| ir::CoreCallOp::MaybeUninitNew { ty },
        "zeroed" => |ty| ir::CoreCallOp::MaybeUninitZeroed { ty },
        "write" => |ty| ir::CoreCallOp::MaybeUninitWrite { ty },
        "as_ptr" => |ty| ir::CoreCallOp::MaybeUninitAsPtr { ty },
        "as_mut_ptr" => |ty| ir::CoreCallOp::MaybeUninitAsMutPtr { ty },
        "assume_init" => |ty| ir::CoreCallOp::MaybeUninitAssumeInit { ty },
        "assume_init_read" => |ty| ir::CoreCallOp::MaybeUninitAssumeInitRead { ty },
        "assume_init_ref" => |ty| ir::CoreCallOp::MaybeUninitAssumeInitRef { ty },
        "assume_init_mut" => |ty| ir::CoreCallOp::MaybeUninitAssumeInitMut { ty },
        _ => return Err(format!("unsupported MaybeUninit inherent method `{name}`")),
    };
    let inner_raw = fn_args
        .first()
        .and_then(|a| a.as_type())
        .ok_or_else(|| format!("missing MaybeUninit inner type in `{name}`"))?;
    let inner_raw = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
        .map_err(|_| format!("unnormalizable MaybeUninit inner type {inner_raw:?}"))?;
    let inner_ty = ty_nested(tcx, inner_raw)?;
    let mu_raw = ty::Ty::new_adt(tcx, adt, tcx.mk_args(&[inner_raw.into()]));
    let mu_ty = ty_nested(tcx, mu_raw)?;
    if !matches!(&mu_ty, ir::Ty::Union(uty) if uty.is_maybe_uninit_of(&inner_ty)) {
        return Err(format!("unsupported MaybeUninit::{name} inner type {inner_ty:?}"));
    }
    verify_v2_layout_matches(tcx, typing_env, "MaybeUninit", inner_raw, &inner_ty, "inner")?;
    Ok(Some(make(inner_ty)))
}
/// and `core::result::Result::{is_ok, is_err, unwrap}` into
/// [`ir::CoreCallOp`].
/// Atomic operations and fences are admitted only under `--concurrent`
/// (`AliasingMode::ConcurrentV2`).
fn try_verify_sysroot_concurrent_or_result_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(path) = core_def_path(tcx, def_id) else {
        return Ok(None);
    };
    let is_concurrent = current_aliasing_mode() == ir::AliasingMode::ConcurrentV2;
    match path.as_str() {
        "core::sync::atomic::fence" if is_concurrent && fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::AtomicFence));
        }
        "core::sync::atomic::compiler_fence" if is_concurrent && fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::AtomicCompilerFence));
        }
        "core::hint::spin_loop" if fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::SpinLoop));
        }
        _ => {}
    }
    let Some(assoc) = tcx.opt_associated_item(def_id) else {
        return Ok(None);
    };
    let Some(impl_did) = assoc.impl_container(tcx) else {
        return Ok(None);
    };
    if tcx.impl_opt_trait_ref(impl_did).is_some()
        || !tcx.generics_of(def_id).own_params.is_empty()
    {
        return Ok(None);
    }
    let raw_self = tcx.type_of(impl_did).instantiate(tcx, fn_args);
    let self_ty = tcx
        .try_normalize_erasing_regions(typing_env, raw_self)
        .unwrap_or_else(|_| raw_self.skip_norm_wip());
    let ty::Adt(adt, adt_args) = self_ty.kind() else {
        return Ok(None);
    };
    let sym = assoc.name();
    let name = sym.as_str();
    if is_concurrent
        && adt_args.len() == 1
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::sync::atomic::Atomic")
    {
        let inner_raw = adt_args.type_at(0);
        let inner = ty(tcx, inner_raw)?;
        if !inner.is_atomic_elem_v2() {
            return Err(format!("unsupported Atomic element type {inner:?} in `{path}`"));
        }
        verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
        verify_v2_layout_matches(tcx, typing_env, &path, self_ty, &inner, "Atomic self")?;
        let op = match name {
            "new" => ir::CoreCallOp::AtomicNew { inner },
            "load" => ir::CoreCallOp::AtomicLoad { inner },
            "store" => ir::CoreCallOp::AtomicStore { inner },
            "swap" => ir::CoreCallOp::AtomicSwap { inner },
            "compare_exchange" => ir::CoreCallOp::AtomicCompareExchange { inner },
            "compare_exchange_weak" => ir::CoreCallOp::AtomicCompareExchangeWeak { inner },
            "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_max"
            | "fetch_min" => {
                if !matches!(inner, ir::Ty::Int(_)) {
                    return Err(format!(
                        "unsupported non-integer Atomic RMW `{path}` on {inner:?}"
                    ));
                }
                match name {
                    "fetch_add" => ir::CoreCallOp::AtomicFetchAdd { inner },
                    "fetch_sub" => ir::CoreCallOp::AtomicFetchSub { inner },
                    "fetch_and" => ir::CoreCallOp::AtomicFetchAnd { inner },
                    "fetch_or" => ir::CoreCallOp::AtomicFetchOr { inner },
                    "fetch_xor" => ir::CoreCallOp::AtomicFetchXor { inner },
                    "fetch_max" => ir::CoreCallOp::AtomicFetchMax { inner },
                    "fetch_min" => ir::CoreCallOp::AtomicFetchMin { inner },
                    _ => unreachable!(),
                }
            }
            "as_ptr" => ir::CoreCallOp::AtomicAsPtr { inner },
            "get_mut" => ir::CoreCallOp::AtomicGetMut { inner },
            "into_inner" => ir::CoreCallOp::AtomicIntoInner { inner },
            _ => return Ok(None),
        };
        return Ok(Some(op));
    }
    if adt_args.len() == 2
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::result::Result")
        && matches!(name, "is_ok" | "is_err")
    {
        let ok_ty = ty(tcx, adt_args.type_at(0))?;
        let err_ty = ty(tcx, adt_args.type_at(1))?;
        let op = match name {
            "is_ok" => ir::CoreCallOp::ResultIsOk { ok_ty, err_ty },
            "is_err" => ir::CoreCallOp::ResultIsErr { ok_ty, err_ty },
            _ => unreachable!(),
        };
        return Ok(Some(op));
    }
    // `Result::unwrap` panics on `Err(e)` through `unwrap_failed(msg, &e)`,
    // which formats `e` with `<E as fmt::Debug>::fmt` into the panic message.
    // The model runs no formatting code, so `E` must be a type whose `Debug`
    // impl is a `core` derive on plain data, which has no effect a program
    // can observe: `core::num::TryFromIntError` over a plain-data `T`, or
    // `core::array::TryFromSliceError` over `[U; N]` or `&[U; N]` (the
    // slice-to-array conversion results), where the shared array reference
    // is checked valid by `Trusted.MirSemantics` before it is returned.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1224-L1235
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1867-L1873
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/error.rs#L7-L10
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/mod.rs#L182-L183
    if adt_args.len() == 2
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::result::Result")
        && name == "unwrap"
    {
        let (ok_raw, err_raw) = (adt_args.type_at(0), adt_args.type_at(1));
        let err_path = match err_raw.kind() {
            ty::Adt(err_adt, _) => core_def_path(tcx, err_adt.did()),
            _ => None,
        };
        let ok_ty = ty(tcx, ok_raw)?;
        let err_ty = ty(tcx, err_raw)?;
        let modeled = match err_path.as_deref() {
            Some("core::num::error::TryFromIntError") => ok_ty.is_supported_v2_data(),
            Some("core::array::TryFromSliceError") => ok_ty.is_slice_to_array_target(),
            _ => false,
        };
        if !modeled || !err_ty.is_supported_v2_data() {
            return Err(format!(
                "unsupported core/alloc call `{path}` on `Result<{ok_raw:?}, {err_raw:?}>`: only \
                 a `core::num::TryFromIntError` error over plain data, or a \
                 `core::array::TryFromSliceError` error over an array or a shared array \
                 reference of plain data, is modeled"
            ));
        }
        return Ok(Some(ir::CoreCallOp::ResultUnwrap { ok_ty, err_ty }));
    }
    Ok(None)
}

/// Resolve only the core implementations for a byte slice, a shared byte
/// slice, Ordering or an array. In particular, the blanket reference impl
/// forwards `PartialOrd::le(*self, *other)` (library/core/src/cmp.rs:2146),
/// so accepting its path alone would also admit user-defined comparisons.
/// The slice specialization calls `SliceOrd::compare(self, other)`
/// (library/core/src/slice/cmp.rs:40), Ordering uses e.g.
/// `self.as_raw() < 0` (cmp.rs:482), and arrays return `&self[..]`
/// (array/mod.rs:209), all at rust-lang/rust
/// f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
fn try_key_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    use ir::{BinOp, CoreCallOp};
    let method =
        tcx.opt_associated_item(def_id).and_then(|item| item.trait_item_def_id()).unwrap_or(def_id);
    let Some(path) = core_def_path(tcx, method) else { return Ok(None) };
    let op = match path.as_str() {
        "core::cmp::Ordering::is_lt" | "core::cmp::PartialOrd::lt" => Some(BinOp::Lt),
        "core::cmp::Ordering::is_le" | "core::cmp::PartialOrd::le" => Some(BinOp::Le),
        "core::cmp::Ordering::is_gt" | "core::cmp::PartialOrd::gt" => Some(BinOp::Gt),
        "core::cmp::Ordering::is_ge" | "core::cmp::PartialOrd::ge" => Some(BinOp::Ge),
        "core::cmp::Ordering::is_eq" | "core::cmp::PartialEq::eq" => Some(BinOp::Eq),
        "core::cmp::Ordering::is_ne" | "core::cmp::PartialEq::ne" => Some(BinOp::Ne),
        "core::cmp::Ord::cmp" => Some(BinOp::Cmp),
        "core::convert::AsRef::as_ref" => None,
        _ => return Ok(None),
    };
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, tcx.fn_sig(def_id).instantiate(tcx, fn_args))
        .map_err(|_| format!("{path}: failed to normalize signature"))?;
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    let shared = |t: ty::Ty<'tcx>| match *t.kind() {
        ty::Ref(_, pt, rustc_ast::Mutability::Not) => Some(pt),
        _ => None,
    };
    let bytes = |t: ty::Ty<'tcx>| matches!(t.kind(), ty::Slice(elem) if *elem == tcx.types.u8);
    let ordering = |t: ty::Ty<'tcx>| {
        matches!(t.kind(), ty::Adt(adt, _) if tcx.is_lang_item(
            adt.did(), rustc_hir::LangItem::OrderingEnum
        ))
    };
    let result = match (op, sig.inputs()) {
        (None, [arg]) => {
            let (Some(array), Some(slice)) = (shared(*arg), shared(sig.output())) else {
                return Ok(None);
            };
            // The forwarding impl calls "<T as AsRef<U>>::as_ref(*self)".
            // For T = U = [u8] the second impl returns "self".
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L712-L720
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L845-L850
            if shared(array) == Some(slice)
                && bytes(slice)
                && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
            {
                CoreCallOp::SliceAsRefBytes
            } else if matches!((array.kind(), slice.kind()),
                (ty::Array(a, _), ty::Slice(b)) if a == b)
            {
                CoreCallOp::ArrayAsSlice
            } else {
                return Ok(None);
            }
        }
        (Some(op), [arg]) if ordering(*arg) && path.starts_with("core::cmp::Ordering::") => {
            CoreCallOp::OrderingTest { op }
        }
        (Some(op), [lhs, rhs]) if lhs == rhs => {
            let Some(t) = shared(*lhs) else { return Ok(None) };
            if ordering(t) && matches!(op, BinOp::Eq | BinOp::Ne) {
                CoreCallOp::OrderingEq { is_ne: op == BinOp::Ne }
            } else if bytes(t) || shared(t).is_some_and(bytes) {
                CoreCallOp::ByteSliceCmp { op, by_ref: !bytes(t) }
            } else {
                return Ok(None);
            }
        }
        _ => return Ok(None),
    };
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{path}: cannot resolve method: {err:?}"))?
        .ok_or_else(|| format!("{path}: unresolved method"))?;
    let ty::InstanceKind::Item(did) = inst.def else {
        return Err(format!("{path}: expected a core item"));
    };
    if core_def_path(tcx, did).is_none()
        || tcx.intrinsic(did).is_some()
        || (did != method && tcx.associated_item(did).trait_item_def_id() != Some(method))
    {
        return Err(format!("{path}: unexpected method implementation"));
    }
    crate::extract::codegen_attrs_for_def(tcx, did, false)?;
    Ok(Some(result))
}

/// Map a returning call to a sysroot `core` or `alloc` function onto the
/// closed [`ir::CoreCallOp`] table, refusing every other callee. Capture has
/// replaced the calls that run the library's own body before
/// ([`crate::extract::expand`]).
///
/// The callee is identified by [`core_or_alloc_def_path`] (pinned to the
/// sysroot `alloc` or the authenticated sysroot `core`), after resolving a
/// `core`/`alloc` trait method to its impl, and the generic arguments select
/// the operand types. Each entry corresponds to one pinned `library/core`
/// definition; `ir::Body::try_new` checks argument and destination types,
/// and `Trusted.MirSemantics` states the operational semantics:
///
/// - `<[T]>::{len, is_empty, split_at, split_at_mut, as_ptr, as_mut_ptr}`,
///   `<[T]>::{last, copy_from_slice}`, `<[T]>::get::<usize>`, and
///   `get` and `copy_within` with `Range<usize>` on byte slices in
///   Profile v2 and integer slices under Tree Borrows,
///   `core::slice::{from_raw_parts, from_raw_parts_mut}`, and
///   `core::ops::index::{Index::index, IndexMut::index_mut}` on `[T]` and
///   `[T; N]` for `Range`, `RangeFrom`, and `RangeTo` over `usize` (mixing
///   reference and raw-pointer locals remains refused under Profile v2
///   `NoAliasingV2` and is admitted under opt-in Profile v3 `TreeBorrowsV3`);
/// - `<[T]>::get_unchecked::<I>`
///   (`get_unchecked<I>(&self, index: I) -> &I::Output`), admitted for
///   `I = Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>` (over integer
///   slices `[Int]`), or `usize` (over sized ref-free elements and owned data,
///   `SliceIndex<[T]>` in `library/core/src/slice/index.rs`), and
///   `<[T]>::get_unchecked_mut::<usize>` over the same elements;
/// - `<*const T>::{add, offset, sub, wrapping_offset, wrapping_add,
///   wrapping_sub, byte_offset, byte_add, byte_sub, wrapping_byte_offset,
///   wrapping_byte_add, wrapping_byte_sub, cast, is_null, is_aligned, read,
///   read_unaligned, copy_to, copy_to_nonoverlapping}`, `<*mut T>::{add,
///   offset, sub, wrapping_offset, wrapping_add, wrapping_sub, byte_offset,
///   byte_add, byte_sub, wrapping_byte_offset, wrapping_byte_add,
///   wrapping_byte_sub, cast, is_null, is_aligned, read, read_unaligned,
///   write, write_unaligned, copy_to, copy_to_nonoverlapping, copy_from,
///   copy_from_nonoverlapping, swap}`, `core::ptr::{null, null_mut}`,
///   `core::ptr::{slice_from_raw_parts, slice_from_raw_parts_mut}`,
///   `core::ptr::{read, read_unaligned, write, write_unaligned}`, and
///   `core::ptr::{copy, copy_nonoverlapping, swap}` (element-stride arithmetic
///   and `null`/`null_mut` require `T: Sized`, with matching Profile v2 layout
///   for arithmetic; byte-stride arithmetic admits sized and unsized `[T]` /
///   `str` pointees while preserving wide metadata;
///   `slice_from_raw_parts{,_mut}` constructs `*const [T]` / `*mut [T]`
///   preserving data address, provenance, and `len` metadata with no
///   dereference or validity checks; `cast::<U>` preserves address and
///   provenance for thin-to-thin and wide-to-thin slice casts to a sized
///   pointee `U`);
/// - `core::num` inherent integer methods `unchecked_sub` (`usize` only),
///   `is_multiple_of` / `next_multiple_of` / `div_ceil` / `next_power_of_two`
///   / `midpoint` (unsigned), `checked_{add, mul, sub, shl}`,
///   `saturating_{add, sub, mul}`,
///   `wrapping_{shl, shr}`, `rotate_{left, right}`, `leading_zeros`,
///   `count_ones`, `trailing_zeros`, `count_zeros`, `swap_bytes`,
///   `reverse_bits`, `{to, from}_{le, be}`, `overflowing_{add, sub, mul}`,
///   `{to, from}_{le, be, ne}_bytes`;
/// - the lossless integer conversions
///   `<$large as core::convert::From<$small>>::from` and
///   `<$small as core::convert::Into<$large>>::into`
///   ([`try_verify_sysroot_int_from_call`]);
/// - the checked integer conversions
///   `<$target as core::convert::TryFrom<$source>>::try_from` and
///   `<$source as core::convert::TryInto<$target>>::try_into`
///   ([`try_verify_sysroot_int_try_from_call`]), and
///   `core::result::Result::<T, core::num::TryFromIntError>::unwrap` on
///   their results;
/// - the slice-to-array conversions
///   `<[T; N] as core::convert::TryFrom<&[T]>>::try_from`,
///   `<&[T; N] as core::convert::TryFrom<&[T]>>::try_from`, and the
///   `core::convert::TryInto` calls that forward to them
///   ([`try_verify_sysroot_slice_to_array_call`]),
///   `core::result::Result::<U, core::array::TryFromSliceError>::unwrap` on
///   their results, `<[T]>::{first_chunk, last_chunk, as_chunks}::<N>` and
///   `<[T]>::as_chunks_mut::<N>` over sized ref-free elements;
/// - `core::cmp::{min, max}` and `core::cmp::Ord::{min, max, clamp}` on
///   primitive integers, `core::mem::{replace, swap}`,
///   `core::mem::size_of` (sized Profile v2 layout types),
///   `core::mem::zeroed` (sized non-heap-handle Profile v2 types; fails closed
///   with `.unsupported` on invalid all-zero values),
///   `core::mem::size_of_val<T: ?Sized>(val: &T)`
///   (sized Profile v2 pointees plus unsized `str` and `[T]` over sized-no-ref
///   or owned-data elements whose layout matches `rustc`),
///   `core::str::<impl str>::as_bytes`,
///   `core::option::Option::<T>::{is_some, is_none, take, unwrap}`, and
///   structural `<[T; N] as core::cmp::PartialEq>::eq`.
///
/// It also maps the `Vec<T, Global>` and `Box<T, Global>` methods matched
/// below, whose contracts are stated in `Trusted.MirSemantics.AllocContracts`,
/// the calls that clone, move, or drop their elements
/// ([`vec_core_call_op`]), and further slice operations
/// ([`slice_core_call_op`]).
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L101-L138
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L639-L660
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L726-L760
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L1953-L1992
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/raw.rs#L124-L191
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/index.rs#L237-L616
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/mod.rs#L383-L405
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/index.rs#L73-L179
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L22-L35
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L48-L50
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L811-L832
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1207-L1253
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1332-L1337
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L22-L24
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L31-L33
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L909-L930
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1299-L1385
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1473-L1479
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1598-L1603
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L530-L545
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L1812-L1824
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L2014-L2023
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/uint_macros.rs#L84-L4085
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/int_macros.rs#L76-L3887
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1034-L1078
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/str/mod.rs#L498-L501
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L632-L1903
///
/// Disjointness invariant for `--exclude-trait`: every admitted `core_call_op`
/// must remain free of trait dispatch into crate-local excluded impls; adding
/// any new `core`/`alloc` op whose bounds or body can invoke a trait method
/// must be checked against `ExclusionIndex::check_fn_ty` (which also rejects
/// non-local `FnDef`s whose elaborated `predicates_of` bound a type by an
/// excluded trait, unless `has_only_sysroot_impls` accepts that type).
pub(in crate::extract) fn core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::CoreCallOp> {
    if let Some(op) =
        try_verify_sysroot_concurrent_or_result_call(tcx, typing_env, def_id, fn_args)?
    {
        return Ok(op);
    }
    if let Some(op) = super::iterator_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_default_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_int_from_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_int_try_from_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_slice_to_array_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_key_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    // Byte slices come first: Tree Borrows runs their operation, but no
    // structural one.
    if let Some(op) = structural_compare_op(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_partial_eq_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_ord_cmp_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_manually_drop_core_call_op(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_maybe_uninit_core_call_op(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_fmt_write_str_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    // `Index`/`IndexMut` on slices, `PartialEq::eq` on arrays, and every
    // `PartialEq::ne` are classified below by their trait method and generic
    // arguments. Resolving them would yield `core` impl paths that the closed
    // table does not list.
    let trait_level = core_or_alloc_def_path(tcx, def_id).as_deref()
        == Some("core::cmp::PartialEq::ne")
        || matches!(
            core_or_alloc_def_path(tcx, def_id).as_deref(),
            Some(
                "core::ops::index::Index::index"
                    | "core::ops::index::IndexMut::index_mut"
                    | "core::cmp::PartialEq::eq"
            )
        ) && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Slice(_) | ty::Array(..)));
    let (def_id, fn_args) = if !trait_level
        && tcx.trait_of_assoc(def_id).is_some()
        && core_or_alloc_def_path(tcx, def_id).is_some()
    {
        if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
            (inst.def_id(), inst.args)
        } else {
            (def_id, fn_args)
        }
    } else {
        (def_id, fn_args)
    };
    let Some(path) = core_or_alloc_def_path(tcx, def_id) else {
        return Err(unsupported_callee(tcx, def_id));
    };
    if let Some(x86) = path.strip_prefix("core::core_arch::x86::") {
        return x86_call(tcx, typing_env, x86, fn_args);
    }
    if let Some(neon) = path.strip_prefix("core::core_arch::")
        && (neon.starts_with("aarch64::") || neon.starts_with("arm_shared::"))
    {
        return neon_call(tcx, typing_env, neon, fn_args);
    }
    let usize_int = IntTy {
        width: IntWidth::Isize,
        signed: false,
    };
    let usize_ty = ir::Ty::Int(usize_int);
    if let Some((ity, method)) = parse_core_num_impl_method(path.as_str()) {
        return match method {
            "is_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumIsMultipleOf(ity)),
            "next_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumNextMultipleOf(ity)),
            "div_ceil" if !ity.signed => Ok(ir::CoreCallOp::NumDivCeil(ity)),
            // Pinned unsigned midpoint uses a wider sum, or for u128
            // "((self ^ rhs) >> 1) + (self & rhs)". Signed midpoint rounds
            // toward zero and requires a separate contract.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/mod.rs#L129-L240
            "midpoint" if !ity.signed => Ok(ir::CoreCallOp::NumMidpoint(ity)),
            "checked_add" => Ok(ir::CoreCallOp::NumCheckedAdd(ity)),
            "checked_mul" => Ok(ir::CoreCallOp::NumCheckedMul(ity)),
            "checked_sub" => Ok(ir::CoreCallOp::NumCheckedSub(ity)),
            "checked_shl" => Ok(ir::CoreCallOp::NumCheckedShl(ity)),
            "saturating_add" => Ok(ir::CoreCallOp::NumSaturatingAdd(ity)),
            "saturating_sub" => Ok(ir::CoreCallOp::NumSaturatingSub(ity)),
            "saturating_mul" => Ok(ir::CoreCallOp::NumSaturatingMul(ity)),
            "wrapping_shl" => Ok(ir::CoreCallOp::NumWrappingShl(ity)),
            "wrapping_shr" => Ok(ir::CoreCallOp::NumWrappingShr(ity)),
            "rotate_left" => Ok(ir::CoreCallOp::NumRotateLeft(ity)),
            "rotate_right" => Ok(ir::CoreCallOp::NumRotateRight(ity)),
            "leading_zeros" => Ok(ir::CoreCallOp::NumLeadingZeros(ity)),
            "count_ones" => Ok(ir::CoreCallOp::NumCountOnes(ity)),
            "trailing_zeros" => Ok(ir::CoreCallOp::NumTrailingZeros(ity)),
            "count_zeros" => Ok(ir::CoreCallOp::NumCountZeros(ity)),
            "swap_bytes" => Ok(ir::CoreCallOp::NumSwapBytes(ity)),
            "reverse_bits" => Ok(ir::CoreCallOp::NumReverseBits(ity)),
            "to_le" => Ok(ir::CoreCallOp::NumToLe(ity)),
            "from_le" => Ok(ir::CoreCallOp::NumFromLe(ity)),
            "to_be" => Ok(ir::CoreCallOp::NumToBe(ity)),
            "from_be" => Ok(ir::CoreCallOp::NumFromBe(ity)),
            "next_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumNextPowerOfTwo(ity)),
            "is_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumIsPowerOfTwo(ity)),
            "overflowing_add" => Ok(ir::CoreCallOp::NumOverflowingAdd(ity)),
            "overflowing_sub" => Ok(ir::CoreCallOp::NumOverflowingSub(ity)),
            "overflowing_mul" => Ok(ir::CoreCallOp::NumOverflowingMul(ity)),
            "unchecked_sub" if ity == usize_int => Ok(ir::CoreCallOp::UsizeUncheckedSub),
            "to_le_bytes" => Ok(ir::CoreCallOp::IntToLeBytes { int_ty: ity }),
            "from_le_bytes" => Ok(ir::CoreCallOp::IntFromLeBytes { int_ty: ity }),
            "to_be_bytes" => Ok(ir::CoreCallOp::IntToBeBytes { int_ty: ity }),
            "from_be_bytes" => Ok(ir::CoreCallOp::IntFromBeBytes { int_ty: ity }),
            "to_ne_bytes" => Ok(ir::CoreCallOp::IntToNeBytes { int_ty: ity }),
            "from_ne_bytes" => Ok(ir::CoreCallOp::IntFromNeBytes { int_ty: ity }),
            _ => Err(format!("unsupported core call `{path}`")),
        };
    }
    if let Some(ity) = parse_core_cmp_ord_int_clamp(path.as_str()) {
        return Ok(ir::CoreCallOp::CmpClamp(ity));
    }
    if let Some(op) = non_null_core_call_op(tcx, &path, fn_args) {
        return op;
    }
    if let Some(op) = slice_core_call_op(tcx, &path, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = structural_clone_op(tcx, typing_env, def_id, &path, fn_args)? {
        return Ok(op);
    }
    // Stored ranges, children and page leases need the precise Option
    // layout and ownership checks of VecPop in both profiles.
    // "self.len -= 1;" precedes the move out of the old last slot.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L2850-L2860
    if path == "alloc::vec::Vec::<T, A>::pop"
        && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
        && fn_args.types().next().is_some_and(|t| {
            ty(tcx, t).is_ok_and(|e| {
                e.is_half_open_usize_range() || e.is_spliced_child() || e.is_path_element()
            })
        })
    {
        check_alloc_global_arg(tcx, fn_args, 1, &path)?;
        return Ok(ir::CoreCallOp::VecPop);
    }
    if let Some(op) = vec_core_call_op(tcx, typing_env, &path, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = crate::extract::collections::btree_set_op(tcx, typing_env, &path, fn_args)? {
        return Ok(op);
    }
    match path.as_str() {
        "core::slice::<impl [T]>::len"
        | "core::ptr::const_ptr::<impl *const [T]>::len"
        | "core::ptr::mut_ptr::<impl *mut [T]>::len" => Ok(ir::CoreCallOp::SliceLen),
        "core::slice::<impl [T]>::get_unchecked" => {
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing index type argument in {path}"))?;
            match ty(tcx, idx_ty)? {
                ir::Ty::RangeTo { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeTo)
                }
                ir::Ty::RangeFrom { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeFrom)
                }
                ir::Ty::Range { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRange)
                }
                ir::Ty::Int(ity) if ity == usize_int => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedIndex)
                }
                other => Err(format!(
                    "unsupported get_unchecked index type {other:?}"
                )),
            }
        }
        // Only the concrete sysroot range is modeled here. In particular,
        // a user-defined RangeBounds impl could run arbitrary Rust code.
        // rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
        // library/core/src/slice/mod.rs:281-283,572-577,4321-4327
        // > if let [.., last] = self { Some(last) } else { None }
        // > index.get(self)
        // > unsafe { copy_from_slice_impl(self, src) }
        // library/core/src/slice/index.rs:362-375, slice/mod.rs:4356-4371
        // > unsafe impl<T> const SliceIndex<[T]> for ops::Range<usize> {
        // > let count = src_end - src_start;
        // > ptr::copy(src_ptr, dest_ptr, count);
        // "if let [.., last] = self { Some(last) } else { None }"
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L304-L306
        "core::slice::<impl [T]>::last_mut"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.as_slice(), [arg] if arg.as_type().is_some_and(|t|
                    ty(tcx, t).is_ok_and(|e| e.is_half_open_usize_range() || e.is_spliced_child()))) =>
        {
            Ok(ir::CoreCallOp::SliceLastMut)
        }
        "core::slice::<impl [T]>::last"
        | "core::slice::<impl [T]>::get"
        | "core::slice::<impl [T]>::copy_within"
        | "core::slice::<impl [T]>::copy_from_slice" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            // last returns a shared element of the same stored type.
            // Even records owning a separator stay behind that borrow.
            // "if let [.., last] = self { Some(last) } else { None }"
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L281-L283
            if path.ends_with("::get")
                && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.get(1).and_then(|x| x.as_type()) == Some(tcx.types.usize)
                && let Ok(elem) = ty(tcx, elem_ty)
                && (elem.is_half_open_usize_range() || elem == usize_ty)
            {
                return Ok(ir::CoreCallOp::SliceGet { elem });
            }
            if path.ends_with("::last")
                && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && let Ok(elem) = ty(tcx, elem_ty)
                && (elem.is_shared_record() || elem.is_path_element())
            {
                return Ok(ir::CoreCallOp::SliceLast { elem });
            }
            let elem = verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?;
            if current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3 {
                if !matches!(elem, ir::Ty::Int(_)) {
                    return Err(format!("expected an integer slice in Tree Borrows: {path}"));
                }
                if path.ends_with("::copy_from_slice") {
                    return Ok(ir::CoreCallOp::SliceCopyFromSlice { elem });
                }
                if path.ends_with("::last") {
                    if elem_ty == tcx.types.usize {
                        return Ok(ir::CoreCallOp::SliceLast { elem });
                    }
                    return Err(format!("unsupported slice call in Tree Borrows: {path}"));
                }
                let index = fn_args
                    .get(1)
                    .and_then(|arg| arg.as_type())
                    .ok_or_else(|| format!("missing range type in {path}"))?;
                if !matches!(ty(tcx, index)?, ir::Ty::Range { elem: e } if *e == usize_ty) {
                    return Err(format!("expected Range<usize> in {path}"));
                }
                return Ok(if path.ends_with("::get") {
                    ir::CoreCallOp::SliceGetRange { elem }
                } else {
                    ir::CoreCallOp::SliceCopyWithin { elem }
                });
            }
            if path.ends_with("::copy_within")
                && current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && elem.is_byte()
                && fn_args.get(1).and_then(|a| a.as_type()).is_some_and(
                    |i| matches!(ty(tcx, i), Ok(ir::Ty::Range { elem: e }) if *e == usize_ty),
                )
            {
                return Ok(ir::CoreCallOp::SliceCopyWithin { elem });
            }
            if path.ends_with("::get") {
                let index = fn_args.get(1).and_then(|a| a.as_type());
                if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                    && elem.is_byte()
                    && index.is_some_and(
                        |i| matches!(ty(tcx, i), Ok(ir::Ty::Range { elem: e }) if *e == usize_ty),
                    )
                {
                    return Ok(ir::CoreCallOp::SliceGetRange { elem });
                }
                if index != Some(tcx.types.usize) {
                    return Err(format!("unsupported {path} index type (expected usize)"));
                }
                Ok(ir::CoreCallOp::SliceGet { elem })
            } else if path.ends_with("::last") {
                Ok(ir::CoreCallOp::SliceLast { elem })
            } else if path.ends_with("::copy_from_slice") {
                Ok(ir::CoreCallOp::SliceCopyFromSlice { elem })
            } else {
                Err(format!("unsupported core call `{path}`"))
            }
        }
        "core::slice::<impl [T]>::is_empty" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceIsEmpty {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Shared,
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at_mut" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Mut,
                elem: ty(tcx, elem_ty)?,
            })
        }
        // `<[T]>::{first_chunk, last_chunk, as_chunks, as_chunks_mut}::<N>`:
        // library/core/src/slice/mod.rs:1553-1563 (same pin)
        // > assert!(N != 0, "chunk size must be non-zero");
        // `fn_args` is `[T, N]`, the impl's `T` and the method's `const N`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L327-L335
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L509-L517
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L1397-L1407
        "core::slice::<impl [T]>::first_chunk"
        | "core::slice::<impl [T]>::last_chunk"
        | "core::slice::<impl [T]>::as_chunks"
        | "core::slice::<impl [T]>::as_chunks_mut" => {
            if path.ends_with("::as_chunks_mut")
                && current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3 {
                return Err(format!("unsupported slice call in Tree Borrows: {path}"));
            }
            let [elem_arg, len_arg] = fn_args.as_slice() else {
                return Err(format!("unexpected generic arguments {fn_args:?} in {path}"));
            };
            let (Some(elem_ty), Some(len_ct)) = (elem_arg.as_type(), len_arg.as_const()) else {
                return Err(format!("unexpected generic arguments {fn_args:?} in {path}"));
            };
            // The model points at `[T; N]` chunks with their Profile v2
            // layout, so that layout must agree with `rustc`'s.
            let chunk_ty = ty::Ty::new_array_with_const_len(tcx, elem_ty, len_ct);
            let ir::Ty::Array { elem, len } =
                verify_pointee_v2_layout(tcx, typing_env, chunk_ty, &path)?
            else {
                return Err(format!("chunk type of {path} is not an array"));
            };
            let elem = *elem;
            Ok(if path.ends_with("::first_chunk") {
                ir::CoreCallOp::SliceFirstChunk { elem, len }
            } else if path.ends_with("::last_chunk") {
                ir::CoreCallOp::SliceLastChunk { elem, len }
            } else if path.ends_with("::as_chunks_mut") {
                ir::CoreCallOp::SliceAsChunksMut { elem, len }
            } else {
                ir::CoreCallOp::SliceAsChunks { elem, len }
            })
        }
        "core::slice::<impl [T]>::as_ptr" | "core::slice::<impl [T]>::as_mut_ptr" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            let elem = verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?;
            Ok(if path.ends_with("::as_mut_ptr") {
                ir::CoreCallOp::SliceAsMutPtr { elem }
            } else {
                ir::CoreCallOp::SliceAsPtr { elem }
            })
        }
        "core::slice::raw::from_raw_parts"
        | "core::slice::from_raw_parts"
        | "core::slice::raw::from_raw_parts_mut"
        | "core::slice::from_raw_parts_mut" => {
            let mut type_args = fn_args.types();
            let elem_ty = type_args
                .next()
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            if type_args.next().is_some() {
                return Err(format!("unexpected extra type arguments in {path}"));
            }
            let elem = verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?;
            Ok(if path.ends_with("_mut") {
                ir::CoreCallOp::SliceFromRawPartsMut { elem }
            } else {
                ir::CoreCallOp::SliceFromRawParts { elem }
            })
        }
        "core::ops::index::Index::index" | "core::ops::index::IndexMut::index_mut" => {
            let mutability = if path == "core::ops::index::IndexMut::index_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let self_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Idx type argument in {path}"))?;
            match (ty(tcx, self_ty)?, ty(tcx, idx_ty)?) {
                (ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. }, ir::Ty::Range { elem: idx_e })
                    if *idx_e == usize_ty =>
                {
                    Ok(ir::CoreCallOp::SliceIndexRange {
                        mutability,
                        elem: *elem,
                    })
                }
                (
                    ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. },
                    ir::Ty::RangeFrom { elem: idx_e },
                ) if *idx_e == usize_ty => Ok(ir::CoreCallOp::SliceIndexRangeFrom {
                    mutability,
                    elem: *elem,
                }),
                // library/core/src/slice/index.rs:527-534 (same pin)
                // > (0..self.end).index(slice)
                (
                    ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. },
                    ir::Ty::RangeTo { elem: idx_e },
                ) if *idx_e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceIndexRangeTo { mutability, elem: *elem })
                }
                (s_ty, i_ty) => Err(format!(
                    "unsupported {path} receiver/index types ({s_ty:?}, {i_ty:?})"
                )),
            }
        }
        "core::cmp::min"
        | "core::cmp::max"
        | "core::cmp::Ord::min"
        | "core::cmp::Ord::max" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            match ty(tcx, arg_ty)? {
                ir::Ty::Int(ity) => Ok(if path.ends_with("::min") {
                    ir::CoreCallOp::CmpMin(ity)
                } else {
                    ir::CoreCallOp::CmpMax(ity)
                }),
                other => Err(format!("unsupported {path} integer type {other:?}")),
            }
        }
        "core::cmp::Ord::clamp" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            match ty(tcx, arg_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::CmpClamp(ity)),
                other => Err(format!("unsupported {path} integer type {other:?}")),
            }
        }
        "core::mem::replace" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            Ok(ir::CoreCallOp::MemReplace {
                ty: ty(tcx, arg_ty)?,
            })
        }
        "core::mem::swap" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            Ok(ir::CoreCallOp::MemSwap {
                ty: ty(tcx, arg_ty)?,
            })
        }
        "core::mem::size_of" | "core::mem::zeroed" => {
            let is_zeroed = path == "core::mem::zeroed";
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let ty_ir = ty(tcx, arg_ty)?;
            // `ty` admits a top-level `NonNull<T>` as `*mut T`, whose
            // all-zero value (null) the model would accept; `rustc`'s
            // `assert_zero_valid` aborts instead, so refuse it.
            if is_zeroed && is_nonnull_ptr_ty(tcx, arg_ty) {
                return Err(format!("unsupported {path} type {arg_ty:?}: null NonNull"));
            }
            if !ty_ir.is_sized()
                || !ty_ir.is_supported_v2_local()
                || (is_zeroed
                    && (ty_ir.has_heap_handle_v2() || matches!(ty_ir, ir::Ty::OverflowPair(_))))
            {
                return Err(format!("unsupported {path} type {ty_ir:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &ty_ir, "type")?;
            Ok(if is_zeroed {
                ir::CoreCallOp::MemZeroed { ty: ty_ir }
            } else {
                ir::CoreCallOp::MemSizeOf { ty: ty_ir }
            })
        }
        "core::mem::size_of_val" | "core::mem::align_of_val" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let pt_ir = ty(tcx, arg_ty)?;
            match (arg_ty.kind(), &pt_ir) {
                (ty::Dynamic(..), ir::Ty::DynTrait { .. }) | (ty::Str, ir::Ty::Str) => {}
                (ty::Slice(elem_raw), ir::Ty::Slice { elem }) => {
                    if !elem.is_sized_no_ref() && !elem.is_owned_data() {
                        return Err(format!(
                            "unsupported {path} slice element type {elem:?}"
                        ));
                    }
                    verify_v2_layout_matches(
                        tcx,
                        typing_env,
                        &path,
                        *elem_raw,
                        elem,
                        "slice element",
                    )?;
                }
                _ => {
                    if !pt_ir.is_sized()
                        || (!pt_ir.is_supported_v2_pointee() && !pt_ir.is_owned_data())
                    {
                        return Err(format!("unsupported {path} pointee type {pt_ir:?}"));
                    }
                    verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &pt_ir, "pointee")?;
                }
            }
            if path == "core::mem::size_of_val" {
                Ok(ir::CoreCallOp::MemSizeOfVal { pointee: pt_ir })
            } else {
                Ok(ir::CoreCallOp::MemAlignOfVal { pointee: pt_ir })
            }
        }
        // Deref calls "self.as_str()", which returns
        // "str::from_utf8_unchecked(self.vec.as_slice())".
        // library/alloc/src/string.rs:1061-1065,2831-2838, rust-lang/rust
        // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        "<alloc::string::String as core::ops::deref::Deref>::deref"
        | "alloc::string::String::as_str"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2 =>
        {
            Ok(ir::CoreCallOp::StringAsStr)
        }
        // "let s: &str = self;" then "String::from(s)" for str.
        // Do not select the generic Display formatting route.
        // library/alloc/src/string.rs:2904-2909,3051-3085,3121-3129,
        // rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        "<T as alloc::string::ToString>::to_string"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.types().next(), Some(t) if t.is_str()) =>
        {
            Ok(ir::CoreCallOp::StrToString)
        }
        "core::str::<impl str>::as_bytes" => Ok(ir::CoreCallOp::StrAsBytes),
        "core::intrinsics::simd::simd_splat"
        | "core::core_simd::vector::Simd::<T, N>::splat"
        | "core::simd::Simd::<T, N>::splat" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [lane_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let simd_raw = sig.output();
            let simd_ir = ty(tcx, simd_raw)?;
            let lane_ir = ty(tcx, *lane_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD return type {simd_ir:?} in {path}"));
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || lane_ir != elem.to_ty() {
                return Err(format!(
                    "mismatched lane type {lane_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, simd_raw, &simd_ir, "simd")?;
            Ok(ir::CoreCallOp::SimdSplat { ty: simd_ir })
        }
        "core::core_simd::vector::Simd::<T, N>::from_array"
        | "core::simd::Simd::<T, N>::from_array" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [arr_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let simd_raw = sig.output();
            let simd_ir = ty(tcx, simd_raw)?;
            let arr_ir = ty(tcx, *arr_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD return type {simd_ir:?} in {path}"));
            };
            let expected_arr = ir::Ty::Array {
                elem: Box::new(elem.to_ty()),
                len: *lanes,
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || arr_ir != expected_arr {
                return Err(format!(
                    "mismatched array type {arr_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, simd_raw, &simd_ir, "simd")?;
            verify_v2_layout_matches(tcx, typing_env, &path, *arr_raw, &arr_ir, "array")?;
            Ok(ir::CoreCallOp::SimdFromArray { ty: simd_ir })
        }
        "core::core_simd::vector::Simd::<T, N>::to_array"
        | "core::simd::Simd::<T, N>::to_array" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [simd_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let arr_raw = sig.output();
            let simd_ir = ty(tcx, *simd_raw)?;
            let arr_ir = ty(tcx, arr_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD input type {simd_ir:?} in {path}"));
            };
            let expected_arr = ir::Ty::Array {
                elem: Box::new(elem.to_ty()),
                len: *lanes,
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || arr_ir != expected_arr {
                return Err(format!(
                    "mismatched array type {arr_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, *simd_raw, &simd_ir, "simd")?;
            verify_v2_layout_matches(tcx, typing_env, &path, arr_raw, &arr_ir, "array")?;
            Ok(ir::CoreCallOp::SimdToArray { ty: simd_ir })
        }
        // `core::intrinsics::simd::simd_{add, ..., ge}<T>(T, T) -> T` (the
        // comparisons return `U`), on integer lanes only: float lanes stay
        // unsupported (`Trusted.MirSemantics.execSimdLanewiseV2`).
        "core::intrinsics::simd::simd_add"
        | "core::intrinsics::simd::simd_sub"
        | "core::intrinsics::simd::simd_mul"
        | "core::intrinsics::simd::simd_div"
        | "core::intrinsics::simd::simd_rem"
        | "core::intrinsics::simd::simd_shl"
        | "core::intrinsics::simd::simd_shr"
        | "core::intrinsics::simd::simd_and"
        | "core::intrinsics::simd::simd_or"
        | "core::intrinsics::simd::simd_xor"
        | "core::intrinsics::simd::simd_eq"
        | "core::intrinsics::simd::simd_ne"
        | "core::intrinsics::simd::simd_lt"
        | "core::intrinsics::simd::simd_le"
        | "core::intrinsics::simd::simd_gt"
        | "core::intrinsics::simd::simd_ge" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [lhs_raw, rhs_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let out_raw = sig.output();
            let simd_ir = ty(tcx, *lhs_raw)?;
            let rhs_ir = ty(tcx, *rhs_raw)?;
            let out_ir = ty(tcx, out_raw)?;
            let ir::Ty::Simd { elem: elem @ ir::SimdElemTy::Int(ity), lanes, align_log2 } =
                &simd_ir
            else {
                return Err(format!("unsupported SIMD operand type {simd_ir:?} in {path}"));
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || rhs_ir != simd_ir {
                return Err(format!(
                    "mismatched SIMD operand types {simd_ir:?} and {rhs_ir:?} in {path}"
                ));
            }
            let name = path.trim_start_matches("core::intrinsics::simd::");
            let is_cmp = matches!(
                name,
                "simd_eq" | "simd_ne" | "simd_lt" | "simd_le" | "simd_gt" | "simd_ge"
            );
            let out_ok = if is_cmp {
                matches!(
                    &out_ir,
                    ir::Ty::Simd {
                        elem: mask_elem @ ir::SimdElemTy::Int(mask_ity),
                        lanes: mask_lanes,
                        align_log2: mask_align,
                    } if mask_ity.width == ity.width
                        && mask_lanes == lanes
                        && ir::simd_admitted(*mask_elem, *mask_lanes, *mask_align)
                )
            } else {
                out_ir == simd_ir
            };
            if !out_ok {
                return Err(format!(
                    "mismatched SIMD result type {out_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, *lhs_raw, &simd_ir, "simd")?;
            verify_v2_layout_matches(tcx, typing_env, &path, out_raw, &out_ir, "simd result")?;
            let ty = simd_ir;
            Ok(match name {
                "simd_add" => ir::CoreCallOp::SimdAdd { ty },
                "simd_sub" => ir::CoreCallOp::SimdSub { ty },
                "simd_mul" => ir::CoreCallOp::SimdMul { ty },
                "simd_div" => ir::CoreCallOp::SimdDiv { ty },
                "simd_rem" => ir::CoreCallOp::SimdRem { ty },
                "simd_shl" => ir::CoreCallOp::SimdShl { ty },
                "simd_shr" => ir::CoreCallOp::SimdShr { ty },
                "simd_and" => ir::CoreCallOp::SimdAnd { ty },
                "simd_or" => ir::CoreCallOp::SimdOr { ty },
                "simd_xor" => ir::CoreCallOp::SimdXor { ty },
                "simd_eq" => ir::CoreCallOp::SimdEq { ty },
                "simd_ne" => ir::CoreCallOp::SimdNe { ty },
                "simd_lt" => ir::CoreCallOp::SimdLt { ty },
                "simd_le" => ir::CoreCallOp::SimdLe { ty },
                "simd_gt" => ir::CoreCallOp::SimdGt { ty },
                "simd_ge" => ir::CoreCallOp::SimdGe { ty },
                _ => return Err(format!("unsupported core call `{path}`")),
            })
        }
        "core::ptr::const_ptr::<impl *const T>::cast" => {
            Ok(ir::CoreCallOp::PtrCast { mutability: ir::Mutability::Shared })
        }
        "core::ptr::mut_ptr::<impl *mut T>::cast" => {
            Ok(ir::CoreCallOp::PtrCast { mutability: ir::Mutability::Mut })
        }
        // Both arguments have already been evaluated. Only usize has
        // an admitted contract here, so the false arm needs no drop.
        // "if self { Some(t) } else { None }"
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/bool.rs#L36-L38
        "core::bool::<impl bool>::then_some"
            if fn_args.len() == 1 && fn_args[0].as_type() == Some(tcx.types.usize) =>
        {
            Ok(ir::CoreCallOp::BoolThenSome)
        }
        "core::option::Option::<T>::is_some" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsSome {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::is_none" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsNone {
                inner: ty(tcx, inner_ty)?,
            })
        }
        // "replace(dest, T::default())" uses "None" for the unique
        // Option Default impl. Authenticate the concrete payload too.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L849-L851
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2303-L2316
        "core::mem::take"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 1
                && let ir::Ty::Option { elem } = ty(tcx, fn_args.type_at(0))?
                && elem.is_byte_vec() =>
        {
            Ok(ir::CoreCallOp::OptionTake { inner: *elem })
        }
        "core::option::Option::<T>::take" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionTake {
                inner: ty(tcx, inner_ty)?,
            })
        }
        // `?`: `Try::branch` and `FromResidual::from_residual` on `Result` and
        // `Option`, resolved to their `core` impls, whose generic arguments
        // are the impls' (`[T, E]` for `impl<T, E> Try for Result<T, E>`;
        // `[T, E, F]` with `F: From<E>` for the impl of
        // `FromResidual<Result<Infallible, E>>` on `Result<T, F>`; and `[T]`
        // for the `Option<T>` impls).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L2167-L2198
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2769-L2798
        "<core::result::Result<T, E> as core::ops::try_trait::Try>::branch" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            Ok(ir::CoreCallOp::TryBranchResult {
                ok: ty(tcx, arg(0)?)?,
                err: ty(tcx, arg(1)?)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::Try>::branch" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::TryBranchOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            let (ok_raw, err_raw, out_err_raw) = (arg(0)?, arg(1)?, arg(2)?);
            // `Err(From::from(e))` is modeled only for the identity `From`
            // (`impl<T> From<T> for T`), when both error types are the same.
            if err_raw != out_err_raw {
                return Err(format!(
                    "`?` converting `{err_raw:?}` into `{out_err_raw:?}` with `From` is unsupported"
                ));
            }
            Ok(ir::CoreCallOp::FromResidualResult {
                ok: ty(tcx, ok_raw)?,
                err: ty(tcx, err_raw)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::FromResidual<core::option::Option<core::convert::Infallible>>>::from_residual" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::FromResidualOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::num::nonzero::NonZero::<T>::get" | "core::num::NonZero::<T>::get" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroGet(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new" | "core::num::NonZero::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNew(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new_unchecked"
        | "core::num::NonZero::<T>::new_unchecked" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNewUnchecked(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        // "Some(ref x) => Some(x)", "Some(ref mut x) => Some(x)",
        // "None => expect_failed(msg)", and "None => default".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L741-L768
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L965-L970
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1035-L1043
        // For usize, "!(self.start < self.end)" needs no callback.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L151-L157
        "core::ops::range::Range::<Idx>::is_empty"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 1
                && fn_args[0].as_type() == Some(tcx.types.usize) =>
        {
            Ok(ir::CoreCallOp::RangeIsEmpty)
        }
        // "x @ Some(_) => x," and "None => optb,". Both arguments
        // contain at most a shared borrow, so neither needs drop glue.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1618-L1626
        "core::option::Option::<T>::or"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 1
                && fn_args[0].as_type().is_some_and(|x| {
                    matches!(*x.kind(), ty::Ref(_, r, rustc_ast::Mutability::Not)
                        if ty(tcx, r).is_ok_and(|t| t.is_half_open_usize_range()))
                }) =>
        {
            Ok(ir::CoreCallOp::OptionOrRange)
        }
        "core::option::Option::<T>::as_ref"
        | "core::option::Option::<T>::as_mut"
        | "core::option::Option::<T>::expect"
            if fn_args.len() == 1
                && (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                    || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                        && (path.ends_with("::expect")
                            || fn_args[0].as_type().is_some_and(|t| {
                                ty(tcx, t).is_ok_and(|t| {
                                    (path.ends_with("::as_ref")
                                        && (t.is_half_open_usize_range() || t.is_lease_record()))
                                        || t.is_leaf_cursor()
                                        || t.is_path_position()
                                        || (path.ends_with("::as_ref") && t.is_leaf_run())
                                })
                            })))) =>
        {
            let t = fn_args[0].as_type().ok_or_else(|| format!("missing type in {path}"))?;
            let inner = ty(tcx, t)?;
            if path.ends_with("::expect") {
                Ok(ir::CoreCallOp::OptionExpect { inner })
            } else {
                let mutability = if path.ends_with("::as_ref") {
                    ir::Mutability::Shared
                } else {
                    ir::Mutability::Mut
                };
                Ok(ir::CoreCallOp::OptionBorrow { mutability, inner })
            }
        }
        "core::option::Option::<T>::unwrap_or"
            if matches!(fn_args.as_slice(), [t] if t.as_type().is_some_and(|t|
                matches!(*t.kind(), ty::Ref(_, inner, rustc_ast::Mutability::Not) if
                    current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                    || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                        && ty(tcx, inner).is_ok_and(|t| t.is_lease_record()))))) =>
        {
            Ok(ir::CoreCallOp::OptionFallback { use_default: false })
        }
        "core::option::Option::<T>::unwrap" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionUnwrap {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::ptr::const_ptr::<impl *const T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Shared,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Mut,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::const_ptr::<impl *const T>::offset"
        | "core::ptr::mut_ptr::<impl *mut T>::offset"
        | "core::ptr::const_ptr::<impl *const T>::sub"
        | "core::ptr::mut_ptr::<impl *mut T>::sub"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_sub" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            let pointee = ty(tcx, pt)?;
            verify_v2_layout_matches(tcx, typing_env, &path, pt, &pointee, "pointee")?;
            let method = path.rsplit("::").next().unwrap_or("");
            match method {
                "offset" => Ok(ir::CoreCallOp::PtrOffset { mutability, pointee }),
                "sub" => Ok(ir::CoreCallOp::PtrSub { mutability, pointee }),
                "wrapping_offset" => {
                    Ok(ir::CoreCallOp::PtrWrappingOffset { mutability, pointee })
                }
                "wrapping_add" => Ok(ir::CoreCallOp::PtrWrappingAdd { mutability, pointee }),
                "wrapping_sub" => Ok(ir::CoreCallOp::PtrWrappingSub { mutability, pointee }),
                _ => unreachable!("matched exact ptr element-arithmetic paths"),
            }
        }
        "core::ptr::const_ptr::<impl *const T>::byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_add"
        | "core::ptr::const_ptr::<impl *const T>::byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_sub"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_sub" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            let pointee = ty(tcx, pt)?;
            let method = path.rsplit("::").next().unwrap_or("");
            match method {
                "byte_offset" => Ok(ir::CoreCallOp::PtrByteOffset { mutability, pointee }),
                "byte_add" => Ok(ir::CoreCallOp::PtrByteAdd { mutability, pointee }),
                "byte_sub" => Ok(ir::CoreCallOp::PtrByteSub { mutability, pointee }),
                "wrapping_byte_offset" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteOffset { mutability, pointee })
                }
                "wrapping_byte_add" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteAdd { mutability, pointee })
                }
                "wrapping_byte_sub" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteSub { mutability, pointee })
                }
                _ => unreachable!("matched exact ptr byte-arithmetic paths"),
            }
        }
        "core::ptr::const_ptr::<impl *const T>::is_null"
        | "core::ptr::mut_ptr::<impl *mut T>::is_null" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsNull {
                mutability,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::null" | "core::ptr::null_mut" => {
            let mutability = if path == "core::ptr::null_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let Some(pt) = fn_args.first().and_then(|a| a.as_type()).filter(|_| fn_args.len() == 1)
            else {
                return Err(format!("unexpected type arguments in {path}"));
            };
            let pointee = ty_in(tcx, pt, &mut Vec::new())?;
            if !pointee.is_sized() || !pointee.is_supported_v2_pointee() {
                return Err(format!("unsupported {path} pointee type {pointee:?}"));
            }
            Ok(ir::CoreCallOp::PtrNull { mutability, pointee })
        }
        "core::ptr::slice_from_raw_parts" | "core::ptr::slice_from_raw_parts_mut" => {
            let mutability = if path == "core::ptr::slice_from_raw_parts_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let Some(elem_raw) =
                fn_args.first().and_then(|a| a.as_type()).filter(|_| fn_args.len() == 1)
            else {
                return Err(format!("unexpected type arguments in {path}"));
            };
            let elem = ty_in(tcx, elem_raw, &mut Vec::new())?;
            if !elem.is_sized_no_ref() {
                return Err(format!("unsupported {path} slice element type {elem:?}"));
            }
            Ok(ir::CoreCallOp::PtrSliceFromRawParts { mutability, elem })
        }
        "core::ptr::const_ptr::<impl *const T>::is_aligned"
        | "core::ptr::mut_ptr::<impl *mut T>::is_aligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsAligned {
                mutability,
                pointee: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::read_unaligned"
        | "core::ptr::const_ptr::<impl *const T>::read_unaligned"
        | "core::ptr::mut_ptr::<impl *mut T>::read_unaligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrReadUnaligned {
                mutability,
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::write_unaligned" | "core::ptr::mut_ptr::<impl *mut T>::write_unaligned" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrWriteUnaligned {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::copy_nonoverlapping"
        | "core::ptr::const_ptr::<impl *const T>::copy_to_nonoverlapping"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to_nonoverlapping" => {
            let src_mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyNonoverlapping {
                src_mutability,
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::copy_from_nonoverlapping" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyFromNonoverlapping {
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::read"
        | "core::ptr::const_ptr::<impl *const T>::read"
        | "core::ptr::mut_ptr::<impl *mut T>::read" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrRead {
                mutability,
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::write" | "core::ptr::mut_ptr::<impl *mut T>::write" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrWrite {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::copy"
        | "core::ptr::const_ptr::<impl *const T>::copy_to"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to" => {
            let src_mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopy {
                src_mutability,
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::copy_from" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyFrom {
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::swap" | "core::ptr::mut_ptr::<impl *mut T>::swap" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrSwap {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::cmp::PartialEq::eq" => {
            if fn_args.len() != 2 {
                return Err(format!(
                    "unexpected type argument count {} in {path}",
                    fn_args.len()
                ));
            }
            let self_raw = fn_args[0]
                .as_type()
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args[1]
                .as_type()
                .ok_or_else(|| format!("missing Rhs type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            match (self_ty, rhs_ty) {
                (
                    ir::Ty::Array { elem: e1, len: n1 },
                    ir::Ty::Array { elem: e2, len: n2 },
                ) if e1 == e2 && n1 == n2 && e1.is_array_eq_elem_supported() => {
                    Ok(ir::CoreCallOp::ArrayEq {
                        elem: *e1,
                        len: n1,
                    })
                }
                (s, r) => Err(format!(
                    "unsupported PartialEq::eq types ({s:?}, {r:?})"
                )),
            }
        }
        "alloc::vec::Vec::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecNew {
                elem: ty(tcx, elem_ty)?,
            })
        }
        // "Included(&self.start)" and "Excluded(&self.end)".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L1105-L1112
        "<core::ops::range::Range<T> as core::ops::range::RangeBounds<T>>::start_bound"
        | "<core::ops::range::Range<T> as core::ops::range::RangeBounds<T>>::end_bound"
        // Both RangeFull methods return "Unbounded".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L1048-L1055
        | "<core::ops::range::RangeFull as core::ops::range::RangeBounds<T>>::start_bound"
        | "<core::ops::range::RangeFull as core::ops::range::RangeBounds<T>>::end_bound"
        // The reflexive implementation returns "self" without a conversion.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/borrow.rs#L212-L217
        | "<T as core::borrow::Borrow<T>>::borrow"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2 =>
        {
            let instance = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
                .map_err(|e| format!("resolving {path}: {e:?}"))?
                .ok_or_else(|| format!("unresolved {path}"))?;
            if !matches!(instance.def, ty::InstanceKind::Item(id) if id == def_id)
                || instance.args != fn_args || !tcx.is_mir_available(def_id)
            {
                return Err(format!("unexpected sysroot instance for {path}"));
            }
            let mut types = fn_args.types();
            let key = types.next().ok_or("missing key type")?;
            if types.next().is_some() || !(key == tcx.types.u64 || ty(tcx, key)?.is_shared_bytes()) {
                return Err(format!("unsupported {path} instance {fn_args:?}"));
            }
            Ok(if path.ends_with("::borrow") {
                ir::CoreCallOp::BorrowKey
            } else if path.starts_with("<core::ops::range::Range<T>") {
                ir::CoreCallOp::RangeKeyBound { end: path.ends_with("::end_bound") }
            } else {
                ir::CoreCallOp::RangeFullBound
            })
        }
        // "Included(ref x) => Included(x)," and "Excluded(ref x) =>
        // Excluded(x)," borrow the payload in place. The third arm is
        // "Unbounded => Unbounded,". See library/core/src/ops/range.rs:
        // 709-715, rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        "core::ops::range::Bound::<T>::as_ref"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2 =>
        {
            let Some(inner) = fn_args.types().next() else {
                return Err(format!("missing Bound payload in {path}"));
            };
            if !ty(tcx, inner)?.is_bound_input() {
                return Err(format!("unsupported Bound::as_ref input {inner:?}"));
            }
            Ok(ir::CoreCallOp::BoundAsRef)
        }
        // Both From impls construct a variant directly: "Cow::Borrowed(s)"
        // and "Cow::Owned(v)". Their only type parameter is T.
        // library/alloc/src/vec/cow.rs:5-15,31-41, rust-lang/rust
        // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        "alloc::vec::cow::<impl core::convert::From<&'a [T]> for alloc::borrow::Cow<'a, [T]>>::from"
        | "alloc::vec::cow::<impl core::convert::From<alloc::vec::Vec<T>> for alloc::borrow::Cow<'a, [T]>>::from"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.types().eq([tcx.types.u8]) =>
        {
            Ok(if path.contains("From<&") {
                ir::CoreCallOp::CowFromSlice
            } else {
                ir::CoreCallOp::CowFromVec
            })
        }
        // The blanket Into calls "U::from(self)" (library/core/src/convert/
        // mod.rs:767-780, same pin). Require the sysroot Cow<[u8]> itself,
        // never a user enum with similar fields, and the exact input of
        // one of the above From impls. Vec lowering checks Global.
        "<T as core::convert::Into<U>>::into"
            if matches!(fn_args.types().nth(1).map(|t| *t.kind()),
                Some(ty::Adt(adt, args)) if is_byte_cow_adt(tcx, adt, args)) =>
        {
            let src = ty(tcx, fn_args.type_at(0))?;
            match src {
                // The reflexive From<T> for T returns "t". Match the
                // actual source and destination, not just the layouts.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L767-L790
                t if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                    && fn_args.type_at(0) == fn_args.type_at(1)
                    && t.is_byte_cow() =>
                {
                    Ok(ir::CoreCallOp::CowIdentity)
                }
                t if t.is_shared_bytes() => Ok(ir::CoreCallOp::CowFromSlice),
                // "Cow::Borrowed(v.as_slice())" for a shared Vec.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/cow.rs#L44-L54
                ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
                    if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                        && pointee.is_byte_vec() =>
                {
                    Ok(ir::CoreCallOp::CowFromSlice)
                }
                ir::Ty::Vec { elem } if elem.is_byte() => Ok(ir::CoreCallOp::CowFromVec),
                _ => Err(format!("unsupported byte Cow conversion from {src:?}")),
            }
        }
        // "Borrowed(borrowed) => borrowed.to_owned()," and
        // "Owned(owned) => owned," (library/alloc/src/borrow.rs:331-336,
        // rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1).
        "alloc::borrow::Cow::<'_, B>::into_owned"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.types().next(), Some(b)
                    if matches!(*b.kind(), ty::Slice(e) if e == tcx.types.u8)) =>
        {
            Ok(ir::CoreCallOp::CowIntoOwned)
        }
        // The resolved impl must come from alloc and be instantiated
        // for [u8]. The signature check also matches the concrete
        // Borrowed(&[u8]) and Owned(Vec<u8>) variant layouts.
        // Clone uses "Owned(b.to_owned())" only for the owned case.
        // Deref returns the borrowed slice or "owned.borrow()", and
        // AsRef returns "self" through that dereference.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/borrow.rs#L196-L205
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/borrow.rs#L343-L354
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/borrow.rs#L459-L466
        "<alloc::borrow::Cow<'_, B> as core::clone::Clone>::clone"
        | "<alloc::borrow::Cow<'_, B> as core::ops::deref::Deref>::deref"
        | "<alloc::borrow::Cow<'_, T> as core::convert::AsRef<T>>::as_ref"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.types().next(), Some(b)
                    if matches!(*b.kind(), ty::Slice(e) if e == tcx.types.u8)) =>
        {
            if path.ends_with("::clone") {
                Ok(ir::CoreCallOp::CowClone)
            } else {
                Ok(ir::CoreCallOp::CowAsBytes)
            }
        }
        "alloc::vec::Vec::<T>::with_capacity" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecWithCapacity {
                elem: crate::extract::types::vec_element(tcx, elem_ty, ty(tcx, elem_ty)?)?,
            })
        }
        // For the checked range-pair ring, iterate both segments in
        // order via "Iter::new(a.iter(), b.iter())". Read "self.len"
        // and check "self.len.checked_add(additional)" before growth.
        // Prepending delegates to "let _ = self.push_front_mut(value);".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L1109-L1116
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L1571-L1574
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L1705-L1707
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L2234-L2236
        "alloc::collections::vec_deque::VecDeque::<T, A>::iter"
        | "alloc::collections::vec_deque::VecDeque::<T, A>::len"
        | "alloc::collections::vec_deque::VecDeque::<T, A>::reserve"
        | "alloc::collections::vec_deque::VecDeque::<T, A>::push_front"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2 =>
        {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            if !ty(tcx, fn_args.type_at(0))?.is_range_pair() {
                return Err(format!("unsupported element in {path}"));
            }
            if path.ends_with("::iter") {
                Ok(ir::CoreCallOp::SliceIter)
            } else if path.ends_with("::len") {
                Ok(ir::CoreCallOp::DequeLen)
            } else if path.ends_with("::reserve") {
                Ok(ir::CoreCallOp::DequeReserve)
            } else {
                Ok(ir::CoreCallOp::DequePushFront)
            }
        }
        // The only new element type here is usize. It has no custom
        // comparison, validity niche, or destructor. Pinned definitions
        // at rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/:
        // alloc/src/vec/mod.rs:3085 "self.len() == 0", :3042 "self.len = 0;"
        // core/src/mem/mod.rs:850 "replace(dest, T::default())"
        // core/src/slice/mod.rs:156
        // "if let [first, ..] = self { Some(first) } else { None }"
        // core/src/slice/mod.rs:999 "revswap(front_half, back_half, half_len);"
        "alloc::vec::Vec::<T, A>::is_empty" | "alloc::vec::Vec::<T, A>::clear"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 2
                && (fn_args[0].as_type() == Some(tcx.types.usize)
                    || path.ends_with("::is_empty")
                        && ty(tcx, fn_args.type_at(0))?.is_path_element()) =>
        {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(if path.ends_with("::clear") {
                ir::CoreCallOp::VecClearWord
            } else {
                ir::CoreCallOp::VecIsEmpty
            })
        }
        "core::mem::take"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 1
                && ty(tcx, fn_args.type_at(0))?.is_word_vec() =>
        {
            Ok(ir::CoreCallOp::VecTakeWord)
        }
        // Profile v2 uses SliceOp::Reverse at the target word size.
        // The Tree Borrows path below interleaves eight-byte accesses.
        "core::slice::<impl [T]>::first" | "core::slice::<impl [T]>::reverse"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && (!path.ends_with("::reverse")
                    || ir::TargetLayout::current().pointer_bytes() == 8)
                && fn_args.len() == 1
                && fn_args[0].as_type() == Some(tcx.types.usize) =>
        {
            Ok(if path.ends_with("::reverse") {
                ir::CoreCallOp::SliceReverseWord
            } else {
                ir::CoreCallOp::SliceFirstWord
            })
        }
        // The authenticated core Option<&usize> receiver fixes both
        // levels of comparison.
        // "self.partial_cmp(other).is_some_and(Ordering::is_gt)"
        // "PartialOrd::partial_cmp(*self, *other)"
        // "(Some(l), Some(r)) => l.partial_cmp(r),"
        // rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
        // library/core/src/cmp.rs:1446-1448,2137-2139; option.rs:2457-2466.
        "core::cmp::PartialOrd::gt"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 2
                && fn_args[0].as_type() == fn_args[1].as_type()
                && let ty::Adt(a, g) = *fn_args.type_at(0).kind()
                && super::is_core_option(tcx, a.did())
                && g.len() == 1
                && matches!(*g.type_at(0).kind(), ty::Ref(_, t, rustc_ast::Mutability::Not)
                    if t == tcx.types.usize)
                && ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
                    .is_ok_and(|i| i.is_some_and(|i| i.def_id() == def_id)) =>
        {
            Ok(ir::CoreCallOp::OptionGtWordRef)
        }
        "alloc::vec::Vec::<T, A>::len" | "alloc::vec::Vec::<T>::len" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecLen)
        }
        // Deref on a byte Vec returns its initialized prefix. The Option
        // method is "self.as_ref().map(Deref::deref)".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1387-L1392
        "core::option::Option::<T>::as_deref"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.as_slice(), [arg] if arg.as_type().is_some_and(|t|
                    ty(tcx, t).is_ok_and(|e| e.is_byte_vec()))) =>
        {
            Ok(ir::CoreCallOp::OptionVecAsDeref)
        }
        // "Some(x) => Some(x.clone())," calls the byte Vec implementation,
        // "<[T]>::to_vec_in(&**self, alloc)". No user Clone implementation.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2277-L2282
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3812-L3816
        "<core::option::Option<T> as core::clone::Clone>::clone"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
                && matches!(fn_args.as_slice(), [arg] if arg.as_type().is_some_and(|t|
                    ty(tcx, t).is_ok_and(|e| e.is_byte_vec()))) =>
        {
            Ok(ir::CoreCallOp::OptionCloneVec)
        }
        // `library/alloc/src/vec/mod.rs:1972-1976,2056-2060`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
        //
        // > "pub const fn as_ptr(&self) -> *const T {"
        // > "pub const fn as_mut_ptr(&mut self) -> *mut T {"
        "alloc::vec::Vec::<T, A>::as_ptr" | "alloc::vec::Vec::<T, A>::as_mut_ptr" => {
            if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 {
                return Err(format!(
                    "`{path}` requires experimental Profile v3 Tree Borrows \
                     (--experimental-tree-borrows)"
                ));
            }
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecAsPtr {
                mutability: if path.ends_with("::as_mut_ptr") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                },
                elem: ty(tcx, elem_ty)?,
            })
        }
        "alloc::vec::Vec::<T, A>::push" | "alloc::vec::Vec::<T>::push" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            // A path element moves a page owner into the buffer. Distinguish
            // that operation before the interpreter consumes the operands.
            let path_element = fn_args
                .types()
                .next()
                .is_some_and(|t| ty(tcx, t).is_ok_and(|elem| elem.is_path_element()));
            Ok(if path_element { ir::CoreCallOp::VecPushPath } else { ir::CoreCallOp::VecPush })
        }
        "alloc::vec::Vec::<T, A>::resize" | "alloc::vec::Vec::<T>::resize" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecResize)
        }
        "alloc::vec::Vec::<T, A>::extend_from_slice"
        | "alloc::vec::Vec::<T>::extend_from_slice" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecExtendFromSlice)
        }
        "alloc::vec::Vec::<T, A>::reserve" | "alloc::vec::Vec::<T>::reserve" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecReserve)
        }
        "alloc::vec::Vec::<T, A>::drain"
            if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2 =>
        {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::Iterator { op: ir::IteratorOp::VecDrain })
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::Index<I>>::index"
        | "<alloc::vec::Vec<T, A> as core::ops::Index<I>>::index" => {
            // Index<RangeFull> delegates to "Index::index(&**self, index)".
            // RangeFull::index returns "slice". Match just the byte Vec
            // with Global. Keep partial ranges out of the element path.
            // library/alloc/src/vec/mod.rs:3866-3873 and
            // library/core/src/slice/index.rs:631-658, rust-lang/rust
            // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.types().next() == Some(tcx.types.u8)
                && matches!(fn_args.types().nth(1).map(|t| *t.kind()),
                    Some(ty::Adt(adt, args))
                        if args.is_empty()
                            && matches!(crate::mir_shared::core_range(tcx, adt.did()),
                                Some(crate::mir_shared::CoreRange::Full)))
            {
                check_alloc_global_arg(tcx, fn_args, 2, &path)?;
                return Ok(ir::CoreCallOp::VecIndexFull);
            }
            // A pair carries two borrowed byte buffers. Indexing
            // its vector checks both loans for every element. The
            // general VecOp covers ordinary ranges in Profile v2.
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && let Some(ty::Adt(adt, args)) = fn_args.types().nth(1).map(|t| *t.kind())
                && args.len() == 1
                && args.types().next() == Some(tcx.types.usize)
                && let Some(range) = crate::mir_shared::core_range(tcx, adt.did())
                && let Some(raw) = fn_args.types().next()
            {
                use crate::mir_shared::CoreRange;
                let bytes = current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                    && raw == tcx.types.u8
                    && matches!(range, CoreRange::Range);
                let pairs = matches!(range, CoreRange::Range | CoreRange::From | CoreRange::To)
                    && matches!(raw.kind(), ty::Tuple(_))
                    && ty(tcx, raw)
                        .and_then(|elem| super::super::types::vec_element(tcx, raw, elem))
                        .is_ok_and(|elem| elem.is_byte_pair());
                if bytes || pairs {
                    check_alloc_global_arg(tcx, fn_args, 2, &path)?;
                    return Ok(ir::CoreCallOp::VecIndexRange);
                }
            }
            if let Some(op) = vec_index_range_op(tcx, &path, fn_args, ir::Mutability::Shared)? {
                return Ok(op);
            }
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndex)
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::IndexMut<I>>::index_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::IndexMut<I>>::index_mut" => {
            if let Some(op) = vec_index_range_op(tcx, &path, fn_args, ir::Mutability::Mut)? {
                return Ok(op);
            }
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndexMut)
        }
        // The u8 and usize TrivialClone specializations allocate len
        // elements and calls
        // "s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);"
        // before "v.set_len(len);". No user clone runs.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L372-L461
        "alloc::slice::<impl [T]>::to_vec"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
                && matches!(fn_args.as_slice(), [t] if t.as_type() == Some(tcx.types.u8)
                    || t.as_type() == Some(tcx.types.usize)) =>
        {
            Ok(if fn_args.type_at(0) == tcx.types.u8 {
                ir::CoreCallOp::SliceToVecBytes
            } else {
                ir::CoreCallOp::SliceToVecUsize
            })
        }
        // The authenticated alloc implementation increments strong
        // before the overflow abort. The concrete operation requires
        // byte_arc_wrapper_clone. An explicit snapshot contract instead
        // emits an external call accounting for the increment.
        // "let old_size = self.inner().strong.fetch_add(1, Relaxed);"
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/sync.rs#L2401-L2436
        "<alloc::sync::Arc<T, A> as core::clone::Clone>::clone"
            if (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                || crate::extract::has_snapshot_contract())
                && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
                && matches!(fn_args.as_slice(), [b, a]
                    if matches!(b.as_type(), Some(t) if matches!(*t.kind(), ty::Slice(e)
                        if e == tcx.types.u8))
                    && a.as_type().is_some_and(|t| is_global_allocator(tcx, t))) =>
        {
            Ok(ir::CoreCallOp::ArcCloneBytes)
        }
        // Deref returns "&self.inner().data" and AsRef uses "&**self".
        // arc_ty also checks the receiver and ArcInner layouts.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/sync.rs#L2445-L2451
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/sync.rs#L4220-L4224
        "<alloc::sync::Arc<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::sync::Arc<T, A> as core::ops::Deref>::deref"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(fn_args.as_slice(), [t, a]
                    if t.as_type().and_then(|x| super::super::types::service_token(tcx, x)).is_some()
                        && a.as_type().is_some_and(|t| is_global_allocator(tcx, t))) =>
        {
            Ok(ir::CoreCallOp::ArcServiceRef)
        }
        "<alloc::sync::Arc<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::sync::Arc<T, A> as core::ops::Deref>::deref"
        | "<alloc::sync::Arc<T, A> as core::convert::AsRef<T>>::as_ref"
            if (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                || crate::extract::has_snapshot_contract())
                && matches!(fn_args.as_slice(), [b, a]
                    if matches!(b.as_type(), Some(t) if matches!(*t.kind(), ty::Slice(e)
                        if e == tcx.types.u8))
                    && a.as_type().is_some_and(|t| is_global_allocator(tcx, t))) =>
        {
            Ok(ir::CoreCallOp::ArcAsBytes)
        }
        // The byte Vec dereference calls "self.as_slice()".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L1854-L1863
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3792-L3796
        "alloc::vec::Vec::<T, A>::as_slice"
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && fn_args.len() == 2
                && fn_args[0].as_type() == Some(tcx.types.u8) =>
        {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDeref)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDeref)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDerefMut)
        }
        "<alloc::boxed::Box<[T], A> as core::convert::From<alloc::vec::Vec<T, A>>>::from"
        | concat!(
            "alloc::vec::<impl core::convert::From<alloc::vec::Vec<T, A>> ",
            "for alloc::boxed::Box<[T], A>>::from"
        ) => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxFromVec)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::boxed::Box<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDeref)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::boxed::Box<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDerefMut)
        }
        "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::deref::Deref>::deref"
        | "<core::mem::ManuallyDrop<T> as core::ops::deref::Deref>::deref"
        | "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::Deref>::deref"
        | "<core::mem::ManuallyDrop<T> as core::ops::Deref>::deref" => {
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing ManuallyDrop inner type in {path}"))?;
            let inner_raw = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
                .map_err(|_| format!("unnormalizable ManuallyDrop Deref inner type {inner_raw:?}"))?;
            let inner_ty = ty_nested(tcx, inner_raw)?;
            if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
                return Err(format!("unsupported {path} inner type {inner_ty:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner_ty, "inner")?;
            Ok(ir::CoreCallOp::ManuallyDropDeref {
                mutability: ir::Mutability::Shared,
                ty: inner_ty,
            })
        }
        "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::deref::DerefMut>::deref_mut"
        | "<core::mem::ManuallyDrop<T> as core::ops::deref::DerefMut>::deref_mut"
        | "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::DerefMut>::deref_mut"
        | "<core::mem::ManuallyDrop<T> as core::ops::DerefMut>::deref_mut" => {
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing ManuallyDrop inner type in {path}"))?;
            let inner_raw = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
                .map_err(|_| {
                    format!("unnormalizable ManuallyDrop DerefMut inner type {inner_raw:?}")
                })?;
            let inner_ty = ty_nested(tcx, inner_raw)?;
            if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
                return Err(format!("unsupported {path} inner type {inner_ty:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner_ty, "inner")?;
            Ok(ir::CoreCallOp::ManuallyDropDeref {
                mutability: ir::Mutability::Mut,
                ty: inner_ty,
            })
        }
        "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::BoxClone)
        }
        "alloc::boxed::Box::<T>::new" => {
            let pt_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Box pointee type in {path}"))?;
            Ok(ir::CoreCallOp::BoxNew {
                pointee: ty(tcx, pt_ty)?,
            })
        }
        // `ne` with `Self == Rhs` on the structural primitive/array
        // fragment executes core's `!self.eq(other)` over that fragment.
        "core::cmp::PartialEq::ne" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args.get(1).and_then(|a| a.as_type()).unwrap_or(self_raw);
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            if self_ty == rhs_ty && self_ty.is_array_eq_elem_supported() {
                Ok(ir::CoreCallOp::PartialEqNe { ty: self_ty })
            } else {
                Err(format!("unsupported PartialEq::ne types ({self_ty:?}, {rhs_ty:?})"))
            }
        }
        "core::clone::impls::<impl core::clone::Clone for bool>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Bool })
        }
        "core::clone::impls::<impl core::clone::Clone for char>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Char })
        }
        "core::clone::impls::<impl core::clone::Clone for i8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for isize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for usize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            })
        }
        "core::clone::Clone::clone" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            if matches!(self_ty, ir::Ty::Bool | ir::Ty::Char | ir::Ty::Int(_)) {
                Ok(ir::CoreCallOp::ScalarClone { ty: self_ty })
            } else {
                Err(format!("unsupported core::clone::Clone::clone type {self_ty:?}"))
            }
        }
        "core::cell::UnsafeCell::<T>::new"
        | "core::cell::UnsafeCell::<T>::get"
        | "core::cell::UnsafeCell::<T>::raw_get"
        | "core::cell::UnsafeCell::<T>::get_mut"
        | "core::cell::UnsafeCell::<T>::into_inner" => {
            if !matches!(
                current_aliasing_mode(),
                ir::AliasingMode::TreeBorrowsV3 | ir::AliasingMode::ConcurrentV2
            ) {
                return Err(format!(
                    "`{path}` requires `--concurrent` or `--experimental-tree-borrows`"
                ));
            }
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing inner type argument in {path}"))?;
            let inner = ty(tcx, inner_raw)?;
            if !inner.is_sized() {
                return Err(format!("unsized inner type in `{path}` is unsupported: {inner_raw:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
            match path.as_str() {
                "core::cell::UnsafeCell::<T>::new" => Ok(ir::CoreCallOp::UnsafeCellNew { inner }),
                "core::cell::UnsafeCell::<T>::get" => Ok(ir::CoreCallOp::UnsafeCellGet { inner }),
                "core::cell::UnsafeCell::<T>::raw_get" => {
                    Ok(ir::CoreCallOp::UnsafeCellRawGet { inner })
                }
                "core::cell::UnsafeCell::<T>::get_mut" => {
                    Ok(ir::CoreCallOp::UnsafeCellGetMut { inner })
                }
                "core::cell::UnsafeCell::<T>::into_inner" => {
                    Ok(ir::CoreCallOp::UnsafeCellIntoInner { inner })
                }
                _ => unreachable!(),
            }
        }
        "core::cell::Cell::<T>::new"
        | "core::cell::Cell::<T>::as_ptr"
        | "core::cell::Cell::<T>::get"
        | "core::cell::Cell::<T>::set"
        | "core::cell::Cell::<T>::replace"
        | "core::cell::Cell::<T>::get_mut"
        | "core::cell::Cell::<T>::into_inner" => {
            if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 {
                return Err(format!(
                    "`{path}` requires experimental Profile v3 Tree Borrows \
                     (--experimental-tree-borrows)"
                ));
            }
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing inner type argument in {path}"))?;
            let inner = ty(tcx, inner_raw)?;
            if !inner.is_sized() {
                return Err(format!("unsized inner type in `{path}` is unsupported: {inner_raw:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
            match path.as_str() {
                "core::cell::Cell::<T>::new" => Ok(ir::CoreCallOp::CellNew { inner }),
                "core::cell::Cell::<T>::as_ptr" => Ok(ir::CoreCallOp::CellAsPtr { inner }),
                "core::cell::Cell::<T>::get_mut" => Ok(ir::CoreCallOp::CellGetMut { inner }),
                "core::cell::Cell::<T>::into_inner" => Ok(ir::CoreCallOp::CellIntoInner { inner }),
                "core::cell::Cell::<T>::get" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellGet { inner })
                }
                "core::cell::Cell::<T>::set" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellSet { inner })
                }
                "core::cell::Cell::<T>::replace" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellReplace { inner })
                }
                _ => unreachable!(),
            }
        }
        _ => Err(format!("unsupported core/alloc call `{path}`")),
    }
}

/// `<Vec<T, A> as Index<I>>` is generic over every `I: SliceIndex<[T]>`
/// (`impl<T, I: SliceIndex<[T]>, A: Allocator> Index<I> for Vec<T, A>`), but
/// element projection requires `I = usize`. Only authenticated shared
/// slice projections above bypass this check.
pub(in crate::extract) fn check_vec_index_usize_arg(
    fn_args: ty::GenericArgsRef<'_>,
    path: &str,
) -> Result<()> {
    match fn_args.get(1).and_then(|a| a.as_type()).map(|t| t.kind()) {
        Some(ty::Uint(ty::UintTy::Usize)) => Ok(()),
        _ => Err(format!("non-`usize` index type in `{path}` is unsupported")),
    }
}

/// `Vec::extend_from_slice`, `Vec::resize`, and `Box::clone` are modeled as
/// bitwise copies of the element (`CoreCallOp::VecExtendFromSlice`,
/// `VecResize`, and `BoxClone`), but they call `T::clone` unless `T` is
/// `TrivialClone`. Only then does the library copy bytes, and only then is
/// `T::clone` guaranteed to equal a copy. `resize` clones `n - 1` times
/// (`ptr::write(ptr, value.clone())`), while `extend_from_slice` (through
/// `append_elements`) and `Box::clone` (through `ConvertVec` and `CopySpec`)
/// copy bytes only in their `TrivialClone` specializations. `TrivialClone` is
/// unsafe and documented as: "`Clone::clone` must be equivalent to copying
/// the value, otherwise calling functions such as `slice::clone_from_slice`
/// can have undefined behaviour." It is "automatically implemented when using
/// `#[derive(Clone, Copy)]`" and by every primitive the element fragment
/// admits, so a hand-written `Clone` (which may, say, return a different enum
/// variant) is refused here. The trait is resolved as the `trivial_clone`
/// lang item, never by path.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone.rs#L253-L283
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/spec_extend.rs#L40-L58
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3655-L3670
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L408-L460
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone/uninit.rs#L12-L82
pub(in crate::extract) fn check_trivial_clone_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    path: &str,
) -> Result<()> {
    let elem = fn_args
        .first()
        .and_then(|a| a.as_type())
        .ok_or_else(|| format!("missing element type in `{path}`"))?;
    let Some(trivial_clone) = tcx.lang_items().get(rustc_hir::LangItem::TrivialClone) else {
        return Err(format!("missing `TrivialClone` lang item for `{path}`"));
    };
    if !implements_trivial_clone(tcx, trivial_clone, elem) {
        return Err(format!(
            "`{path}` on element type {elem:?}, which is not `TrivialClone`, \
             is unsupported"
        ));
    }
    Ok(())
}

/// Whether `elem` implements `TrivialClone`, the lang item `trivial_clone`
/// ([`check_trivial_clone_arg`]).
pub(in crate::extract) fn implements_trivial_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    trivial_clone: DefId,
    elem: ty::Ty<'tcx>,
) -> bool {
    use rustc_trait_selection::infer::{InferCtxtExt as _, TyCtxtInferExt as _};
    let (infcx, param_env) =
        tcx.infer_ctxt().build_with_typing_env(TypingEnv::fully_monomorphized());
    infcx
        .type_implements_trait(trivial_clone, [elem], param_env)
        .must_apply_modulo_regions()
}

pub(in crate::extract) fn check_alloc_global_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    alloc_idx: usize,
    path: &str,
) -> Result<()> {
    if let Some(alloc_ty) = fn_args.get(alloc_idx).and_then(|a| a.as_type())
        && !is_global_allocator(tcx, alloc_ty)
    {
        return Err(format!("non-Global allocator in `{path}` is unsupported"));
    }
    Ok(())
}
