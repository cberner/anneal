// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compare the x86 intrinsics on bytes and masks with the CPU that runs the
//! test. It skips the ones that the CPU does not have.

use std::{
    arch::x86_64::*,
    mem::{transmute, transmute_copy},
};

use super::{
    x86_ops::{ZMM, affine, byte, bytes, mask, sized, u32_arg, x86},
    *,
};

/// The xorshift64* generator, so that a failure repeats.
struct Random(u64);

impl Random {
    fn word(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn byte(&mut self) -> u8 {
        (self.word() >> 56) as u8
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        std::array::from_fn(|_| self.byte())
    }
}

/// Define the function `$name` that runs an intrinsic on the bytes of vectors.
macro_rules! instruction {
    ($feature:literal, $name:ident = $f:ident $(::<$imm:ident>)?
        ($($arg:ident: $ty:ty as $vector:ty),*) -> $ret:ty as $ret_vector:ty) => {
        #[target_feature(enable = $feature)]
        fn $name $(<const $imm: i32>)? ($($arg: $ty),*) -> $ret {
            // SAFETY: a vector and an array of its size are plain bytes.
            unsafe {
                transmute::<$ret_vector, $ret>(
                    $f $(::<$imm>)? ($(transmute_copy::<$ty, $vector>(&$arg)),*)
                )
            }
        }
    };
}

type X = [u8; 16];
type Y = [u8; 32];
type Z = [u8; 64];
instruction!("sse2", set1_x = _mm_set1_epi8(a: u8 as i8) -> X as __m128i);
instruction!("avx", set1_y = _mm256_set1_epi8(a: u8 as i8) -> Y as __m256i);
instruction!("avx512f", set1_z = _mm512_set1_epi8(a: u8 as i8) -> Z as __m512i);
instruction!("ssse3", shuffle_x = _mm_shuffle_epi8(a: X as __m128i, b: X as __m128i) -> X as __m128i);
instruction!("avx2", shuffle_y = _mm256_shuffle_epi8(a: Y as __m256i, b: Y as __m256i) -> Y as __m256i);
instruction!("avx512bw", shuffle_z = _mm512_shuffle_epi8(a: Z as __m512i, b: Z as __m512i) -> Z as __m512i);
instruction!("avx2", andnot = _mm256_andnot_si256(a: Y as __m256i, b: Y as __m256i) -> Y as __m256i);
instruction!("avx2", cmpeq = _mm256_cmpeq_epi8(a: Y as __m256i, b: Y as __m256i) -> Y as __m256i);
instruction!("avx512f", broadcast = _mm512_broadcast_i32x4(a: X as __m128i) -> Z as __m512i);
instruction!("avx512bw", maskz_mov = _mm512_maskz_mov_epi8(k: u64 as u64, a: Z as __m512i) -> Z as __m512i);
instruction!("avx512f,gfni", gf2p8affine = _mm512_gf2p8affine_epi64_epi8::<IMM>(x: Z as __m512i, a: Z as __m512i) -> Z as __m512i);

#[target_feature(enable = "bmi1")]
fn bextr(a: u32, control: u32) -> u32 {
    _bextr2_u32(a, control)
}

#[test]
fn operations_agree_with_this_cpu() {
    let check = |op: Value, args: &[(Ty, Val)], (ret_ty, ret): (Ty, Val)| {
        assert_eq!(call(op.clone(), args, &ret_ty), Returned(ret), "{op} {args:?}");
    };
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    // SAFETY: the detector reported the features of each function.
    unsafe {
        for _ in 0..100 {
            let a = random.byte();
            let (x, y, z): ((X, X), (Y, Y), (Z, Z)) = (
                (random.bytes(), random.bytes()),
                (random.bytes(), random.bytes()),
                (random.bytes(), random.bytes()),
            );
            // About half of the bytes of `near` are those of `y.0`.
            let near: Y = y.0.map(|b| if random.byte() < 128 { b } else { random.byte() });
            let k = random.word();
            check(sized("set1_epi8", "m128i"), &[byte(a)], bytes(&set1_x(a)));
            if is_x86_feature_detected!("ssse3") {
                let want = shuffle_x(x.0, x.1);
                check(sized("shuffle_epi8", "m128i"), &[bytes(&x.0), bytes(&x.1)], bytes(&want));
            }
            if is_x86_feature_detected!("avx2") {
                let args = [bytes(&y.0), bytes(&y.1)];
                check(sized("set1_epi8", "m256i"), &[byte(a)], bytes(&set1_y(a)));
                check(sized("shuffle_epi8", "m256i"), &args, bytes(&shuffle_y(y.0, y.1)));
                check(x86("mm256_andnot_si256"), &args, bytes(&andnot(y.0, y.1)));
                let args = [bytes(&y.0), bytes(&near)];
                check(x86("mm256_cmpeq_epi8"), &args, bytes(&cmpeq(y.0, near)));
            }
            if is_x86_feature_detected!("avx512f") {
                check(sized("set1_epi8", "m512i"), &[byte(a)], bytes(&set1_z(a)));
                let want = bytes(&broadcast(x.0));
                check(x86("mm512_broadcast_i32x4"), &[bytes(&x.0)], want);
            }
            let args = [bytes(&z.0), bytes(&z.1)];
            if is_x86_feature_detected!("avx512bw") {
                check(sized("shuffle_epi8", "m512i"), &args, bytes(&shuffle_z(z.0, z.1)));
                let want = bytes(&maskz_mov(k, z.0));
                check(x86("mm512_maskz_mov_epi8"), &[mask(k), bytes(&z.0)], want);
            }
            if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("gfni") {
                macro_rules! immediates {
                    ($($imm:literal)*) => {
                        $(check(affine($imm), &args, bytes(&gf2p8affine::<$imm>(z.0, z.1)));)*
                    };
                }
                immediates!(0 1 2 4 8 16 32 64 128 255 0x63 0xc5);
            }
            if is_x86_feature_detected!("bmi1") {
                let (a, control) = (random.word() as u32, random.word() as u32);
                for control in [control, control & 0x1f1f, control & 0x3f3f] {
                    let want = u32_arg(bextr(a, control));
                    check(x86("bextr2_u32"), &[u32_arg(a), u32_arg(control)], want);
                }
            }
        }
    }
}

#[target_feature(enable = "avx512bw")]
unsafe fn load(k: u64, p: *const i8) -> Z {
    // SAFETY: the caller has checked the selected bytes.
    unsafe { transmute(_mm512_maskz_loadu_epi8(k, p)) }
}

#[target_feature(enable = "avx512bw")]
unsafe fn store(p: *mut i8, k: u64, a: Z) {
    // SAFETY: the caller has checked the selected bytes.
    unsafe { _mm512_mask_storeu_epi8(p, k, transmute::<Z, __m512i>(a)) }
}

#[test]
fn masked_accesses_agree_with_this_cpu() {
    if !is_x86_feature_detected!("avx512bw") {
        return;
    }
    let mut random = Random(0x0123_4567_89ab_cdef);
    for len in (1..=70).chain([40; 30]) {
        let memory: Vec<u8> = (0..len).map(|_| random.byte()).collect();
        // The mask selects some of the bytes from `offset` on.
        let offset = random.word() as usize % len;
        let selected = u64::MAX >> 64_usize.saturating_sub(len - offset);
        let (k, a): (u64, Z) = (random.word() & selected, random.bytes());

        // SAFETY: all selected bytes are in `memory`.
        let want = unsafe { load(k, memory.as_ptr().add(offset).cast()) };
        let p = |mutability| (raw(mutability, int(IntWidth::I8, true)), ptr(1, offset as u64));
        let args = [mask(k), p(SHARED)];
        let mem = [alloc(1, MUT, &memory)];
        let got = call_in(&mem, x86("mm512_maskz_loadu_epi8"), &args, &ZMM).0;
        assert_eq!(got, Returned(bytes(&want).1), "{len} {offset} {k:#x}");

        let mut want = memory.clone();
        // SAFETY: all selected bytes are in `want`.
        unsafe { store(want.as_mut_ptr().add(offset).cast(), k, a) };
        let args = [p(MUT), mask(k), bytes(&a)];
        let got = call_in(&mem, x86("mm512_mask_storeu_epi8"), &args, &Ty::Unit);
        assert_eq!(got, (Returned(Val::Unit), vec![alloc(1, MUT, &want)]), "{len} {offset} {k:#x}");
    }
}
