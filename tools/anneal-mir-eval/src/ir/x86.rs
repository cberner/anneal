// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 CPU features and intrinsics, matching `Trusted.MirAst.X86`.

use alloc::{string::String, vec::Vec};
use core::fmt;

use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error as _};

use super::{IntTy, IntWidth, SimdElemTy, Ty};

/// Every feature by its name in rustc, with the features that it implies
/// directly, in the order of `Trusted.MirAst.X86Feature`.
#[rustfmt::skip]
const FEATURES: [(&str, &[&str]); 81] = [
    ("adx", &[]),
    ("aes", &["sse2"]),
    ("amx-avx512", &["amx-tile"]),
    ("amx-bf16", &["amx-tile"]),
    ("amx-complex", &["amx-tile"]),
    ("amx-fp8", &["amx-tile"]),
    ("amx-fp16", &["amx-tile"]),
    ("amx-int8", &["amx-tile"]),
    ("amx-movrs", &["amx-tile"]),
    ("amx-tf32", &["amx-tile"]),
    ("amx-tile", &[]),
    ("apxf", &[]),
    ("avx", &["sse4.2"]),
    ("avx2", &["avx"]),
    (
        "avx10.1",
        &[
            "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f",
            "avx512fp16", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni",
            "avx512vpopcntdq",
        ],
    ),
    ("avx10.2", &["avx10.1", "avxvnni", "avxvnniint8", "avxvnniint16"]),
    ("avx512bf16", &["avx512bw"]),
    ("avx512bitalg", &["avx512bw"]),
    ("avx512bw", &["avx512f"]),
    ("avx512cd", &["avx512f"]),
    ("avx512dq", &["avx512f"]),
    ("avx512f", &["avx2", "fma", "f16c"]),
    ("avx512fp16", &["avx512bw"]),
    ("avx512ifma", &["avx512f"]),
    ("avx512vbmi", &["avx512bw"]),
    ("avx512vbmi2", &["avx512bw"]),
    ("avx512vl", &["avx512f"]),
    ("avx512vnni", &["avx512f"]),
    ("avx512vp2intersect", &["avx512f"]),
    ("avx512vpopcntdq", &["avx512f"]),
    ("avxifma", &["avx2"]),
    ("avxneconvert", &["avx2"]),
    ("avxvnni", &["avx2"]),
    ("avxvnniint8", &["avx2"]),
    ("avxvnniint16", &["avx2"]),
    ("bmi1", &[]),
    ("bmi2", &[]),
    ("clflushopt", &[]),
    ("cmpxchg16b", &[]),
    ("ermsb", &[]),
    ("f16c", &["avx"]),
    ("fma", &["avx"]),
    ("fma4", &["avx", "sse4a"]),
    ("fxsr", &[]),
    ("gfni", &["sse2"]),
    ("kl", &["sse2"]),
    ("lahfsahf", &[]),
    ("lzcnt", &[]),
    ("movbe", &[]),
    ("movrs", &[]),
    ("pclmulqdq", &["sse2"]),
    ("popcnt", &[]),
    ("prfchw", &[]),
    ("rdrand", &[]),
    ("rdseed", &[]),
    ("rtm", &[]),
    ("sha", &["sse2"]),
    ("sha512", &["avx2"]),
    ("sm3", &["avx"]),
    ("sm4", &["avx2"]),
    ("sse", &[]),
    ("sse2", &["sse"]),
    ("sse3", &["sse2"]),
    ("sse4.1", &["ssse3"]),
    ("sse4.2", &["sse4.1"]),
    ("sse4a", &["sse3"]),
    ("ssse3", &["sse3"]),
    ("tbm", &[]),
    ("vaes", &["avx2", "aes"]),
    ("vpclmulqdq", &["avx", "pclmulqdq"]),
    ("widekl", &["kl"]),
    ("x87", &[]),
    ("xop", &["fma4", "avx", "sse4a"]),
    ("xsave", &[]),
    ("xsavec", &["xsave"]),
    ("xsaveopt", &["xsave"]),
    ("xsaves", &["xsave"]),
    ("avx512er", &[]),
    ("avx512pf", &[]),
    ("mmx", &[]),
    ("tsc", &[]),
];

/// An x86 CPU feature (`Trusted.MirAst.X86Feature`), an index into
/// [`FEATURES`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct X86Feature(u8);

impl X86Feature {
    /// Every feature that a function can require or a program can detect.
    pub fn all() -> impl Iterator<Item = Self> {
        (0..FEATURES.len()).map(|i| Self(i as u8))
    }

    /// The feature that rustc and the feature detector call `name`.
    pub fn named(name: &str) -> Option<Self> {
        Self::all().find(|feature| feature.name() == name)
    }

    /// The name that rustc and the feature detector give this feature.
    pub const fn name(self) -> &'static str {
        FEATURES[self.0 as usize].0
    }

    /// `Trusted.MirAst.X86Feature.implied`.
    pub fn implied(self) -> X86Features {
        FEATURES[self.0 as usize].1.iter().filter_map(|name| Self::named(name)).collect()
    }

    /// Whether `is_x86_feature_detected!` knows the feature.
    pub fn has_detector(self) -> bool {
        !matches!(self.name(), "fma4" | "lahfsahf" | "prfchw" | "x87")
    }

    // RUSTC-WORKAROUND(#127): six detectors do not check all that they imply.
    /// `Trusted.MirSemantics.x86Reports`: whether the answer `true` of the
    /// detector for `self` establishes `feature`. A few detectors do not check
    /// everything that their feature implies
    /// (`Trusted.MirSemantics.x86Unchecked`).
    pub fn reports(self, feature: Self) -> bool {
        let unchecked: &[&str] = match self.name() {
            "f16c" | "vpclmulqdq" => &["avx"],
            "vaes" => &["avx2"],
            "xop" => &["avx", "fma4"],
            "avx10.2" => &["avxvnniint16"],
            "widekl" => &["kl"],
            _ => &[],
        };
        let checked = self.implied().iter().filter(|f| !unchecked.contains(&f.name()));
        self == feature || checked.collect::<X86Features>().closure().contains(feature)
    }
}

impl fmt::Debug for X86Feature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl Serialize for X86Feature {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.name())
    }
}

impl<'de> Deserialize<'de> for X86Feature {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        Self::named(&name)
            .ok_or_else(|| D::Error::custom(format_args!("unknown x86 feature `{name}`")))
    }
}

/// A set of features. As a requirement (`Trusted.MirAst.X86Requirement`) it
/// also stands for what they imply.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct X86Features(u128);

impl X86Features {
    pub const EMPTY: Self = Self(0);

    pub const fn is_empty(&self) -> bool {
        self.0 == 0
    }

    pub const fn contains(self, feature: X86Feature) -> bool {
        (self.0 >> feature.0) & 1 == 1
    }

    pub fn iter(self) -> impl Iterator<Item = X86Feature> {
        X86Feature::all().filter(move |feature| self.contains(*feature))
    }

    /// The features and everything that they imply
    /// (`Trusted.MirAst.x86Closure`).
    pub fn closure(self) -> Self {
        let next = self.iter().fold(self, |all, feature| Self(all.0 | feature.implied().0));
        if next == self { self } else { next.closure() }
    }

    /// The names of the features, separated by commas.
    pub fn names(self) -> String {
        self.iter().map(X86Feature::name).collect::<Vec<_>>().join(", ")
    }
}

impl FromIterator<X86Feature> for X86Features {
    fn from_iter<I: IntoIterator<Item = X86Feature>>(features: I) -> Self {
        Self(features.into_iter().fold(0, |bits, feature| bits | (1 << feature.0)))
    }
}

impl fmt::Debug for X86Features {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl Serialize for X86Features {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl<'de> Deserialize<'de> for X86Features {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Vec::<X86Feature>::deserialize(deserializer)?.into_iter().collect())
    }
}

/// `Trusted.MirAst.X86Vector`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum X86Vector {
    M128i,
    M256i,
    M512i,
}

impl X86Vector {
    /// `Trusted.MirSemantics.x86VectorTy`.
    pub const fn ty(self) -> Ty {
        let (lanes, align_log2) = match self {
            Self::M128i => (2, 4),
            Self::M256i => (4, 5),
            Self::M512i => (8, 6),
        };
        let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
        Ty::Simd { elem, lanes, align_log2 }
    }
}

/// `Trusted.MirAst.X86Op`. The kind in a capture is the name of the intrinsic,
/// without `_mm` for the ones that carry a `vector`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum X86Op {
    Set1Epi8 { vector: X86Vector },
    ShuffleEpi8 { vector: X86Vector },
    Mm256AndnotSi256,
    Mm256CmpeqEpi8,
    Mm512BroadcastI32x4,
    Mm512MaskzMovEpi8,
    Mm512Gf2p8affineEpi64Epi8 { imm: usize },
    Mm512MaskzLoaduEpi8,
    Mm512MaskStoreuEpi8,
    Bextr2U32,
}

impl X86Op {
    /// `Trusted.MirSemantics.x86OpAccessesMemory`.
    pub const fn accesses_memory(&self) -> bool {
        matches!(self, Self::Mm512MaskzLoaduEpi8 | Self::Mm512MaskStoreuEpi8)
    }
}
