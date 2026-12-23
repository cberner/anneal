-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Trusted.MirAst
public import Trusted.MirSemantics

public section

namespace Anneal.Simd.NeonTargets

open Trusted.MirAst Trusted.MirSemantics

/-!
# The other AArch64 targets with NEON (`Anneal.Simd.NeonTargets`)

`Trusted.MirSemantics.targetMachineAdmittedV2` admits NEON for every `aarch64`
target whose build enables it. The theorems below compare each such target with
`aarch64UnknownLinuxGnu`. For any program and any body, the static checks of
Profile v2 give both the same answer. A capture that differs only in the name of
the target is therefore admitted for one if and only if it is for the other.
-/

theorem android_admission (p : Program) (body : Body) :
    BodyStaticAdmittedV2 { p with target := .aarch64LinuxAndroid } body =
      BodyStaticAdmittedV2 { p with target := .aarch64UnknownLinuxGnu } body :=
  rfl

theorem apple_admission (p : Program) (body : Body) :
    BodyStaticAdmittedV2 { p with target := .aarch64AppleDarwin } body =
      BodyStaticAdmittedV2 { p with target := .aarch64UnknownLinuxGnu } body :=
  rfl

theorem windows_admission (p : Program) (body : Body) :
    BodyStaticAdmittedV2 { p with target := .aarch64PcWindowsMsvc } body =
      BodyStaticAdmittedV2 { p with target := .aarch64UnknownLinuxGnu } body :=
  rfl

end Anneal.Simd.NeonTargets
end
