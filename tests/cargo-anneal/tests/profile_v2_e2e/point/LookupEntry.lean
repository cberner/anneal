-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec
import CallVerify
import Decode

namespace Point
open Spec Dispatch

theorem roundTrip {n : Nat} {xs : Bytes} (size : xs.length = n) :
    little n (readNat n xs) = xs := by
  induction xs generalizing n with
  | nil => cases size; rfl
  | cons b bs ih =>
    subst n
    let rest := readNat bs.length bs
    let ⟨low, high⟩ := Decode.split (y := rest) (show b.toNat < 256 from b.isLt)
    change BitVec.ofNat 8 (b.toNat + 256 * rest) ::
      little bs.length ((b.toNat + 256 * rest) / 256) = b :: bs
    have first : BitVec.ofNat 8 (b.toNat + 256 * rest) = b :=
      congrArg BitVec.ofFin (Fin.eq_of_val_eq low)
    rw [first, high]
    exact congrArg (List.cons b) (ih rfl)

theorem encoded {fixed : Bool} {q : Bytes} (legal : typed fixed q) :
    Route (if fixed then GetMir.body_11 else GetMir.body_10) straight
      [asValue fixed q] [] (.bytes q) := by
  cases fixed with
  | false => exact .done rfl rfl
  | true =>
    exact .tick rfl .jump (.done rfl (congrArg Data.bytes (roundTrip (legal rfl))))

theorem get (req : ReadArgs) (fixed : Bool) (r : Snapshot) (n : Nat) (q : Bytes) (out : Data) :
    let tree := cached req r n
    let args := [tree, r.handle, Data.bytes q]
    Route (getBody fixed) straight [tree, asValue fixed q]
      [.call (if fixed then 11 else 10) [asValue fixed q] (.bytes q),
       .call (if fixed then 3 else 2) args out] out := by
  cases fixed <;>
    exact .tick rfl .jump (.tick rfl .call (.tick rfl .jump
      (.tick rfl .call (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))))

theorem encode {fixed : Bool} {q : Bytes} (legal : typed fixed q) :
    Trace (if fixed then GetMir.body_11 else GetMir.body_10)
      [asValue fixed q] [] (.bytes q) :=
  (encoded legal).path

theorem emptyTree (req : ReadArgs) (fixed : Bool) : Empty req fixed := by
  constructor
  · cases fixed <;> exact .jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))
  intro q
  have run : Route (getBody fixed) straight
      [receiver req.hint absent absent, asValue fixed q] [] (ok absent) := by
    cases fixed <;> exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))
  exact ⟨run.path, fun _ _ _ _ => exactExecution ⟨[], run, .nil⟩⟩

theorem created (req : ReadArgs) (fixed : Bool) (r : Snapshot) (n : Nat) : Created req fixed r n := by
  cases fixed <;> constructor
  all_goals
    first
    | exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl (.jump rfl (.done rfl rfl)))))))
    | exact fun _ => .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl (.call rfl (.call rfl (.done rfl rfl))))))))

end Point
