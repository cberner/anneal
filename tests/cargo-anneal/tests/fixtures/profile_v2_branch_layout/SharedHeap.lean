-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree
import Trusted.MirSemantics.State

namespace SharedHeap
open Trusted.MirAst Trusted.MirSemantics SharedTree

-- The tag sets are logical bookkeeping. Execution takes only the
-- concrete trees and the next available frame and tag identifiers.
structure Loans where
  tree : MiriTbState
  frame : Nat
  next : Nat
  known : Nat → Tags

def Loans.apply (x : Loans) (st : StateTb) : StateTb :=
  { st with tbState := x.tree, nextFrameId := x.frame, nextTag := x.next }

def Found (m : MemoryState) (id size : Nat) :=
  ∃ a, miriFindAllocation id m.allocations = some a ∧
    a.live = true ∧ a.bytes.length = size

def Short (fs : List MiriFrameProtectors) (n : Nat) :=
  ∀ f, f ∈ fs → f.frameId < n

structure Valid (m : MemoryState) (x : Loans) : Prop where
  frames : Short x.tree.frames x.frame
  bound : ∀ id t, x.known id t → t < x.next
  trees : ∀ id size, Found m id size →
    ∃ root, Tracks id root size (x.known id) x.tree ∧
      ∀ f, f ∈ x.tree.frames → (id, root) ∉ f.protectedTags

def Includes (x y : Loans) := ∀ id t, x.known id t → y.known id t

structure Extends (x y : Loans) : Prop where
  stack : y.tree.frames = x.tree.frames
  frames : x.frame ≤ y.frame
  keep : Includes x y

theorem Extends.refl (x : Loans) : Extends x x :=
  ⟨rfl, Nat.le_refl _, fun _ _ ok => ok⟩

theorem Extends.trans {x y z : Loans} (a : Extends x y) (b : Extends y z) :
    Extends x z :=
  ⟨b.stack.trans a.stack, Nat.le_trans a.frames b.frames,
    fun _ _ h => b.keep _ _ (a.keep _ _ h)⟩

-- A function entry registers one protected shared receiver. All tags
-- in earlier frames remain usable, including the root of the page.
structure Active (x y : Loans) (id : Nat) : Prop where
  stack : y.tree.frames = ⟨x.frame, [(id, x.next)]⟩ :: x.tree.frames
  frames : x.frame < y.frame
  keep : Includes x y
  tagged : y.known id x.next

theorem Active.extend {x y z : Loans} {id : Nat} (a : Active x y id)
    (b : Extends y z) : Active x z id :=
  ⟨b.stack.trans a.stack, Nat.lt_of_lt_of_le a.frames b.frames,
    fun _ _ h => b.keep _ _ (a.keep _ _ h), b.keep _ _ a.tagged⟩

structure Rules : Prop where
  read : ∀ m x, Valid m x → ∀ id size, Found m id size →
    ∀ t off len, x.known id t → off + len ≤ size →
      ∃ y, miriPerformRangedAccess x.tree id t off len .read
        .visitChildrenOfAccessed = .ok y.tree ∧
        y.frame = x.frame ∧ y.next = x.next ∧ Valid m y ∧ Extends x y
  borrow : ∀ m x, Valid m x → ∀ id size, Found m id size →
    ∀ t off len, x.known id t → off + len ≤ size →
      ∃ y, miriReborrowTagRanged m x.tree none id x.next t .shared false
          .default_ false {} off len = .ok (y.tree, x.next) ∧
        y.frame = x.frame ∧ y.next = x.next + 1 ∧ Valid m y ∧ Extends x y ∧
          y.known id x.next
  beginCall : ∀ m x, Valid m x → ∀ id size, Found m id size →
    ∀ t off len implicitWrites, x.known id t → off + len ≤ size →
      ∃ tree y, miriBeginFrame x.tree x.frame = .ok tree ∧
        miriReborrowTagRanged m tree (some x.frame) id x.next t .shared false
          .fnEntry implicitWrites {} off len = .ok (y.tree, x.next) ∧
        y.frame = x.frame + 1 ∧ y.next = x.next + 1 ∧ Valid m y ∧
          Active x y id
  exitCall : ∀ m x y, Valid m x → Valid m y → ∀ id size, Found m id size →
    Active x y id →
      ∃ z, miriExitCallFrame m y.tree x.frame = .ok z.tree ∧
        z.frame = y.frame ∧ z.next = y.next ∧ Valid m z ∧ Extends x z ∧
        Includes y z

end SharedHeap
