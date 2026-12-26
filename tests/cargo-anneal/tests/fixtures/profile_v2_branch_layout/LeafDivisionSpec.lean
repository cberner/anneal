-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitMir
import DispatchLeafSpec
import BuilderLimitSpec

namespace LeafDivision
open Spec Dispatch SplitMir

noncomputable def kb (xs : List Entry) := (xs.map Prod.fst).flatten.length
noncomputable def vb (xs : List Entry) := (xs.map Prod.snd).flatten.length
noncomputable def cut (xs : List Entry) :=
  clamp xs.length (division (Nat.div (payload xs) 2) xs)

def item (ticket : Nat) (e : Entry) :=
  Event.call 5 [writer ticket, .bytes e.1, .bytes e.2] unit

def close (ticket : Nat) := Event.call 4 [writer ticket] unit

noncomputable def build (c : Config) (xs ys : List Entry) (ticket : Nat) :=
  let size := leafSize c ys
  Event.call 1 [input c xs, .word ys.length, .word (payload ys)] (.word size) ::
  .call 2 [allocator, .word size, tracker] (ok (grant ticket)) ::
  .call 6 [grant ticket] (window ticket) ::
  .call 3 [window ticket, .word ys.length, width c.keyWidth,
    width c.valueWidth, .word (kb ys)] (writer ticket) ::
  (ys.map (item ticket) ++ [close ticket])

def separate (x y : Entry) (sep : Bytes) :=
  Event.call 15 [.bytes x.1, .bytes y.1] (.bytes sep)

def output (sep : Bytes) := ok (.fields [grant 0, .bytes sep, grant 1])

-- The key policy supplies the separator. Check which two keys reach
-- it and that its result leaves unchanged between the two pages.
def Calls (c : Config) (xs : List Entry) :=
  let i := cut xs
  let l := xs.take i
  let r := xs.drop i
  ∃ x y, xs[i - 1]? = some x ∧ xs[i]? = some y ∧
    ∀ sep, Trace body_0 [input c xs]
      (build c xs l 0 ++ (build c xs r 1 ++ [separate x y sep]))
      (output sep)

def Law : Prop :=
  ∀ c xs, BuilderBudget.Pairs xs → 1 < xs.length → xs.length ≤ 131070 →
    Calls c xs

end LeafDivision
