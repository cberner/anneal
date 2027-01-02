-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseCalcSpec
import SharedArith
import WriterOverflow

namespace EraseCalc
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir
open Anneal.MirWp TbTrace
open LeafSlice (putLive)

theorem path {fn : Nat} {check : StateTb → Prop} {s : StateTb}
    (run : Chain (entryProgForBody program fn) tbProgramMeta
      (fun _ => False) check s) :
    ∃ t, ReachesTbWith (entryProgForBody program fn) tbProgramMeta s t ∧ check t := by
  induction run with
  | reached hit => exact ⟨_, .refl _, hit⟩
  | step e _ ih =>
    let ⟨t, reach, hit⟩ := ih
    exact ⟨t, reachesTbWith_prepend (TbChoice.step_of_eval e) reach, hit⟩
  | done _ h => exact False.elim h

theorem collectKeyChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    collectKey x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem collectValueChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    collectValue x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem subtractCountChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : y ≤ x) :
    subtractCount x y := by
  intro s
  apply path
  have fit : x - y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
  -- Pin the operator before reducing any arithmetic. A changed count
  -- expression then fails at its instruction instead of normalizing
  -- two different symbolic bit-vector operations.
  refine TbTrace.assign (i := 89)
    (rv := .binaryOp .subWithOverflow (.copy ⟨86, []⟩) (.copy ⟨87, []⟩))
    rfl rfl rfl ?_ rfl
    (SharedArith.binary rfl rfl
      (SharedArith.sub hx hy bound))
    (SharedArith.pair_ok fit) (putLive rfl rfl) rfl ?_
  · rfl
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok fit) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem sumWidthsChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    sumWidths x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem timesCountChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x * y < 2 ^ 64) :
    timesCount x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.mul hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem keyProductChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x * y < 2 ^ 64) :
    keyProduct x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.mul hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem keyStartAtChecked {y : Nat}
    (hy : y < 2 ^ 64) (bound : 4 + y < 2 ^ 64) :
    keyStartAt y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add (by decide) hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem keyStopAtChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    keyStopAt x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem baseProductChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x * y < 2 ^ 64) :
    baseProduct x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.mul hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueBaseChecked {y : Nat}
    (hy : y < 2 ^ 64) (bound : 4 + y < 2 ^ 64) :
    valueBase y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add (by decide) hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueProductChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x * y < 2 ^ 64) :
    valueProduct x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.mul hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueStartAtChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    valueStartAt x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueStopAtChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    valueStopAt x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem scanKeyChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    scanKey x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem scanValueChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    scanValue x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem scanIndexChecked {x : Nat}
    (hx : x < 2 ^ 64) (bound : x + 1 < 2 ^ 64) :
    scanIndex x := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx (by decide) bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem keyShiftChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    keyShift x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueFixedChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    valueFixed x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem valueShiftChecked {x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (bound : x + y < 2 ^ 64) :
    valueShift x y := by
  intro s
  apply path
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl
      (SharedArith.add hx hy bound))
    (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl rfl rfl)
    (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

end EraseCalc
