-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Body
import Setup

/-! The second half of an iteration, and the head of the loop. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Fields
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

section

variable {e : Env} {m : MemoryState} {x y : Trees} {post : TerminalOut → Prop}

/-- The locals that have a value from the product to the store. -/
noncomputable abbrev _root_.Kernel.Env.stored (e : Env) (w a : Val)
    (t t' : TbTagVal) (r : AllocId) (k : Nat) (v v' : Val) : Locals :=
  e.body w a t t' r k ++ [int 29 k, val 30 v, val 36 v', val 39 .unit]

/-- `octets_ptr.add(i * 64)` before the store -/
theorem store_index {w a v v' : Val} {t t' : TbTagVal} {r : AllocId} {k : Nat}
    (hk : k * 64 < 2 ^ 64)
    (h : Run e.has post (e.at_ m x 15 12 [15, 40, 41]
      (e.stored w a t t' r k v v' ++ [val 42 (.ptr e.start) t,
        int 43 (k * 64)]))) :
    Run e.has post (e.at_ m x 15 6 [15, 40, 41, 42]
      (e.stored w a t t' r k v v')) := by
  have hk' : k < 2 ^ 64 := by omega
  let l := e.stored w a t t' r k v v' ++ [val 42 (.ptr e.start) t]
  refine .steps (s' := e.at_ m x 15 9 [15, 40, 41, 43, 44] l) 3 rfl ?_
  refine .step (s' := e.at_ m x 15 10 [15, 40, 41, 43] (l ++ [int 44 k]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl
      (usize_valid hk') rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m x 15 11 [15, 40, 41, 44]
    (l ++ [int 43 (k * 64)])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl (mul_ok hk)) rfl (usize_valid hk) rfl
        rfl rfl) rfl) ?_
  exact .steps 1 rfl h

theorem store_pointer {w a v v' : Val} {t t' : TbTagVal} {r : AllocId}
    {k : Nat} {q : PtrVal} (hv' : checkValV2 v' vec = true)
    (hk : k * 64 < 2 ^ 64) (hq : q.width = .isize)
    (hadd : ptrAddInMem m 1 e.start (k * 64) = .ok q)
    (h : Run e.has post (e.at_ m x 16 6 [15]
      (e.stored w a t t' r k v v' ++ [val 40 (.ptr q) t, val 45 v']))) :
    Run e.has post (e.at_ m x 15 12 [15, 40, 41]
      (e.stored w a t t' r k v v' ++ [val 42 (.ptr e.start) t,
        int 43 (k * 64)])) := by
  let l := e.stored w a t t' r k v v'
  refine .step (s' := e.at_ m x 16 0 [15, 40, 42, 43]
    (l ++ [val 41 (.ptr q) t])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (ptr_add hk hadd) (ptr_valid hq) rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 16 2 [15, 40] (l ++ [val 41 (.ptr q) t])) 2 rfl
    ?_
  refine .step (s' := e.at_ m x 16 3 [15, 41] (l ++ [val 40 (.ptr q) t]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl (ptr_valid hq) rfl rfl
      rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 16 5 [15, 45] (l ++ [val 40 (.ptr q) t])) 2 rfl
    ?_
  exact .step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl hv'
    rfl rfl rfl) rfl) h

/-- The locals that have a value before the borrow of the range in the head of
the loop. -/
noncomputable abbrev _root_.Kernel.Env.next (e : Env) (w a : Val) (t : TbTagVal)
    (r : AllocId) : Locals :=
  [val 0 .unit, val 3 w, val 9 a, val 12 (.ptr e.start) t, val 14 .unit,
    (21, .indirect ⟨r, 0⟩, .none), val 23 .unit]

/-- The store, and the end of the iteration. -/
theorem store_block {w a v v' : Val} {t t' : TbTagVal} {r : AllocId} {k : Nat}
    {q : PtrVal} {m' : MemoryState}
    (hstore : execCoreCallTb {} 39 { isFreeze := true } (e.at_ m x 16 6 [15]
      (e.stored w a t t' r k v v' ++ [val 40 (.ptr q) t, val 45 v']))
      (.ptrWriteUnaligned vec) [(.rawPtr .mut vec, .ptr q), (vec, v')]
      [t, .none] .unit [] = (.ok .unit m', .none, e.at_ m' y 16 6 [15]
        (e.stored w a t t' r k v v' ++ [val 40 (.ptr q) t, val 45 v'])))
    (h : Run e.has post (e.at_ m' y 8 4 [15, 24, 25, 26] (e.next w a t r))) :
    Run e.has post (e.at_ m x 16 6 [15]
      (e.stored w a t t' r k v v' ++ [val 40 (.ptr q) t, val 45 v'])) := by
  refine .step (s' := e.at_ m' y 17 0 [15, 40, 45] (e.stored w a t t' r k v v'))
    (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hstore rfl rfl rfl) rfl) ?_
  exact .steps 16 rfl h

end

section

variable {e : Env} {m m' : MemoryState} {x y z : Trees}
  {post : TerminalOut → Prop} {w a : Val} {r : AllocId}

/-- A reference to the range of the loop. -/
noncomputable abbrev rangeRef (r : AllocId) : Val := .ptr ⟨some r, 0, .isize⟩

/-- `Iterator::next`, which returns `item`. -/
theorem next_block {t t' t'' : TbTagVal} {item : Val}
    (hitem : checkValV2 item (.option usizeTy) = true)
    (hvalid : refValidInMem m .mut rangeTy (rangeRef r) = .ok ())
    (h1 : tbReborrowVal (e.at_ m x 8 5 [15, 24, 25] (e.head w a t t' r)) none
      .default_ false (.ref .mut rangeTy) (rangeRef r) t' { isFreeze := true }
      none [] = .ok (e.at_ m y 8 5 [15, 24, 25] (e.head w a t t' r), t''))
    (h2 : execCoreCallTb {} 24 { isFreeze := true } (e.at_ m y 8 6 [15, 24]
      (e.head w a t t' r ++ [val 25 (rangeRef r) t''])) .rangeNext
      [(.ref .mut rangeTy, rangeRef r)] [t''] (.option usizeTy) [] =
        (.ok item m', .none, e.at_ m' z 8 6 [15, 24]
          (e.head w a t t' r ++ [val 25 (rangeRef r) t''])))
    (h : Run e.has post (e.at_ m' z 9 0 [15, 25]
      (e.head w a t t' r ++ [val 24 item]))) :
    Run e.has post (e.at_ m x 8 5 [15, 24, 25] (e.head w a t t' r)) := by
  refine .step (s' := e.at_ m y 8 6 [15, 24]
    (e.head w a t t' r ++ [val 25 (rangeRef r) t''])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl rfl hvalid h1) rfl
        rfl rfl rfl rfl) rfl) ?_
  exact .step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h2 hitem rfl rfl) rfl) h

/-- `next` returned an item. -/
theorem some_block {t t' : TbTagVal} {k : Nat}
    (h : Run e.has post (e.at_ m x 11 0 [15] (e.body w a t t' r k))) :
    Run e.has post (e.at_ m x 9 0 [15, 25] (e.body w a t t' r k)) := by
  refine .steps (s' := e.at_ m x 9 2 [15] (e.body w a t t' r k)) 2 rfl ?_
  -- Lean computes with this number, but not with the match on `some (usize k)`.
  let one : Val := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩
  refine .step (s' := e.at_ m x 9 3 [15] (e.body w a t t' r k ++ [val 27 one]))
    (Eq.trans (assign (v := one) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
      rfl) rfl) ?_
  exact .steps 1 rfl h

/-- The end of the loop up to the end of its range. -/
theorem none_block {t t' : TbTagVal}
    (h : Run e.has post (e.at_ m x 12 4 [15] [val 0 .unit, val 3 w, val 9 a,
      val 12 (.ptr e.start) t, val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)])) :
    Run e.has post (e.at_ m x 9 0 [15, 25]
      (e.head w a t t' r ++ [val 24 (.optionVal none)])) :=
  .steps 8 rfl h

/-- The first borrow of the range. -/
theorem first_borrow {t t' : TbTagVal} {n : Nat} {ls : List LocalSlot}
    {ts : List TbTagVal}
    (h1 : evalRvalueTb {} (some 26) Captured.body_0.locals
      (e.locals (·.1) [15, 24, 25, 26] (e.loop w a t ++
        [val 21 (range 0 n), val 23 .unit]))
      (e.locals (·.2) [15, 24, 25, 26] (e.loop w a t ++
        [val 21 (range 0 n), val 23 .unit]))
      (e.at_ m x 8 4 [15, 24, 25, 26] (e.loop w a t ++
        [val 21 (range 0 n), val 23 .unit])) (.ref .mut rangeTy)
      (.ref .mut ⟨21, []⟩) [] = .ok (rangeRef r, t', ls, ts,
        e.at_ m' y 8 4 [15, 24, 25, 26] (e.loop w a t ++
          [val 21 (range 0 n), val 23 .unit])))
    (hls : ls = e.locals (·.1) [15, 24, 25, 26] (e.next w a t r))
    (hts : ts = e.locals (·.2) [15, 24, 25, 26] (e.next w a t r))
    (h : Run e.has post (e.at_ m' y 8 5 [15, 24, 25] (e.head w a t t' r))) :
    Run e.has post (e.at_ m x 8 4 [15, 24, 25, 26] (e.loop w a t ++
      [val 21 (range 0 n), val 23 .unit])) := by
  subst hls
  subst hts
  exact .step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl h1 rfl rfl rfl rfl rfl)
    rfl) h

/-- The borrow of the range for the next iteration. -/
theorem borrow_again_block {t t' : TbTagVal}
    (h1 : evalRvalueTb {} (some 26) Captured.body_0.locals
      (e.locals (·.1) [15, 24, 25, 26] (e.next w a t r))
      (e.locals (·.2) [15, 24, 25, 26] (e.next w a t r))
      (e.at_ m x 8 4 [15, 24, 25, 26] (e.next w a t r)) (.ref .mut rangeTy)
      (.ref .mut ⟨21, []⟩) [] = .ok (rangeRef r, t',
        e.locals (·.1) [15, 24, 25, 26] (e.next w a t r),
        e.locals (·.2) [15, 24, 25, 26] (e.next w a t r),
        e.at_ m y 8 4 [15, 24, 25, 26] (e.next w a t r)))
    (h : Run e.has post (e.at_ m y 8 5 [15, 24, 25] (e.head w a t t' r))) :
    Run e.has post (e.at_ m x 8 4 [15, 24, 25, 26] (e.next w a t r)) :=
  .step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl h1 rfl rfl rfl rfl rfl) rfl) h

end

end Kernel
