-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Body
import Memory
import Setup

/-! The blocks for the last `octets.len() % 64` bytes. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Fields
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

section

variable {e : Env} {m m' : MemoryState} {x y z : Trees}
  {post : TerminalOut → Prop} {w a : Val} {t t' : TbTagVal} {r p : Nat}

/-- `octets.len() - remainder` -/
theorem offset_block {len : Nat} (hlen : len < 2 ^ 64) (hr : r ≤ len)
    (hvalid : refValidInMem m .shared bytesTy e.octets = .ok ())
    (h1 : Borrows e m .shared 20 4 [50, 52, 53, 54] (e.tail w a t ++ [int 46 r])
      x y t')
    (h2 : Calls e m .shared .sliceLen 53 (.int .isize false) 20 5 [50, 52, 53]
      (e.tail w a t ++ [int 46 r, val 54 e.octets t']) y z t' (usize len) .none)
    (h : Run e.has post (e.at_ m z 21 9 [50, 56, 57, 58]
      (e.tail w a t ++ [int 46 r, int 52 (len - r)]))) :
    Run e.has post (e.at_ m x 19 6 [51]
      (e.tail w a t ++ [int 46 r, val 50 (.bool true)])) := by
  have hr' : r < 2 ^ 64 := by omega
  have hp : len - r < 2 ^ 64 := by omega
  let l := e.tail w a t ++ [int 46 r]
  refine .steps (s' := e.at_ m x 20 4 [50, 52, 53, 54] l) 5 rfl ?_
  refine .step (s' := e.at_ m y 20 5 [50, 52, 53] (l ++ [val 54 e.octets t']))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (ref_deref rfl rfl rfl rfl hvalid h1) rfl rfl rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m z 21 0 [50, 52, 54] (l ++ [int 53 len]))
    (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl h2 (usize_valid hlen) rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 21 2 [50, 52, 55] (l ++ [int 53 len])) 2 rfl ?_
  refine .step (s' := e.at_ m z 21 3 [50, 52] (l ++ [int 53 len, int 55 r]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl
      (usize_valid hr') rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m z 21 4 [50, 53, 55] (l ++ [int 52 (len - r)]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl
      rfl (usize_sub hlen hr)) rfl (usize_valid hp) rfl rfl rfl) rfl) ?_
  exact .steps 5 rfl h

/-- The locals that have a value in the accesses to the last `r` bytes, which
begin at byte `p`. -/
noncomputable abbrev _root_.Kernel.Env.rest (e : Env) (w a : Val)
    (t : TbTagVal) (r p : Nat) : Locals :=
  e.tail w a t ++ [int 46 r, int 52 p, val 56 (u64 (lowMask r))]

/-- `(1u64 << remainder) - 1` -/
theorem mask_block (hr : r < 64) (h : Run e.has post
      (e.at_ m x 21 16 [50, 59, 60] (e.rest w a t r p))) :
    Run e.has post (e.at_ m x 21 9 [50, 56, 57, 58]
      (e.tail w a t ++ [int 46 r, int 52 p])) := by
  have hr' : r < 2 ^ 64 := by omega
  have hpow : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr
  let l := e.tail w a t ++ [int 46 r, int 52 p]
  refine .step (s' := e.at_ m x 21 10 [50, 56, 57] (l ++ [int 58 r]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl
      (usize_valid hr') rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m x 21 11 [50, 56, 58]
    (l ++ [val 57 (u64 (2 ^ r))])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl (u64_shl hr)) rfl (u64_valid hpow)
        rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 21 12 [50, 56] (l ++ [val 57 (u64 (2 ^ r))])) 1
    rfl ?_
  refine .step (s' := e.at_ m x 21 13 [50, 57] (e.rest w a t r p)) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl rfl
      (u64_sub hpow (Nat.pow_pos (by decide)))) rfl (u64_valid (lowMask_lt hr))
        rfl rfl rfl) rfl) ?_
  exact .steps 3 rfl h

end

section

variable {e : Env} {m m' : MemoryState} {x y : Trees}
  {post : TerminalOut → Prop} {w a v v' : Val} {t t' : TbTagVal} {r p : Nat}
  {q : PtrVal}

/-- `octets_ptr.add(start_index)` before the load -/
theorem last_load_pointer (hr : r < 64) (hp : p < 2 ^ 64)
    (hq : q.width = .isize) (hadd : ptrAddInMem m 1 e.start p = .ok q)
    (h : Run e.has post (e.at_ m x 22 4 [50, 59] (e.rest w a t r p ++
      [val 60 (u64 (lowMask r)), val 61 (.ptr q) t]))) :
    Run e.has post (e.at_ m x 21 16 [50, 59, 60] (e.rest w a t r p)) := by
  let l := e.rest w a t r p ++ [val 60 (u64 (lowMask r))]
  refine .step (s' := e.at_ m x 21 17 [50, 59] l) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl
      (u64_valid (lowMask_lt hr)) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 21 22 [50, 59, 61, 62, 64]
    (l ++ [val 63 (.ptr e.start) t])) 5 rfl ?_
  refine .step (s' := e.at_ m x 21 23 [50, 59, 61, 62]
    (l ++ [val 63 (.ptr e.start) t, int 64 p])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl (usize_valid hp) rfl rfl
        rfl) rfl) ?_
  refine .step (s' := e.at_ m x 22 0 [50, 59, 61, 63, 64]
    (l ++ [val 62 (.ptr q) t])) (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (ptr_add hp hadd) (ptr_valid hq) rfl rfl)
        rfl) ?_
  refine .steps (s' := e.at_ m x 22 2 [50, 59, 61] (l ++ [val 62 (.ptr q) t])) 2
    rfl ?_
  refine .step (s' := e.at_ m x 22 3 [50, 59, 62] (l ++ [val 61 (.ptr q) t]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl (ptr_valid hq) rfl rfl
      rfl) rfl) ?_
  exact .steps 1 rfl h

/-- The masked load and the product. -/
theorem last_mul_block (hv : checkValV2 v vec = true)
    (ha : checkValV2 a vec = true)
    (hload : execCoreCallTb {} 59 { isFreeze := true } (e.at_ m x 22 4 [50, 59]
      (e.rest w a t r p ++ [val 60 (u64 (lowMask r)), val 61 (.ptr q) t]))
      (.x86 .mm512MaskzLoaduEpi8) [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr q)] [.none, t] vec [] =
          (.ok v m, .none, e.at_ m y 22 4 [50, 59] (e.rest w a t r p ++
            [val 60 (u64 (lowMask r)), val 61 (.ptr q) t])))
    (h : ∀ v', checkValV2 v' vec = true → Run e.has post
      (e.at_ m y 24 6 [50, 69, 70, 71]
        (e.rest w a t r p ++ [val 59 v, val 65 v', val 68 .unit]))) :
    Run e.has post (e.at_ m x 22 4 [50, 59] (e.rest w a t r p ++
      [val 60 (u64 (lowMask r)), val 61 (.ptr q) t])) := by
  let l := e.rest w a t r p ++ [val 59 v]
  refine .step (s' := e.at_ m y 23 0 [50, 60, 61] l) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hload hv rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m y 23 4 [50, 65, 66] l) 4 rfl ?_
  refine .step (s' := e.at_ m y 23 5 [50, 65] (l ++ [val 66 v])) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl hv rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m y 23 6 [50, 65, 67] (l ++ [val 66 v])) 1 rfl ?_
  refine .step (s' := e.at_ m y 23 7 [50, 65] (l ++ [val 66 v, val 67 a]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl ha rfl rfl rfl)
      rfl) ?_
  let ⟨v', hv', hmul⟩ := affine (m := m) hv ha
  refine .step (s' := e.at_ m y 24 0 [50, 66, 67] (l ++ [val 65 v'])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (pure_call rfl hmul) hv' rfl rfl) rfl) ?_
  exact .steps 6 rfl (h v' hv')

/-- The locals that have a value after the last product. -/
noncomputable abbrev _root_.Kernel.Env.last (e : Env) (w a : Val)
    (t : TbTagVal) (r p : Nat) (v v' : Val) : Locals :=
  e.rest w a t r p ++ [val 59 v, val 65 v', val 68 .unit]

/-- `octets_ptr.add(start_index)` before the store -/
theorem last_store_pointer (hv' : checkValV2 v' vec = true) (hr : r < 64)
    (hp : p < 2 ^ 64) (hq : q.width = .isize)
    (hadd : ptrAddInMem m 1 e.start p = .ok q)
    (h : Run e.has post (e.at_ m x 25 8 [50] (e.last w a t r p v v' ++
      [val 69 (.ptr q) t, val 73 (u64 (lowMask r)), val 74 v']))) :
    Run e.has post (e.at_ m x 24 6 [50, 69, 70, 71] (e.last w a t r p v v')) :=
    by
  let l := e.last w a t r p v v'
  refine .steps (s' := e.at_ m x 24 8 [50, 69, 70, 72]
    (l ++ [val 71 (.ptr e.start) t])) 2 rfl ?_
  refine .step (s' := e.at_ m x 24 9 [50, 69, 70]
    (l ++ [val 71 (.ptr e.start) t, int 72 p])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl (usize_valid hp) rfl rfl
        rfl) rfl) ?_
  refine .step (s' := e.at_ m x 25 0 [50, 69, 71, 72]
    (l ++ [val 70 (.ptr q) t])) (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (ptr_add hp hadd) (ptr_valid hq) rfl rfl)
        rfl) ?_
  refine .steps (s' := e.at_ m x 25 2 [50, 69] (l ++ [val 70 (.ptr q) t])) 2 rfl
    ?_
  refine .step (s' := e.at_ m x 25 3 [50, 70] (l ++ [val 69 (.ptr q) t]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl (ptr_valid hq) rfl rfl
      rfl) rfl) ?_
  let l := l ++ [val 69 (.ptr q) t]
  refine .steps (s' := e.at_ m x 25 5 [50, 73] l) 2 rfl ?_
  refine .step (s' := e.at_ m x 25 6 [50] (l ++ [val 73 (u64 (lowMask r))]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl
      (u64_valid (lowMask_lt hr)) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 25 7 [50, 74]
    (l ++ [val 73 (u64 (lowMask r))])) 1 rfl ?_
  exact .step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl hv'
    rfl rfl rfl) rfl) h

/-- The masked store. -/
theorem last_store_block
    (hstore : execCoreCallTb {} 68 { isFreeze := true } (e.at_ m x 25 8 [50]
      (e.last w a t r p v v' ++ [val 69 (.ptr q) t, val 73 (u64 (lowMask r)),
        val 74 v'])) (.x86 .mm512MaskStoreuEpi8)
      [(.rawPtr .mut (.int .i8 true), .ptr q),
        (.int .i64 false, u64 (lowMask r)), (vec, v')] [t, .none, .none] .unit
          [] = (.ok .unit m', .none, e.at_ m' y 25 8 [50]
            (e.last w a t r p v v' ++ [val 69 (.ptr q) t,
              val 73 (u64 (lowMask r)), val 74 v'])))
    (h : Run e.has post (e.at_ m' y 28 0 [50] (e.tail w a t ++ [int 46 r]))) :
    Run e.has post (e.at_ m x 25 8 [50] (e.last w a t r p v v' ++
      [val 69 (.ptr q) t, val 73 (u64 (lowMask r)), val 74 v'])) := by
  refine .step (s' := e.at_ m' y 26 0 [50, 69, 73, 74] (e.last w a t r p v v'))
    (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hstore rfl rfl rfl) rfl) ?_
  exact .steps 10 rfl h

end

end Kernel
