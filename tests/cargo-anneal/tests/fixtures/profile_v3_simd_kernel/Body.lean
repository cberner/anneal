-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Lookup
import Memory
import Anneal.Simd.X86Ops

/-! The first half of an iteration: the load and the product. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Unaligned
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Fields Anneal.MiriTreeBorrows.Ranges
open Anneal.MiriTreeBorrows.Script Anneal.MiriTreeBorrows.Steps
open Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

/-! ## The body of the loop -/

section

variable {e : Env} {m : MemoryState} {x y : Trees} {post : TerminalOut → Prop}

/-- The locals that have a value at the head of the loop: the element of the
table, the vector with the matrix, the pointer to the slice, and the range of
the loop, which is in allocation `r`. -/
noncomputable abbrev _root_.Kernel.Env.head (e : Env) (w a : Val)
    (t t' : TbTagVal) (r : AllocId) : Locals :=
  [val 0 .unit, val 3 w, val 9 a, val 12 (.ptr e.start) t, val 14 .unit,
    (21, .indirect ⟨r, 0⟩, .none), val 23 .unit,
    val 26 (.ptr ⟨some r, 0, .isize⟩) t']

/-- Those in the body of the loop, for item `k`. -/
noncomputable abbrev _root_.Kernel.Env.body (e : Env) (w a : Val)
    (t t' : TbTagVal) (r : AllocId) (k : Nat) : Locals :=
  e.head w a t t' r ++ [val 24 (.optionVal (some (usize k)))]

/-- `k * 64` without overflow -/
theorem mul_ok {k : Nat} (h : k * 64 < 2 ^ 64) :
    evalBinOp .mul (usize k) (usize 64) = .ok (usize (k * 64)) := by
  have hk : k < 2 ^ 64 := by omega
  rw [usize_mul_wrapping hk (b := 64) (by decide)]
  exact congrArg (fun n => Except.ok (usize n)) (Nat.mod_eq_of_lt h)

theorem ptr_valid {q : PtrVal} {req : Mutability} {pt : MirTy}
    (hq : q.width = .isize)
    (hpt : (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt) = true := by rfl) :
    checkValV2 (.ptr q) (.rawPtr req pt) = true := by
  change (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt &&
    IntWidth.beq q.width .isize) = true
  rw [hpt, hq]
  rfl

/-- `octets_ptr.add(i * 64)` before the load -/
theorem load_index {w a : Val} {t t' : TbTagVal} {r : AllocId} {k : Nat}
    (hk : k * 64 < 2 ^ 64)
    (h : Run e.has post (e.at_ m x 11 12 [15, 30, 31, 32]
      (e.body w a t t' r k ++ [int 29 k, val 33 (.ptr e.start) t,
        int 34 (k * 64)]))) :
    Run e.has post (e.at_ m x 11 0 [15] (e.body w a t t' r k)) := by
  have hk' : k < 2 ^ 64 := by omega
  let l := e.body w a t t' r k
  refine .steps (s' := e.at_ m x 11 1 [15, 29] l) 1 rfl ?_
  refine .step (s' := e.at_ m x 11 2 [15] (l ++ [int 29 k])) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl (usize_valid hk') rfl rfl
      rfl) rfl) ?_
  let l := l ++ [int 29 k]
  refine .steps (s' := e.at_ m x 11 9 [15, 30, 31, 32, 34, 35]
    (l ++ [val 33 (.ptr e.start) t])) 7 rfl ?_
  refine .step (s' := e.at_ m x 11 10 [15, 30, 31, 32, 34]
    (l ++ [val 33 (.ptr e.start) t, int 35 k])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl (usize_valid hk') rfl
        rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m x 11 11 [15, 30, 31, 32, 35]
    (l ++ [val 33 (.ptr e.start) t, int 34 (k * 64)])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl rfl
        (mul_ok hk)) rfl (usize_valid hk) rfl rfl rfl) rfl) ?_
  exact .steps 1 rfl h

theorem load_pointer {w a : Val} {t t' : TbTagVal} {r : AllocId} {k : Nat}
    {q : PtrVal} (hk : k * 64 < 2 ^ 64) (hq : q.width = .isize)
    (hadd : ptrAddInMem m 1 e.start (k * 64) = .ok q)
    (h : Run e.has post (e.at_ m x 13 4 [15, 30]
      (e.body w a t t' r k ++ [int 29 k, val 31 (.ptr q) t]))) :
    Run e.has post (e.at_ m x 11 12 [15, 30, 31, 32]
      (e.body w a t t' r k ++ [int 29 k, val 33 (.ptr e.start) t,
        int 34 (k * 64)])) := by
  let l := e.body w a t t' r k ++ [int 29 k]
  refine .step (s' := e.at_ m x 13 0 [15, 30, 31, 33, 34]
    (l ++ [val 32 (.ptr q) t])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (ptr_add hk hadd) (ptr_valid hq) rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m x 13 2 [15, 30, 31] (l ++ [val 32 (.ptr q) t])) 2
    rfl ?_
  refine .step (s' := e.at_ m x 13 3 [15, 30, 32] (l ++ [val 31 (.ptr q) t]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl (ptr_valid hq) rfl rfl
      rfl) rfl) ?_
  exact .steps 1 rfl h

end

section

variable {e : Env} {m : MemoryState} {x y : Trees} {post : TerminalOut → Prop}

/-- `_mm512_gf2p8affine_epi64_epi8::<0>` returns a vector for every matrix. -/
theorem affine {v a : Val} (hv : checkValV2 v vec = true)
    (ha : checkValV2 a vec = true) : ∃ v', checkValV2 v' vec = true ∧
      execCoreCallOpWithVTablesOutcome [] m
        (.x86 (.mm512Gf2p8affineEpi64Epi8 0)) [(vec, v), (vec, a)] vec =
          .ok v' m := by
  let op : X86Op := .mm512Gf2p8affineEpi64Epi8 0
  have hargs : checkArgsMatchV2 [v, a] (x86Signature op).1 = true := by
    change (checkValV2 v vec && (checkValV2 a vec && true)) = true
    rw [hv, ha]
    rfl
  let ⟨v', hrun, hv'⟩ := Anneal.Simd.X86Ops.total (op := op) rfl m hargs
  refine ⟨v', hv', ?_⟩
  have hcall : execCoreCallOpWithVTablesOutcome [] m (.x86 op)
      [(vec, v), (vec, a)] vec =
    match execX86OpV2 m op ((x86Signature op).1.zip [v, a])
        (x86Signature op).2 with
    | .ok (v, m) => .ok v m
    | .error k => .fault k := rfl
  rw [hcall, hrun]

/-- The load and the product. -/
theorem mul_block {w a v : Val} {t t' : TbTagVal} {r : AllocId} {k : Nat}
    {q : PtrVal} (hv : checkValV2 v vec = true) (ha : checkValV2 a vec = true)
    (hload : execCoreCallTb {} 30 { isFreeze := true } (e.at_ m x 13 4 [15, 30]
      (e.body w a t t' r k ++ [int 29 k, val 31 (.ptr q) t]))
      (.ptrReadUnaligned .shared vec) [(.rawPtr .shared vec, .ptr q)] [t] vec
      [] = (.ok v m, .none, e.at_ m y 13 4 [15, 30]
        (e.body w a t t' r k ++ [int 29 k, val 31 (.ptr q) t])))
    (h : ∀ v', checkValV2 v' vec = true → Run e.has post
      (e.at_ m y 15 6 [15, 40, 41, 42] (e.body w a t t' r k ++ [int 29 k,
        val 30 v, val 36 v', val 39 .unit]))) :
    Run e.has post (e.at_ m x 13 4 [15, 30]
      (e.body w a t t' r k ++ [int 29 k, val 31 (.ptr q) t])) := by
  let l := e.body w a t t' r k ++ [int 29 k, val 30 v]
  refine .step (s' := e.at_ m y 14 0 [15, 31] l) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hload hv rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m y 14 3 [15, 36, 37] l) 3 rfl ?_
  refine .step (s' := e.at_ m y 14 4 [15, 36] (l ++ [val 37 v])) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl hv rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m y 14 5 [15, 36, 38] (l ++ [val 37 v])) 1 rfl ?_
  refine .step (s' := e.at_ m y 14 6 [15, 36] (l ++ [val 37 v, val 38 a]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl ha rfl rfl rfl)
      rfl) ?_
  let ⟨v', hv', hmul⟩ := affine (m := m) hv ha
  refine .step (s' := e.at_ m y 15 0 [15, 37, 38] (l ++ [val 36 v'])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (pure_call rfl hmul) hv' rfl rfl) rfl) ?_
  exact .steps 6 rfl (h v' hv')

end

end Kernel
