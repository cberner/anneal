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

/-! The blocks before the loop, and those that end it. What a block does to the
borrow trees is a hypothesis, because the kernel does nothing to them for an
empty slice without an allocation. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Fields
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Vectors

-- See `States`.
attribute [local instance] watchedRuns

section

variable {e : Env} {m : MemoryState} {x y z : Trees} {post : TerminalOut → Prop}

noncomputable abbrev bytesTy : MirTy := .slice byte

/-- `&*octets` for local `d`, before the statement at `(b, i)`. -/
def Borrows (e : Env) (m : MemoryState) (req : Mutability) (b i : Nat)
    (unset : List Nat) (vals : Locals) (x y : Trees) (t : TbTagVal) : Prop :=
  tbReborrowVal (e.at_ m x b i unset vals) none .default_ false
      (.ref req bytesTy) e.octets e.tag₁ { isFreeze := true } none [] =
    .ok (e.at_ m y b i unset vals, t)

/-- The call `op(octets)` that returns `v`. -/
def Calls (e : Env) (m : MemoryState) (req : Mutability) (op : CoreCallOp)
    (d : LocalId) (dstTy : MirTy) (b i : Nat) (unset : List Nat)
    (vals : Locals) (x y : Trees) (t : TbTagVal) (v : Val) (t' : TbTagVal) :
    Prop :=
  execCoreCallTb {} d { isFreeze := true } (e.at_ m x b i unset vals) op
      [(.ref req bytesTy, e.octets)] [t] dstTy [] =
    (.ok v m, t', e.at_ m y b i unset vals)

/-- The locals that have a value from block 3 on: the element of the table, and
the vector with the matrix. -/
noncomputable abbrev base (w a : Val) : Locals :=
  [val 0 .unit, val 3 w, val 9 a]

/-- Those that have one in the loop: also the pointer to the slice. -/
noncomputable abbrev _root_.Kernel.Env.loop (e : Env) (w a : Val)
    (t : TbTagVal) : Locals :=
  base w a ++ [val 12 (.ptr e.start) t, val 14 .unit]

/-- `octets.as_mut_ptr()` -/
theorem as_mut_ptr_block {w a : Val} {t t' : TbTagVal}
    (hvalid : refValidInMem m .mut bytesTy e.octets = .ok ())
    (h1 : Borrows e m .mut 3 3 [12, 13] (base w a) x y t)
    (h2 : Calls e m .mut (.sliceAsMutPtr byte) 12 (.rawPtr .mut byte) 3 4 [12]
      (base w a ++ [val 13 e.octets t]) y z t (.ptr e.start) t')
    (hk : Run e.has post
      (e.at_ m z 4 0 [13] (base w a ++ [val 12 (.ptr e.start) t']))) :
    Run e.has post (e.at_ m x 3 3 [12, 13] (base w a)) := by
  refine .step (s' := e.at_ m y 3 4 [12] (base w a ++ [val 13 e.octets t]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (ref_deref rfl rfl rfl rfl hvalid h1) rfl rfl rfl rfl rfl) rfl) ?_
  exact .step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h2 rfl rfl rfl) rfl) hk

/-- `a..b` -/
theorem range_new {tmeta : TbTypeMeta} {d : Option LocalId} {tys : List MirTy}
    {ls ls' ls'' : List LocalSlot} {ts ts' ts'' : List TbTagVal}
    {st st' st'' : StateTb} {lo hi : Operand} {a b : Nat} {tag tag' : TbTagVal}
    {vtables : List VTableDesc} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : evalOperandToSlotTb tys ls ts st lo =
      .ok (.int .isize false, some (usize a), tag, ls', ts', st'))
    (h2 : evalOperandToSlotTb tys ls' ts' st' hi =
      .ok (.int .isize false, some (usize b), tag', ls'', ts'', st'')) :
    evalRvalueTb tmeta d tys ls ts st rangeTy
        (.aggregateRange (.int .isize false) lo hi) vtables =
      .ok (range a b, .none, ls'', ts'', st'') := by
  dsimp only [evalRvalueTb]
  rw [h1]
  dsimp only [usize]
  rw [h2]
  dsimp only [usize]
  rw [usize_bits ha, usize_bits hb]
  rfl

/-- Block 4 to the first borrow of the range: `for i in 0..octets.len() / 64` -/
theorem range_block {w a : Val} {t t' : TbTagVal} {len : Nat}
    (hlen : len < 2 ^ 64)
    (hvalid : refValidInMem m .shared bytesTy e.octets = .ok ())
    (h1 : Borrows e m .shared 4 7 [15, 16, 17, 18, 19] (e.loop w a t') x y t)
    (h2 : Calls e m .shared .sliceLen 18 (.int .isize false) 4 8
      [15, 16, 17, 18] (e.loop w a t' ++ [val 19 e.octets t]) y z t (usize len)
        .none)
    (hk : Run e.has post (e.at_ m z 8 4 [15, 24, 25, 26]
      (e.loop w a t' ++ [val 21 (range 0 (len / 64)), val 23 .unit]))) :
    Run e.has post (e.at_ m x 4 0 [13]
      (base w a ++ [val 12 (.ptr e.start) t'])) := by
  let l := e.loop w a t'
  have hn : len / 64 < 2 ^ 64 := by omega
  refine .steps (s' := e.at_ m x 4 7 [15, 16, 17, 18, 19] l) 7 rfl ?_
  refine .step (s' := e.at_ m y 4 8 [15, 16, 17, 18]
    (l ++ [val 19 e.octets t])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (ref_deref rfl rfl rfl rfl hvalid h1) rfl rfl rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m z 5 0 [15, 16, 17, 19] (l ++ [int 18 len]))
    (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl h2 (usize_valid hlen) rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 6 0 [15, 16, 17] (l ++ [int 18 len])) 3 rfl ?_
  refine .step (s' := e.at_ m z 6 1 [15, 16, 18]
    (l ++ [int 17 (len / 64)])) (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (binary (fun h => nomatch h) rfl rfl
        (usize_div hlen (b := 64) (by decide) (by decide))) rfl
          (usize_valid hn) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 6 2 [15, 16]
    (l ++ [int 17 (len / 64)])) 1 rfl ?_
  refine .step (s' := e.at_ m z 6 3 [15, 17]
    (l ++ [val 16 (range 0 (len / 64))])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl
        (range_new (by decide) hn rfl rfl) rfl rfl rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 6 4 [15]
    (l ++ [val 16 (range 0 (len / 64))])) 1 rfl ?_
  refine .step (s' := e.at_ m z 7 0 [16]
    (l ++ [val 15 (range 0 (len / 64))])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (pure_call rfl rfl) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 7 3 [21]
    (l ++ [val 15 (range 0 (len / 64))])) 3 rfl ?_
  refine .step (s' := e.at_ m z 7 4 [15]
    (l ++ [val 21 (range 0 (len / 64))])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl rfl rfl rfl rfl)
        rfl) ?_
  exact .steps 5 rfl hk

end

section

variable {e : Env} {m m' : MemoryState} {x y z : Trees}
  {post : TerminalOut → Prop} {w a : Val} {t t' : TbTagVal} {r : AllocId}

/-- The locals that have a value after the loop. -/
noncomputable abbrev _root_.Kernel.Env.tail (e : Env) (w a : Val)
    (t : TbTagVal) : Locals :=
  [val 0 .unit, val 3 w, val 9 a, val 12 (.ptr e.start) t]

/-- The end of the range of the loop. -/
theorem drop_block
    (hdead : deallocateLocalTb (e.at_ m x 12 4 [15] (e.tail w a t ++
      [val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)])) (.indirect ⟨r, 0⟩) =
        .ok (e.at_ m' y 12 4 [15] (e.tail w a t ++
          [val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)])))
    (h : Run e.has post (e.at_ m' y 12 10 [46, 47, 48] (e.tail w a t))) :
    Run e.has post (e.at_ m x 12 4 [15] (e.tail w a t ++
      [val 14 .unit, (21, .indirect ⟨r, 0⟩, .none)])) := by
  refine .step (s' := e.at_ m' y 12 5 [15] (e.tail w a t ++ [val 14 .unit]))
    (Eq.trans (storage_dead ⟨rfl, rfl, rfl⟩ rfl rfl rfl hdead rfl rfl) rfl) ?_
  exact .steps 5 rfl h

/-- `octets.len() % 64` -/
theorem rest_block {len : Nat} (hlen : len < 2 ^ 64)
    (hvalid : refValidInMem m .shared bytesTy e.octets = .ok ())
    (h1 : Borrows e m .shared 12 10 [46, 47, 48] (e.tail w a t) x y t')
    (h2 : Calls e m .shared .sliceLen 47 (.int .isize false) 12 11 [46, 47]
      (e.tail w a t ++ [val 48 e.octets t']) y z t' (usize len) .none)
    (h : Run e.has post (e.at_ m z 19 6 [51] (e.tail w a t ++
      [int 46 (len % 64), val 50 (.bool (decide (0 < len % 64)))]))) :
    Run e.has post (e.at_ m x 12 10 [46, 47, 48] (e.tail w a t)) := by
  have hr : len % 64 < 2 ^ 64 := by omega
  let l := e.tail w a t
  refine .step (s' := e.at_ m y 12 11 [46, 47] (l ++ [val 48 e.octets t']))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
      (ref_deref rfl rfl rfl rfl hvalid h1) rfl rfl rfl rfl rfl) rfl) ?_
  refine .step (s' := e.at_ m z 18 0 [46, 48] (l ++ [int 47 len])) (Eq.trans
      (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h2
        (usize_valid hlen) rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 19 0 [46] (l ++ [int 47 len])) 3 rfl ?_
  refine .step (s' := e.at_ m z 19 1 [47] (l ++ [int 46 (len % 64)]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl
      rfl (usize_rem hlen (b := 64) (by decide) (by decide))) rfl
        (usize_valid hr) rfl rfl rfl) rfl) ?_
  refine .steps (s' := e.at_ m z 19 4 [50, 51] (l ++ [int 46 (len % 64)])) 3 rfl
    ?_
  refine .step (s' := e.at_ m z 19 5 [50]
    (l ++ [int 46 (len % 64), int 51 (len % 64)])) (Eq.trans
      (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use rfl rfl) rfl (usize_valid hr) rfl rfl
        rfl) rfl) ?_
  exact .step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl
    (binary (fun h => nomatch h) rfl rfl (usize_gt hr (b := 0) (by decide))) rfl
      rfl rfl rfl rfl) rfl) h

/-- There are no more bytes. -/
theorem no_rest {n : Nat}
    (h : Run e.has post (e.at_ m x 28 0 [50] (e.tail w a t ++ [int 46 n]))) :
    Run e.has post (e.at_ m x 19 6 [51]
      (e.tail w a t ++ [int 46 n, val 50 (.bool false)])) :=
  .steps 4 rfl h

/-- Whether only the `size` bytes at `off` were used through the tag `t`. -/
def Only (tb : MiriTbState) (aid : AllocId) (off size t : Nat) : Prop :=
  ∀ s : StateTb, s.tbState = tb → tbOnlyUsed s aid off size t = true

/-- The state before the return, with the borrow trees `tb` after it. -/
noncomputable abbrev _root_.Kernel.Env.returning (e : Env) (m : MemoryState)
    (x : Trees) (tb : MiriTbState) : StateTb :=
  { e.at_ m x 28 5 [] [val 0 .unit] with tbState := tb }

/-- The kernel used its arguments only for the slice and the scalar. -/
theorem pointers_kept {tb : MiriTbState} {aid : AllocId} {t₁ t₂ : Nat}
    (haid : e.aid₁ = some aid) (h1 : e.tag₁ = .ptrTag (some t₁))
    (h2 : e.tag₂ = .ptrTag (some t₂))
    (hslice : Only tb aid e.off₁.toNat (e.len.toNat * 1) t₁)
    (hscalar : Only tb e.aid₂ e.off₂.toNat 1 t₂) :
    tbPointersKept (prog e.has).vtables (e.returning m x tb) = true := by
  cases e with
  | mk has cm aid₁ off₁ len tag₁ aid₂ off₂ tag₂ =>
    cases haid
    cases h1
    cases h2
    exact (bool_and_iff _ _).mpr ⟨(bool_and_iff _ _).mpr
      ⟨hslice _ rfl, (bool_and_iff _ _).mpr ⟨hscalar _ rfl, rfl⟩⟩, rfl⟩

/-- The same for a slice without an allocation. -/
theorem pointers_kept_empty {tb : MiriTbState} {t₂ : Nat}
    (haid : e.aid₁ = none) (h2 : e.tag₂ = .ptrTag (some t₂))
    (hscalar : Only tb e.aid₂ e.off₂.toNat 1 t₂) :
    tbPointersKept (prog e.has).vtables (e.returning m x tb) = true := by
  cases e with
  | mk has cm aid₁ off₁ len tag₁ aid₂ off₂ tag₂ =>
    cases haid
    cases h2
    exact (bool_and_iff _ _).mpr
      ⟨(bool_and_iff _ _).mpr ⟨hscalar _ rfl, rfl⟩, rfl⟩

/-- The return. -/
theorem return_block {n : Nat} {tb : MiriTbState}
    (hexit : miriExitCallFrame m x.tb 1 = .ok tb)
    (hused : tbPointersKept (prog e.has).vtables (e.returning m x tb) = true)
    (h : e.Ends post (extractReturnMemoryV2 e.cm m
      (e.locals (·.1) [] [val 0 .unit]))) :
    Run e.has post (e.at_ m x 28 0 [50] (e.tail w a t ++ [int 46 n])) := by
  let ⟨hslice, hscalar, h⟩ := h
  have hsafe : tbCallerSafe (prog e.has).vtables (e.returning m x tb)
      (some (.unit, .unit, .none))
      (extractReturnMemoryV2 e.cm m (e.locals (·.1) [] [val 0 .unit])) =
        true := by
    refine Ends.caller_safe (Ends.uses_kept hused rfl (Ends.shared_kept rfl))
      (Ends.args_valid rfl rfl (Entry.refs_of_list ?_ rfl))
      (Ends.places_kept rfl rfl) rfl rfl
    show (((match refValidInMem (entryMemoryWithCaller _) .mut (.slice byte)
        e.octets with | .ok () => true | .error _ => false) && true) &&
      (((match refValidInMem (entryMemoryWithCaller _) .shared octet e.scalar
        with | .ok () => true | .error _ => false) && true) && true)) = true
    rw [hslice, hscalar]
    rfl
  refine .steps (s' := e.at_ m x 28 5 [] [val 0 .unit]) 5 rfl ?_
  exact .done (Eq.trans (return_ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (exit_frame hexit rfl) rfl rfl rfl rfl rfl rfl hsafe) rfl) h

end

end Kernel
