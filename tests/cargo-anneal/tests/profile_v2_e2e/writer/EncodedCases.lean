-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AdapterRun

namespace EncodedCases
open AdapterRun Trusted.MirAst Trusted.MirSemantics

-- The caller keeps the range and both byte slices alive. Read the
-- endpoint slots at their captured offsets, independent of field order.
private def endpoints (fixed reversed : Bool) : Val :=
  let lo := if fixed then Val.scalar ⟨.i64, false, 257⟩ else .slicePtr (ptr 4) 2
  let hi := if fixed then Val.scalar ⟨.i64, false, 1024⟩ else .slicePtr (ptr 5) 3
  if reversed then .tuple [hi, lo] else .tuple [lo, hi]

private noncomputable def query (id : Nat) (fixed full reversed : Bool) : Query :=
  let bodies := Captured.program.bodies
  if full then ⟨[.ptr ⟨none, 1, .isize⟩], ⟨[]⟩⟩
  else
    let extra : List Allocation := if fixed then [] else
      [⟨4, 0, .shared, bytes [8, 9], true⟩,
       ⟨5, 0, .shared, bytes [11, 12, 13], true⟩]
    match (Trusted.MirSemantics.getElem? bodies id).bind
        (fun b => Trusted.MirSemantics.getElem? b.locals 1) with
    | some (.ref .shared range) =>
      let data := encode range (endpoints fixed reversed)
      ⟨[.ptr (ptr 3)], ⟨⟨3, 3, .shared, data, true⟩ :: extra⟩⟩
    | _ => ⟨[], ⟨[]⟩⟩

private def uninitialized := Val.adtVal 0 (.tuple [])
private def root := Val.adtVal 1 (.tuple [.tuple [
  .scalar ⟨.i32, false, 1⟩, .scalar ⟨.i32, false, 2⟩, .scalar ⟨.i8, false, 0⟩]])
private def manager := Val.bytes (List.replicate 8 (.init 7 none))

private abbrev Ends := (Nat × List AllocByte) × (Nat × List AllocByte)

private noncomputable def view (cm : CallerMemory) :
    Val → Option (Nat × List AllocByte)
  | .adtVal 2 (.tuple []) => some (2, [])
  | .adtVal i (.tuple [.vec p cap n]) => do
    let .ok () := vecValidInMem (entryMemoryWithCaller cm) true
        ⟨.int .i8 false, p, cap, n⟩ | none
    let a ← findAllocation (← p.allocId) cm.allocations
    some (i, (a.bytes.drop p.offsetBytes.toNat).take n.toNat)
  | _ => none

private noncomputable def limits (id : Nat) (fixed full rev : Bool) :
    Option Ends := do
  let .returned ⟨.tuple [lo, hi], cm⟩ ← invoke id (query id fixed full rev) 240 | none
  some (← view cm lo, ← view cm hi)

-- The cursor constructor calls encode_bounds and then from_bounds.
-- Check its header and the two independent cursor states as well.
private noncomputable def opened (id : Nat) (fixed full rev : Bool) :
    Option (Val × Ends × Val × Val × Bool) := do
  let q := query id fixed full rev
  let b ← Trusted.MirSemantics.getElem? Captured.program.bodies id
  let .enum e ← Trusted.MirSemantics.getElem? b.locals 4 | none
  let args := q.args ++ [root, manager, .enumVal e 0]
  let .returned ⟨.adtVal 0 (.tuple [.tuple
    [r, lo, hi, _, _, front, back, .bool err]]), cm⟩ ←
      invoke id { q with args } 800 | none
  some (r, (← view cm lo, ← view cm hi), front, back, err)

-- 257 precedes 1024 in the captured word order. The first bytes
-- alone would put those bounds in the opposite order.
private def words : Ends :=
  ((0, bytes [1, 1, 0, 0, 0, 0, 0, 0]), (1, bytes [0, 4, 0, 0, 0, 0, 0, 0]))
private def slices : Ends := ((0, bytes [8, 9]), (1, bytes [11, 12, 13]))
private def allKeys : Ends := ((2, []), (2, []))

example : limits 272 false false false = some slices := by redb_kernel_refl
example : limits 275 false true false = some allKeys := by redb_kernel_refl
example : limits 278 true false false = some words := by redb_kernel_refl
example : limits 281 true true false = some allKeys := by redb_kernel_refl

private def waiting (ends : Ends) := some (root, ends, uninitialized, uninitialized, false)
private def closed :=
  let exhausted := Val.adtVal 2 (.tuple [])
  some (uninitialized, allKeys, exhausted, exhausted, false)

example : opened 273 false false false = waiting slices := by redb_kernel_refl
example : opened 276 false true false = waiting allKeys := by redb_kernel_refl
example : opened 279 true false false = waiting words := by redb_kernel_refl
example : opened 282 true true false = waiting allKeys := by redb_kernel_refl
example : opened 273 false false true = closed := by redb_kernel_refl
example : opened 279 true false true = closed := by redb_kernel_refl

-- Keep the range slot but drop the end key's backing allocation.
-- Both evaluators must reject the dangling loan.
private noncomputable def missing : Except FaultKind Unit :=
  let q := query 272 false false false
  let bad : Query := ⟨q.args, ⟨q.callerMem.allocations.take 2⟩⟩
  let p := { Captured.program with entryDefId := 272 }
  if Nat.beq p.mirProfileVersion 2 then
    match initStateV2 p bad with
    | .error k => .error k
    | .ok _ => .ok ()
  else
    match initStateTbWith p progMeta bad with
    | .error k => .error k
    | .ok _ => .ok ()

example : missing = .error .undefined := by redb_kernel_refl

end EncodedCases
