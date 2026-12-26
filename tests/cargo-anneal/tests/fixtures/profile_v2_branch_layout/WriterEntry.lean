-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterFrame
import WriterRoots
import PageInputSpec
import Anneal.MirWp.V2Memory.Core

namespace WriterEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open WriterHeap WriterRoots CountRoots PageInput Spec TbTrace
open SharedHeap (Found Short)

variable {id t size : Nat} {s : StateTb} {cm : CallerMemory} {x : Heap}

theorem writable {a : Allocation} {m : MemoryState}
    (hit : findAllocation id m.allocations = some a)
    (mode : a.mutability = .mut) : WritableAlloc m id := by
  intro b found
  rw [CountRoots.miriFindAllocation_eq, hit] at found
  exact Option.some.inj found ▸ mode

theorem receiver (ty : MirTy)
    (mem : s.mem = entryMemoryWithCaller cm)
    (layout : tbPointeeSize ty none none = some size)
    (root : tbLookupRootTag id (regs cm).allocRootTags = some t)
    (found : Found s.mem id size)
    (writeOk : WritableAlloc s.mem id) :
    let h := initial cm
    let x := beginHeap h
    ∃ y, tbReborrowVal (x.apply s) (some 1) .fnEntry true (.ref .mut ty)
        (.ptr ⟨some id, 0, .isize⟩) (tag t) {} none [] [] =
        .ok (y.apply s, tag h.next) ∧
      Valid s.mem y ∧ Fork x y id .mutable (some 1) ∧
      y.tree.frames = [⟨1, [(id, h.next)]⟩] := by
  intro h x
  have good : Valid s.mem h := mem.symm ▸ valid cm
  have frame : x.tree.frames = [⟨1, []⟩] := by
    dsimp only [x, h, beginHeap, initial]
    rw [(regs_preserves cm).1]
  have path : x.path id = singleton t := by
    dsimp only [x, h, beginHeap, initial]
    rw [root]
    rfl
  have ok : WriterTree.Kind (x.path id) t .mutable := by
    rw [path]
    exact .inr ⟨rfl, rfl, fun _ r => r⟩
  let p : PtrVal := ⟨some id, 0, .isize⟩
  let ⟨y, effect, vy, forked⟩ :=
    fork (ptr := p) (frame := some 1) (mode := .fnEntry) (len := size)
      rules (beginFrame good).2 found ok (fun _ => writeOk) rfl
      (Nat.le_of_eq (Nat.zero_add size)) true
      (checkFrame good.frames) rfl rfl
  refine ⟨y, ?_, vy, forked, forked.register frame (fun _ f => nomatch f)⟩
  change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some len => tbReborrowOnePtr (x.apply s) (some 1) .fnEntry true .mutable
          false p (tag t) {} len) = _
  rw [layout]
  exact effect

abbrev byte := MirTy.int .i8 false
abbrev slice (mode : Mutability) := MirTy.ref mode (.slice byte)
abbrev ptr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

theorem input {xs : Bytes} {tags : List (Nat × Nat)}
    (ok : Valid s.mem x)
    (stack : x.tree.frames = [⟨1, tags⟩])
    (known : (x.path id).active t)
    (hit : findAllocation id s.mem.allocations =
      some ⟨id, 0, .shared, storage xs, true⟩)
    (small : xs.length < 9223372036854775808) :
    ∃ y, tbReborrowVal (x.apply s) (some 1) .fnEntry true (slice .shared)
        (.slicePtr (ptr id) (UInt64.ofNat xs.length)) (tag t) {} none [] [] =
        .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Fork x y id .shared (some 1) ∧
      y.tree.frames = [⟨1, tags ++ [(id, x.next)]⟩] := by
  have found : Found s.mem id xs.length :=
    ⟨_, (miriFindAllocation_eq id _).trans hit, rfl, List.length_map _⟩
  have check : miriCheckFrameOpt (some 1) x.tree.frames = .ok () := by
    rw [stack]
    exact checkFrame (fun _ f => nomatch f)
  let ⟨y, step, vy, forked⟩ :=
    fork (mode := .fnEntry) (kind := .shared) (ptr := ptr id)
      (len := xs.length) rules ok found (.inl ⟨rfl, known⟩)
      (fun e => nomatch e) rfl (Nat.le_of_eq (Nat.zero_add _)) true check rfl rfl
  refine ⟨y, ?_, vy, forked, forked.register stack (fun _ f => nomatch f)⟩
  change (match tbPointeeSize (.slice byte)
      (some (UInt64.ofNat xs.length).toNat) none with
      | none => Except.error FaultKind.unsupported
      | some len => tbReborrowOnePtr (x.apply s) (some 1) .fnEntry true .shared
          false (ptr id) (tag t) {} len) = _
  have len : tbPointeeSize (.slice byte) (some (UInt64.ofNat xs.length).toNat)
      none = some xs.length := by
    rw [toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide))]
    change some (xs.length * 1) = _
    rw [Nat.mul_one]
  rw [len]
  exact step

end WriterEntry
