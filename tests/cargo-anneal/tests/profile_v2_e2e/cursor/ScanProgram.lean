-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanWordsSeq
import ScanSlicesSeq
import ScanWordsMir
import ScanSlicesMir

namespace Scan.NativeView

private theorem calls0Seq : calls0 RangeSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls1Seq : calls1 RangeSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls2Seq : calls2 RangeSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls3Seq : calls3 RangeSeq.program :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem linkSeq : Linked RangeSeq.program 2 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, calls0Seq, calls1Seq, calls2Seq, calls3Seq,
    instances0Seq, instances1Seq, instances2Seq, instances3Seq,
    instances4Seq, instances5Seq, instances6Seq, instances7Seq,
    instances8Seq, instances9Seq, instances10Seq, instances11Seq,
    instances12Seq, instances13Seq, instances14Seq, instances15Seq,
    instances16Seq, instances17Seq, instances18Seq, instances19Seq,
    instances20Seq, instances21Seq⟩

private theorem calls0Mir : calls0 RangeMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls1Mir : calls1 RangeMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls2Mir : calls2 RangeMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls3Mir : calls3 RangeMir.program :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem linkMir : Linked RangeMir.program 3 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, calls0Mir, calls1Mir, calls2Mir, calls3Mir,
    instances0Mir, instances1Mir, instances2Mir, instances3Mir,
    instances4Mir, instances5Mir, instances6Mir, instances7Mir,
    instances8Mir, instances9Mir, instances10Mir, instances11Mir,
    instances12Mir, instances13Mir, instances14Mir, instances15Mir,
    instances16Mir, instances17Mir, instances18Mir, instances19Mir,
    instances20Mir, instances21Mir⟩

theorem both : Both := ⟨linkSeq, linkMir⟩

-- bounds_are_empty compares representations of keys. Substituting
-- lexicographic comparison for numeric order can reverse 255 and 256.
theorem rejectOtherComparison :
    ¬Native.named sites.release Mir.words53.blocks.length RangeSeq.program 90
      (fun id => sourceName 90 (if id = 108 then 107 else id))
      Mir.words53.targets := by
  intro eq
  have bad := congrArg
    (fun xs : List (Option String) => xs[0]?.join.map String.utf8ByteSize) eq
  exact (by decide : ¬(some 28 : Option Nat) = some 30) bad

-- Closing either end of the range first inspects its own option.
-- Keep the rest of the MIR, including both successor labels, fixed.
private def endField (field : Nat) : Option (Native.Exit Site) := do
  let bs := RangeMir.body_53.basicBlocks
  let b ← bs[0]?
  let .assign d (.discriminant ⟨i, [.deref, .field _ ty]⟩) :: rest :=
    b.statements.reverse | none
  let xs := .assign d (.discriminant ⟨i, [.deref, .field field ty]⟩) :: rest
  let f : Native.Frame Site :=
    ⟨sites, bs, Mir.slices35.blocks.length, Native.countLocals Mir.slices35.types, none⟩
  return (← f.decode 0 xs.reverse b.terminator).2

private def sourceField : Option (Native.Exit Site) → Option Nat
  | some (.release (.someCase (.original ⟨_, [.deref, .field i]⟩) _ _)) => some i
  | _ => none

theorem endpointsDiffer :
    endField 5 = some (.release (releases .close ⟨1, [.deref, .field 5]⟩ true 1)) ∧
    endField 5 ≠ endField 6 :=
  ⟨rfl, fun h => (by decide : some 5 ≠ some 6) (congrArg sourceField h)⟩

-- A callback shim must consume every extra move. An earlier move to
-- another hidden local used to be invisible to the suffix comparison.
private def unpacks (extra : List Trusted.MirAst.StatementKind) :=
  Native.unpack 3 (extra ++
    [.assign ⟨3, []⟩ (.use (.move ⟨1, []⟩)),
     .assign ⟨4, []⟩ (.ref .shared ⟨3, [.deref]⟩),
     .assign ⟨5, []⟩ (.use (.move ⟨2, [.field 0 .unit]⟩))])
    [.move ⟨4, []⟩, .move ⟨5, []⟩]

theorem exactShim :
    unpacks [] = some [.move ⟨1, []⟩, .move ⟨2, []⟩] ∧
    unpacks [.assign ⟨6, []⟩ (.use (.move ⟨1, []⟩))] = none :=
  ⟨rfl, rfl⟩

-- The three checks exercise information that the projection might
-- otherwise lose when matching the two views of a cursor call.
theorem storageSlots :
    Native.code 3 [.storageDead 1, .storageLive 2] = some [.dead 1, .live 2] ∧
    statements .compare [.dead 2, .live 41, .live 1] = [.dead 2, .nop, .live 1] :=
  ⟨rfl, rfl⟩

theorem iteratorKinds :
    core .rangeIntoIter = some .rangeIntoIter ∧
    core .sliceIntoIter = some .zipIntoIter :=
  ⟨rfl, rfl⟩

private def seekArgs (slot : Nat) : Option Nat := do
  let b ← Mir.seekCode[1]?
  let exit := Term.call (.invoke .seekBody) [.move ⟨6, []⟩, .move ⟨slot, []⟩] 5 2
  let .call _ xs _ _ := (block .seek ⟨b.statements, exit⟩).2 | none
  some xs.length

theorem callbackTuple :
    seekArgs 14 = some 1 ∧ seekArgs 12 = some 2 :=
  ⟨rfl, rfl⟩

end Scan.NativeView
