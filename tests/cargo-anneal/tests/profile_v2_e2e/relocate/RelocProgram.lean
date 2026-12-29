-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocProgramSpec

namespace Reloc.NativeView

private theorem calls0Seq : calls0 MoveSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls1Seq : calls1 MoveSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls2Seq : calls2 MoveSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls3Seq : calls3 MoveSeq.program :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem instances0Seq : instances0 MoveSeq.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances1Seq : instances1 MoveSeq.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances2Seq : instances2 MoveSeq.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances3Seq : instances3 MoveSeq.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem linkSeq : Linked MoveSeq.program 2 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, calls0Seq, calls1Seq, calls2Seq, calls3Seq,
    instances0Seq, instances1Seq, instances2Seq, instances3Seq⟩

private theorem calls0Mir : calls0 MoveMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls1Mir : calls1 MoveMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls2Mir : calls2 MoveMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calls3Mir : calls3 MoveMir.program :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem instances0Mir : instances0 MoveMir.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances1Mir : instances1 MoveMir.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances2Mir : instances2 MoveMir.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem instances3Mir : instances3 MoveMir.program := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals rfl

private theorem linkMir : Linked MoveMir.program 3 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, calls0Mir, calls1Mir, calls2Mir, calls3Mir,
    instances0Mir, instances1Mir, instances2Mir, instances3Mir⟩

theorem both : Both :=
  ⟨linkSeq, linkMir, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- The result type of both fixed_width calls is Option<usize>.
-- In particular its shape cannot rule out a swapped implementation.
theorem rejectOtherWidth :
    ¬Native.named sites.release Input.typedWord.blocks.length MoveMir.program 5
      (fun id => sourceName (if id = 29 then 26 else id))
      Input.typedWord.symbols := by
  intro eq
  have bad := congrArg
    (fun xs : List (Option String) => xs[3]?.join.map String.utf8ByteSize) eq
  exact (by decide : ¬(some 34 : Option Nat) = some 36) bad

-- Keep both edges of the actual typed call. Change only which field
-- of which local the second release consumes, or the service it calls.
private def tailAt (slot field service : Nat) : Option (Native.Exit Site) := do
  let blocks := MoveMir.body_5.basicBlocks
  let a ← blocks[14]?
  let b ← blocks[23]?
  let [.assign destination (.use (.move ⟨_, [.field _ ty]⟩))] := b.statements | none
  let .call _ args dst next unwind := b.terminator | none
  let replace := { b with
    statements := [.assign destination (.use (.move ⟨slot, [.field field ty]⟩))]
    terminator := .call service args dst next unwind }
  let f : Native.Frame Site :=
    ⟨sites, blocks.set 23 replace, Input.typedWord.blocks.length,
      Native.countLocals Input.typedWord.types, none⟩
  return (← f.decode 14 a.statements a.terminator).2

private def ownerAt (service : Nat) : Option (Native.Exit Site) := do
  let blocks := MoveSeq.body_1.basicBlocks
  let b ← blocks[55]?
  let .call _ args dst next unwind := b.terminator | none
  let f : Native.Frame Site :=
    ⟨sites, blocks, Input.helper.blocks.length,
      Native.countLocals Input.helper.types, none⟩
  return (← f.decode 55 b.statements (.call service args dst next unwind)).2

private def detail : Option (Native.Exit Site) → List Nat
  | some (.release (.move _ (.send _ _
      (.move (.original ⟨i, [.field j]⟩) (.send f _ _))))) => [i, j, f]
  | some (.release (.send f _ _)) => [f]
  | _ => []

theorem rejectOtherRelease :
    tailAt 3 2 88 = some (.release (releases Input.typedWord.types ⟨3, []⟩ 15)) ∧
    tailAt 3 2 88 ≠ tailAt 3 0 88 ∧ tailAt 3 2 88 ≠ tailAt 1 2 88 ∧
    tailAt 3 2 88 ≠ tailAt 3 2 28 ∧
    ownerAt 22 = some (.release (.send 22 (.original ⟨15, []⟩) (.done 56))) ∧
    ownerAt 22 ≠ ownerAt 23 := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_⟩
  · exact fun h => (by decide : [3, 2, 88] ≠ [3, 0, 88]) (congrArg detail h)
  · exact fun h => (by decide : [3, 2, 88] ≠ [1, 2, 88]) (congrArg detail h)
  · exact fun h => (by decide : [3, 2, 88] ≠ [3, 2, 28]) (congrArg detail h)
  · exact fun h => (by decide : [22] ≠ [23]) (congrArg detail h)

-- Moving the original receiver deinitializes it. An auxiliary destination
-- cannot hide that move at an ordinary exit.
private def ordinary : Native.Frame Site := ⟨sites, [], 1, 2, none⟩

private def steal : Trusted.MirAst.StatementKind :=
  .assign ⟨2, []⟩ (.use (.move ⟨1, []⟩))

theorem noDiscardedMove :
    ordinary.decode 0 [] .return_ = some ([], .done) ∧
    ordinary.decode 0 [] (.goto 0) = some ([], .jump 0) ∧
    ordinary.decode 0 [steal] .return_ = none ∧
    ordinary.decode 0 [steal] (.goto 0) = none ∧
    Native.code 2 [steal] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Reloc.NativeView
