-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec
import WriteProfiles
import LookupEntry

namespace Update
open Trusted.MirAst
open Spec Dispatch TreeFlow

private theorem word0 : closureSlice WordProgram.program wordSlots 0 := by
  rfl
private theorem word6 : closureSlice WordProgram.program wordSlots 6 := by
  rfl
private theorem word12 : closureSlice WordProgram.program wordSlots 12 := by
  rfl
private theorem word18 : closureSlice WordProgram.program wordSlots 18 := by
  rfl
private theorem word24 : closureSlice WordProgram.program wordSlots 24 := by
  rfl
private theorem word30 : closureSlice WordProgram.program wordSlots 30 := by
  rfl
private theorem word36 : closureSlice WordProgram.program wordSlots 36 := by
  rfl
private theorem word42 : closureSlice WordProgram.program wordSlots 42 := by
  rfl
private theorem word48 : closureSlice WordProgram.program wordSlots 48 := by
  rfl
private theorem word54 : closureSlice WordProgram.program wordSlots 54 := by
  rfl
private theorem word60 : closureSlice WordProgram.program wordSlots 60 := by
  rfl
private theorem word66 : closureSlice WordProgram.program wordSlots 66 := by
  rfl
private theorem word72 : closureSlice WordProgram.program wordSlots 72 := by
  rfl
private theorem word78 : closureSlice WordProgram.program wordSlots 78 := by
  rfl
private theorem word84 : closureSlice WordProgram.program wordSlots 84 := by
  rfl
private theorem word90 : closureSlice WordProgram.program wordSlots 90 := by
  rfl
private theorem word96 : closureSlice WordProgram.program wordSlots 96 := by
  rfl
private theorem word102 : closureSlice WordProgram.program wordSlots 102 := by
  rfl
private theorem word108 : closureSlice WordProgram.program wordSlots 108 := by
  rfl
private theorem word114 : closureSlice WordProgram.program wordSlots 114 := by
  rfl
private theorem word120 : closureSlice WordProgram.program wordSlots 120 := by
  rfl
private theorem word126 : closureSlice WordProgram.program wordSlots 126 := by
  rfl
private theorem word132 : closureSlice WordProgram.program wordSlots 132 := by
  rfl
private theorem word138 : closureSlice WordProgram.program wordSlots 138 := by
  rfl
private theorem word144 : closureSlice WordProgram.program wordSlots 144 := by
  rfl
private theorem word150 : closureSlice WordProgram.program wordSlots 150 := by
  rfl
private theorem word156 : closureSlice WordProgram.program wordSlots 156 := by
  rfl
private theorem word162 : closureSlice WordProgram.program wordSlots 162 := by
  rfl
private theorem word168 : closureSlice WordProgram.program wordSlots 168 := by
  rfl
private theorem word174 : closureSlice WordProgram.program wordSlots 174 := by
  rfl
private theorem word180 : closureSlice WordProgram.program wordSlots 180 := by
  rfl
private theorem word186 : closureSlice WordProgram.program wordSlots 186 := by
  rfl
private theorem word192 : closureSlice WordProgram.program wordSlots 192 := by
  rfl

private theorem wordWhole85 :
    Complete wordSlots WordProgram.body_85 WriteSeq.body_111 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem wordLong85 : longBody WordProgram.program wordSlots 85 :=
  ⟨WordProgram.body_85, WriteSeq.body_111, rfl, rfl, wordWhole85⟩

private theorem wordWhole86 :
    Complete wordSlots WordProgram.body_86 WriteSeq.body_136 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem wordLong86 : longBody WordProgram.program wordSlots 86 :=
  ⟨WordProgram.body_86, WriteSeq.body_136, rfl, rfl, wordWhole86⟩

private theorem wordWhole180 :
    Complete wordSlots WordProgram.body_180 WriteSeq.body_197 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem wordLong180 : longBody WordProgram.program wordSlots 180 :=
  ⟨WordProgram.body_180, WriteSeq.body_197, rfl, rfl, wordWhole180⟩

private theorem wordWhole183 :
    Complete wordSlots WordProgram.body_183 WriteSeq.body_137 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem wordLong183 : longBody WordProgram.program wordSlots 183 :=
  ⟨WordProgram.body_183, WriteSeq.body_137, rfl, rfl, wordWhole183⟩

private theorem wordWhole189 :
    Complete wordSlots WordProgram.body_189 WriteSeq.body_196 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem wordLong189 : longBody WordProgram.program wordSlots 189 :=
  ⟨WordProgram.body_189, WriteSeq.body_196, rfl, rfl, wordWhole189⟩

private theorem wordMatch : Matched WordProgram.program wordSlots :=
  ⟨rfl, rfl, word0, word6, word12, word18, word24,
   word30, word36, word42, word48, word54, word60, word66,
   word72, word78, word84, word90, word96, word102, word108,
   word114, word120, word126, word132, word138, word144, word150,
   word156, word162, word168, word174, word180, word186, word192,
   wordLong85, wordLong86, wordLong180, wordLong183, wordLong189⟩

private theorem byte0 : closureSlice ByteProgram.program byteSlots 0 := by
  rfl
private theorem byte6 : closureSlice ByteProgram.program byteSlots 6 := by
  rfl
private theorem byte12 : closureSlice ByteProgram.program byteSlots 12 := by
  rfl
private theorem byte18 : closureSlice ByteProgram.program byteSlots 18 := by
  rfl
private theorem byte24 : closureSlice ByteProgram.program byteSlots 24 := by
  rfl
private theorem byte30 : closureSlice ByteProgram.program byteSlots 30 := by
  rfl
private theorem byte36 : closureSlice ByteProgram.program byteSlots 36 := by
  rfl
private theorem byte42 : closureSlice ByteProgram.program byteSlots 42 := by
  rfl
private theorem byte48 : closureSlice ByteProgram.program byteSlots 48 := by
  rfl
private theorem byte54 : closureSlice ByteProgram.program byteSlots 54 := by
  rfl
private theorem byte60 : closureSlice ByteProgram.program byteSlots 60 := by
  rfl
private theorem byte66 : closureSlice ByteProgram.program byteSlots 66 := by
  rfl
private theorem byte72 : closureSlice ByteProgram.program byteSlots 72 := by
  rfl
private theorem byte78 : closureSlice ByteProgram.program byteSlots 78 := by
  rfl
private theorem byte84 : closureSlice ByteProgram.program byteSlots 84 := by
  rfl
private theorem byte90 : closureSlice ByteProgram.program byteSlots 90 := by
  rfl
private theorem byte96 : closureSlice ByteProgram.program byteSlots 96 := by
  rfl
private theorem byte102 : closureSlice ByteProgram.program byteSlots 102 := by
  rfl
private theorem byte108 : closureSlice ByteProgram.program byteSlots 108 := by
  rfl
private theorem byte114 : closureSlice ByteProgram.program byteSlots 114 := by
  rfl
private theorem byte120 : closureSlice ByteProgram.program byteSlots 120 := by
  rfl
private theorem byte126 : closureSlice ByteProgram.program byteSlots 126 := by
  rfl
private theorem byte132 : closureSlice ByteProgram.program byteSlots 132 := by
  rfl
private theorem byte138 : closureSlice ByteProgram.program byteSlots 138 := by
  rfl
private theorem byte144 : closureSlice ByteProgram.program byteSlots 144 := by
  rfl
private theorem byte150 : closureSlice ByteProgram.program byteSlots 150 := by
  rfl
private theorem byte156 : closureSlice ByteProgram.program byteSlots 156 := by
  rfl
private theorem byte162 : closureSlice ByteProgram.program byteSlots 162 := by
  rfl
private theorem byte168 : closureSlice ByteProgram.program byteSlots 168 := by
  rfl
private theorem byte174 : closureSlice ByteProgram.program byteSlots 174 := by
  rfl
private theorem byte180 : closureSlice ByteProgram.program byteSlots 180 := by
  rfl
private theorem byte186 : closureSlice ByteProgram.program byteSlots 186 := by
  rfl
private theorem byte192 : closureSlice ByteProgram.program byteSlots 192 := by
  rfl

private theorem byteWhole85 :
    Complete byteSlots ByteProgram.body_85 WriteSeq.body_111 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem byteLong85 : longBody ByteProgram.program byteSlots 85 :=
  ⟨ByteProgram.body_85, WriteSeq.body_111, rfl, rfl, byteWhole85⟩

private theorem byteWhole86 :
    Complete byteSlots ByteProgram.body_86 WriteSeq.body_136 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem byteLong86 : longBody ByteProgram.program byteSlots 86 :=
  ⟨ByteProgram.body_86, WriteSeq.body_136, rfl, rfl, byteWhole86⟩

private theorem byteWhole180 :
    Complete byteSlots ByteProgram.body_180 WriteSeq.body_193 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem byteLong180 : longBody ByteProgram.program byteSlots 180 :=
  ⟨ByteProgram.body_180, WriteSeq.body_193, rfl, rfl, byteWhole180⟩

private theorem byteWhole183 :
    Complete byteSlots ByteProgram.body_183 WriteSeq.body_99 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem byteLong183 : longBody ByteProgram.program byteSlots 183 :=
  ⟨ByteProgram.body_183, WriteSeq.body_99, rfl, rfl, byteWhole183⟩

private theorem byteWhole189 :
    Complete byteSlots ByteProgram.body_189 WriteSeq.body_191 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

private theorem byteLong189 : longBody ByteProgram.program byteSlots 189 :=
  ⟨ByteProgram.body_189, WriteSeq.body_191, rfl, rfl, byteWhole189⟩

private theorem byteMatch : Matched ByteProgram.program byteSlots :=
  ⟨rfl, rfl, byte0, byte6, byte12, byte18, byte24,
   byte30, byte36, byte42, byte48, byte54, byte60, byte66,
   byte72, byte78, byte84, byte90, byte96, byte102, byte108,
   byte114, byte120, byte126, byte132, byte138, byte144, byte150,
   byte156, byte162, byte168, byte174, byte180, byte186, byte192,
   byteLong85, byteLong86, byteLong180, byteLong183, byteLong189⟩

private def changedEdge (b : BasicBlock) : BasicBlock :=
  match b.terminator with
  | .callVia .boolThen i args place (some k) u =>
    { b with terminator := .callVia .boolThen i args place (some (k + 1)) u }
  | _ => b

theorem rejectOtherContinuation :
    frames id WriteMir.body_193 ≠ frames tbOp { WriteSeq.body_193 with
      basicBlocks := WriteSeq.body_193.basicBlocks.map changedEdge } := by
  intro eq
  have bad := congrArg (fun xs => (xs[55]?).map fun b => match b.2.2 with
    | .callVia .boolThen _ _ _ k _ => k
    | _ => none) eq
  change some (some 56) = some (some 57) at bad
  cases bad

theorem matched : Recursive :=
  ⟨rfl, rfl, wordMatch, byteMatch, CodeCheck.profiles⟩

theorem controllers : Controllers :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem editSeq :
    Dispatch.Embedded editSlots [6, 7, 19, 20] GetSeq.program WriteSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem editMir :
    Dispatch.Embedded editSlots [6, 7, 19, 20] GetMir.program WriteMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readers : Readers :=
  ⟨⟨editSeq, editMir⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem code : Code :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Dispatch.agree rfl, matched, controllers, readers⟩

theorem setup (fixed : Bool) (c : Config) (before : Data) :
    Setup fixed c before := by
  refine ⟨.jump rfl (.done rfl rfl), ?_, .done rfl rfl⟩
  cases fixed <;> exact .call rfl (.done rfl rfl)

theorem encoded {fixed k} (ok : Point.typed fixed k) : Encoded fixed k := by
  have read := Point.encode ok
  cases fixed <;> exact read

theorem insert {fixed k v} (key : Point.typed fixed k)
    (value : Point.typed fixed v) (c : Config) (i : Nat) (xs : List Data) (prior : Data) :
    Inserted fixed c (.tagged i xs) k v prior := by
  refine ⟨setup fixed c (.tagged i xs), encoded key, encoded value, ?_, ?_, ?_⟩
  · cases fixed <;>
      exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.jump rfl (.done rfl rfl)))))))
  · cases fixed <;> exact .done rfl rfl
  · cases fixed <;>
      exact .call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.jump rfl (.call rfl (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.done rfl rfl)))))))))))

theorem remove {fixed k} (key : Point.typed fixed k)
    (c : Config) (i : Nat) (xs : List Data) (prior : Data) : Removed fixed c (.tagged i xs) k prior := by
  refine ⟨setup fixed c (.tagged i xs), encoded key, ?_, ?_⟩
  · cases fixed <;>
      exact .call rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))
  · cases fixed <;>
      exact .call rfl (.call rfl (.jump rfl (.call rfl
        (.call rfl (.done rfl rfl)))))

theorem emptyCount (fixed : Bool) : Count fixed absent 0 := by
  left
  refine ⟨rfl, rfl, ?_⟩
  cases fixed <;> exact .jump rfl (.done rfl rfl)

theorem count (fixed : Bool) (p : Page) (sum n : Nat) :
    Count fixed (present (header p sum n)) n := by
  right
  refine ⟨p, sum, rfl, ?_, ?_⟩
  · cases fixed <;> exact .done rfl rfl
  · intro cached
    cases fixed <;> exact .call rfl (.done rfl rfl)

end Update
