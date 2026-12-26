-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafOffset
import WriterLive
import LeafIncrement
import WriterArray

namespace LeafTable
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)
open LeafOffset

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

-- Locals 80 and 144 hold the destination of the four-byte copy. Their
-- neighbors still point to the subrange returned by the indexing call.
abbrev borrowed (c : Field) (d : Data) (a : Entry) (rest : Slots) :=
  let r := slot (part (off c d) 4)
  address c d a ([slot .unit, r, r] ++ (dead 6 ++ (blank :: rest)))

abbrev localTags (c : Field) (d : Data) (t u : Nat) :=
  let first := [TbTagVal.none, tag 5, tag 6, tag 7]
  let last := pick c [tag 2, .none, .none, .none]
    [keyTag d, tag 2, tag 2, .none]
  first ++ (plain (pick c 76 140) ++
    (tag t :: tag u :: (plain (pick c 95 31) ++ last ++ plain 4)))

abbrev starting (c : Field) (d : Data) (a : Entry) :=
  borrowed c d a (dead 10 ++ (blank :: suffix c d (pointer d)))

theorem index (c : Field) (h : Running d (some a) (page c d a) s x)
    (tip : (x.path 1).tip = 2) (p : Plan d a) (var : c.width d = none)
    (next : ∀ y t u, Running d (some a) (page c d a) s y → Owner y t →
      LeafPlan.run d a s y (pick c 33 66) 3
        (starting c d a) (localTags c d t u)) :
    loaded c d a s x := by
  have bound := tableBound c p var
  have stop : off c d + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide)
  have startOff := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have pageRef := LeafSlice.pageRef h.ready h.backing h.length
  let us := fun u => (tagList c d (tag 2)).set (pick c 81 145) (tag u)
  cases c
  all_goals
    refine steps 4 rfl ?_
    refine LeafSlice.copy h.ready (h.live tip) pageRef rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y valid grows
    have hy := h.extend valid grows
    refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
      (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z hz whole
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok startOff) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok startOff) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add startOff (by decide) stop)) (pair_ok stop) rfl rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok stop) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange startOff stop rfl rfl) rfl rfl rfl ?_
    refine steps 2 rfl ?_
    refine hz.index (us := us) whole bound rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ?_
    intro w u hw range
    refine hw.reborrow range bound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro b hb dest
    exact steps 2 rfl (next b w.next u hb dest)

end LeafTable

namespace LeafLength
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)
open LeafOffset
open LeafTable

-- At block 35 (or 68), the checked sum is about to be narrowed to u32.
abbrev limitSlots (c : Field) (d : Data) (a : Entry) :=
  borrowed c d a (List.replicate 6 blank ++ (slot (word (stop c d a)) ::
    (dead 3 ++ (blank :: suffix c d (pointer d)))))

abbrev summed (c : Field) (d : Data) (a : Entry) (s : StateTb) (x : Heap)
    (t u : Nat) :=
  LeafPlan.run d a s x (pick c 35 68) 3 (limitSlots c d a) (localTags c d t u)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u : Nat}

abbrev liveSlots (c : Field) (d : Data) (a : Entry) (n : Nat) :=
  borrowed c d a (List.replicate n blank ++
    (dead (10 - n) ++ (blank :: suffix c d (pointer d))))

theorem activate (c : Field)
    (next : LeafPlan.run d a s x (pick c 33 66) 11
      (liveSlots c d a 8) (localTags c d t u)) :
    LeafPlan.run d a s x (pick c 33 66) 3
      (starting c d a) (localTags c d t u) := by
  let chunk := fun n => atFrame s {id := 1} x 1 (pick c 33 66) (3 + n)
    (liveSlots c d a n) (localTags c d t u)
  cases c
  all_goals
    refine steps 2 (t := chunk 2) rfl ?_
    refine steps 2 (t := chunk 4) rfl ?_
    refine steps 2 (t := chunk 6) rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

abbrev lengths (c : Field) (d : Data) (a : Entry) :=
  borrowed c d a (List.replicate 7 blank ++
    ([slot (word (pos c d)), slot (word (input c a).length), blank,
      blank] ++ suffix c d (pointer d)))

abbrev pending (c : Field) (d : Data) (a : Entry) :=
  borrowed c d a (List.replicate 7 blank ++
    ([slot (word (pos c d)), slot (word (input c a).length), .dead,
      .partialTuple [some (word (stop c d a)), none]] ++ suffix c d (pointer d)))

theorem unpack (c : Field)
    (last : stop c d a < 2 ^ 64)
    (next : summed c d a s x t u) :
    LeafPlan.run d a s x (pick c 35 68) 0
      (pending c d a) (localTags c d t u) := by
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (LeafIncrement.moveSum rfl rfl rfl) (word_ok last)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

theorem plus (c : Field)
    (last : pos c d + (input c a).length < 2 ^ 64)
    (next : summed c d a s x t u) :
    LeafPlan.run d a s x (pick c 34 67) 0
      (lengths c d a) (localTags c d t u) := by
  have first := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) last
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) last
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add first size last)) (pair_ok last)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine LeafIncrement.pass rfl rfl rfl rfl rfl rfl rfl ?_
    exact unpack _ last next

abbrev obtaining (c : Field) (d : Data) (a : Entry) :=
  borrowed c d a (List.replicate 7 blank ++
    ([slot (word (pos c d)), blank, blank, blank] ++ suffix c d (pointer d)))

theorem prepare (c : Field)
    (first : pos c d < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 33 66) 14
      (obtaining c d a) (localTags c d t u)) :
    LeafPlan.run d a s x (pick c 33 66) 3
      (starting c d a) (localTags c d t u) := by
  refine activate c ?_
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok first)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

end LeafLength

namespace LeafLength
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)
open LeafOffset
open LeafTable

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u : Nat}

abbrev source (c : Field) (d : Data) (a : Entry) :=
  let r := slot (arg (LeafArgument.id c) (input c a))
  borrowed c d a (List.replicate 7 blank ++
    ([slot (word (pos c d)), blank, r, blank] ++ suffix c d (pointer d)))

private theorem readLength (c : Field)
    (hz : Running d (some a) (page c d a) s x) (owner : Owner x t)
    {q : Nat} (reader : (x.path (LeafArgument.id c)).reader q)
    (last : pos c d + (input c a).length < 2 ^ 64)
    (fit : (input c a).length < 9223372036854775808)
    (next : ∀ y, Running d (some a) (page c d a) s y → Owner y t →
      summed c d a s y t u) :
    LeafPlan.run d a s x (pick c 33 66) 15
      (source c d a) ((localTags c d t u).set (pick c 98 162) (tag q)) := by
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) last
  let field := c
  cases c
  all_goals
    refine WriterSteps.call (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
      (LeafArgument.length hz field fit reader _) (word_ok size)
      (LeafSlice.putLive rfl rfl) ?_
    intro w ok growth
    exact plus field last
      (next w (hz.extend ok growth) (owner.extend growth))

theorem measure (c : Field) (h : Running d (some a) (page c d a) s x)
    (owner : Owner x t) (p : Plan d a) (var : c.width d = none)
    (next : ∀ y, Running d (some a) (page c d a) s y → Owner y t →
      summed c d a s y t u) :
    LeafPlan.run d a s x (pick c 33 66) 3
      (starting c d a) (localTags c d t u) := by
  have last : pos c d + (input c a).length < 2 ^ 64 :=
    Nat.lt_trans (narrow c p var) (by decide)
  have first := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) last
  have fit := small c p
  refine prepare c first ?_
  let field := c
  cases c
  all_goals
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafArgument.borrow h field fit rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro z valid grew reader
    have hz := h.extend valid grew
    exact readLength field hz (owner.extend grew) reader last fit next

end LeafLength

namespace LeafEncode
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)
open LeafOffset
open LeafTable
open LeafLength

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u : Nat}

abbrev converting (c : Field) (d : Data) (a : Entry) (i : Nat) (val : Val) :=
  borrowed c d a (List.replicate i blank ++
    (slot val :: (dead (9 - i) ++ (blank :: suffix c d (pointer d)))))

abbrev encoded (c : Field) (d : Data) (a : Entry) :=
  converting c d a 3 (arrayVal (little 4 (stop c d a)))

private theorem convert (c : Field) (bound : stop c d a < 4294967296)
    (next : LeafPlan.run d a s x (pick c 36 69) 1
      (converting c d a 5 (WriterArray.success (stop c d a))) (localTags c d t u)) :
    summed c d a s x t u := by
  cases c
  all_goals
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
      (WriterArray.intTryFrom _ _ bound) rfl
      (WriterArray.success_ok bound) (LeafSlice.putLive rfl rfl) ?_
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

private theorem unwrap (c : Field) (bound : stop c d a < 4294967296)
    (next : LeafPlan.run d a s x (pick c 37 70) 1
      (converting c d a 4 (WriterArray.u32 (stop c d a))) (localTags c d t u)) :
    LeafPlan.run d a s x (pick c 36 69) 1
      (converting c d a 5 (WriterArray.success (stop c d a))) (localTags c d t u) := by
  cases c
  all_goals
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
      (WriterArray.resultUnwrap _ _ bound) rfl
      (WriterArray.u32_ok bound) (LeafSlice.putLive rfl rfl) ?_
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

private theorem toBytes (c : Field) (bound : stop c d a < 4294967296)
    (next : LeafPlan.run d a s x (pick c 38 71) 1
      (encoded c d a) (localTags c d t u)) :
    LeafPlan.run d a s x (pick c 37 70) 1
      (converting c d a 4 (WriterArray.u32 (stop c d a))) (localTags c d t u) := by
  cases c
  all_goals
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
      (WriterArray.intToLeBytes _ _ bound) rfl
      (WriterArray.array_ok _) (LeafSlice.putLive rfl rfl) ?_
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

theorem run (c : Field) (bound : stop c d a < 4294967296)
    (next : LeafPlan.run d a s x (pick c 38 71) 1
      (encoded c d a) (localTags c d t u)) :
    summed c d a s x t u :=
  convert c bound (unwrap c bound (toBytes c bound next))

end LeafEncode
