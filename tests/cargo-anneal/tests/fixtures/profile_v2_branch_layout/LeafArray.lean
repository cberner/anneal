-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafEncode

namespace LeafArray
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
open LeafEncode

abbrev bytes (c : Field) (d : Data) (a : Entry) := little 4 (stop c d a)
abbrev temp (c : Field) (d : Data) (a : Entry) (id : Nat) :=
  WriterSpill.allocation id ⟨4, 0⟩ (storage (bytes c d a))
abbrev ptr (id : Nat) := slot (.ptr (WriterSpill.pointer id))

abbrev holding (c : Field) (d : Data) (a : Entry) (id : Nat)
    (src thin : LocalSlot) :=
  borrowed c d a ([src, thin, ptr id, .indirect ⟨id, 0⟩] ++
    (dead 6 ++ (blank :: suffix c d (pointer d))))
abbrev refs (c : Field) (d : Data) (t u q : Nat) :=
  (localTags c d t u).set (pick c 91 155) (tag q)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u id root q : Nat}

theorem borrow (c : Field) (h : Running d (some a) (page c d a) s x)
    (owner : Owner x t)
    (next : ∀ y st,
      Running d (some a) (page c d a) st y
        [temp c d a s.mem.nextAllocId] →
      Held y st (temp c d a s.mem.nextAllocId) x.next →
      (y.path s.mem.nextAllocId).reader (x.next + 1) → Owner y t →
      LeafPlan.run d a st y (pick c 38 71) 2
        (holding c d a s.mem.nextAllocId blank blank)
        (refs c d t u (x.next + 1))) :
    LeafPlan.run d a s x (pick c 38 71) 1
      (encoded c d a) (localTags c d t u) := by
  have len : (bytes c d a).length = 4 := Tree.little_length _ _
  let st := WriterSpill.state s x.next ⟨4, 0⟩ (storage (bytes c d a))
  cases c
  all_goals
    refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y made
    exact next y st made.running made.held made.reader (made.owner owner)

theorem reborrow (c : Field)
    (h : Running d (some a) (page c d a) s x [temp c d a id])
    (owner : Owner x t) (held : Held x s (temp c d a id) root)
    (reader : (x.path id).reader q)
    (next : ∀ y, Running d (some a) (page c d a) s y [temp c d a id] →
      Owner y t → Held y s (temp c d a id) root →
      (y.path id).reader x.next →
      LeafPlan.run d a s y (pick c 38 71) 3
        (holding c d a id blank (ptr id))
        ((refs c d t u q).set (pick c 90 154) (tag x.next))) :
    LeafPlan.run d a s x (pick c 38 71) 2 (holding c d a id blank blank)
      (refs c d t u q) := by
  have len : (bytes c d a).length = 4 := Tree.little_length _ _
  cases c
  all_goals
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterArray.refDeref h.valid reader held.lookup len
        (by decide) (by decide) rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y valid grew fresh
    exact next y (h.extend valid grew) (owner.extend grew)
      (held.extend grew) fresh

abbrev wide (c : Field) (d : Data) (a : Entry) (id : Nat) :=
  holding c d a id (slot (.slicePtr (WriterSpill.pointer id) 4)) .dead

abbrev sourceTags (c : Field) (d : Data) (t u q v : Nat) :=
  (refs c d t u q).set (pick c 89 153) (tag v)

theorem cast (c : Field) {v : Nat}
    (h : Running d (some a) (page c d a) s x [temp c d a id])
    (owner : Owner x t) (held : Held x s (temp c d a id) root)
    (reader : (x.path id).reader v)
    (next : ∀ y, Running d (some a) (page c d a) s y [temp c d a id] →
      Owner y t → Held y s (temp c d a id) root →
      (y.path id).reader x.next →
      LeafPlan.run d a s y (pick c 38 71) 5
        (wide c d a id) (sourceTags c d t u q x.next)) :
    LeafPlan.run d a s x (pick c 38 71) 3
      (holding c d a id blank (ptr id))
      ((refs c d t u q).set (pick c 90 154) (tag v)) := by
  let ls := holding c d a id blank (ptr id)
  let ts := (refs c d t u q).set (pick c 90 154) (tag v)
  let st := atFrame s {id := 1} x 1 (pick c 38 71) 3 ls ts
  have len : (bytes c d a).length = 4 := Tree.little_length _ _
  let i := pick c 90 154
  let dst := pick c 89 153
  cases c
  all_goals
    let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
      (i := i) (dst := dst) (tys := body_1.locals) (ls := ls) (ts := ts)
      h.valid reader held.lookup len (by decide) (by decide)
        rfl rfl rfl st rfl
    refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl
      (next y (h.extend ok more) (owner.extend more) (held.extend more) fresh)

end LeafArray
