-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawPlace
import RawSlice
import RawPure
import WriterLive
import SharedSubslice
import WriterArray

namespace RawTarget
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop}

abbrev more : Site → Slots
  | .offset => dead 10 ++ [blank]
  | _ => dead 5

abbrev here (c : Site) (a : Args) (d : Data) (ls : Slots) :=
  slots c a d (ls ++ more c) (pointer d)
abbrev borrowed (c : Site) (a : Args) (d : Data) :=
  here c a d ([slot .unit, blank, blank, pointer d] ++ (dead 5 ++ [blank]))
abbrev whole (c : Site) (v : Nat) :=
  (tags c (tag 2)).set (dst c + 3) (tag v)

theorem borrow (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x) (eq : d.kind = kind c a)
    (tip : (x.path 1).tip = 2)
    (next : ∀ y v, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y v →
      run c post s y (pc c) (stmt c + 6) (borrowed c a d) (whole c v)) :
    before c a d post s x := by
  have pageRef := RawSlice.pageRef h.ready h.backing h.length
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine RawSlice.copy (mode := .mut) h.ready (h.live tip) pageRef rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (by rw [eq]; rfl) rfl rfl
      (LeafSlice.putLive rfl rfl) ?_
    intro y valid grows
    have hy := h.extend valid grows
    refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
      (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.putLive rfl rfl) ?_
    intro z hz full clear
    exact next z y.next hz ((k.extend grows).away clear) full

end RawTarget

namespace RawMeasure
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace RawTarget
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t : Nat}

abbrev prepared (c : Site) (a : Args) (d : Data) (value : LocalSlot) :=
  let start := wordAt (off c a)
  here c a d [slot .unit, blank, blank, pointer d, blank,
    start, blank, start, value, blank]

private abbrev started (c : Site) (a : Args) (d : Data) :=
  here c a d [slot .unit, blank, blank, pointer d, blank,
    wordAt (off c a), .dead, .dead, .dead, blank]

private theorem copyStart (c : Site) (a : Args) (d : Data)
    (fit : off c a < 2 ^ 64)
    (next : run c post s x (pc c) (stmt c + 9) (started c a d)
      (whole c t)) :
    run c post s x (pc c) (stmt c + 6) (borrowed c a d) (whole c t) := by
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok fit)
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact next

private theorem prepare (c : Site) (a : Args) (d : Data)
    (fit : off c a < 2 ^ 64)
    (next : run c post s x (pc c) (stmt c + 13) (prepared c a d blank)
      (whole c t)) :
    run c post s x (pc c) (stmt c + 9) (started c a d) (whole c t) := by
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok fit)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

theorem measure (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x) (eq : d.kind = kind c a)
    (tip : (x.path 1).tip = 2) (fit : off c a < 2 ^ 64)
    (next : ∀ y v, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y v →
      run c post s y (pc c + 1) 0 (prepared c a d (wordAt (len c)))
        (whole c v)) :
    before c a d post s x := by
  refine borrow c a h k eq tip ?_
  intro y v hy ky own
  refine copyStart c a d fit ?_
  refine prepare c a d fit ?_
  cases c
  all_goals
    first
    | refine RawPure.size (s := s) hy.valid rfl rfl rfl rfl rfl rfl
        (LeafSlice.putLive rfl rfl) ?_
      intro z valid grows
      exact next z v (hy.extend valid grows) (ky.extend grows) (own.extend grows)
    | exact steps 1 rfl (next y v hy ky own)

end RawMeasure

namespace RawRange
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace RawTarget RawMeasure
variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {t : Nat}

abbrev upper (c : Site) (a : Args) := off c a + len c

private abbrev pending (c : Site) (a : Args) (d : Data) :=
  let start := wordAt (off c a)
  here c a d [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, wordAt (len c), .partialTuple [some (word (upper c a)), none]]

private abbrev summed (c : Site) (a : Args) (d : Data) :=
  here c a d [slot .unit, blank, blank, pointer d, blank,
    wordAt (off c a), wordAt (upper c a), .dead, .dead, blank]

abbrev ranged (c : Site) (a : Args) (d : Data) :=
  let r := slot (.range (UInt64.ofNat (off c a)) (UInt64.ofNat (upper c a)))
  here c a d ([slot .unit, blank, blank, pointer d, r] ++ (dead 4 ++ [blank]))

private theorem sum (c : Site) (a : Args) (d : Data)
    (stop : upper c a < 2 ^ 64)
    (next : run c post s x (pc c + 2) 0 (pending c a d) (whole c t)) :
    run c post s x (pc c + 1) 0 (prepared c a d (wordAt (len c)))
      (whole c t) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add start size stop)) (pair_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact steps 1 rfl next

private theorem unpack (c : Site) (a : Args) (d : Data)
    (stop : upper c a < 2 ^ 64)
    (next : run c post s x (pc c + 2) 3 (summed c a d) (whole c t)) :
    run c post s x (pc c + 2) 0 (pending c a d) (whole c t) := by
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

theorem make (c : Site) (a : Args) (d : Data)
    (stop : upper c a < 2 ^ 64)
    (next : run c post s x (pc c + 2) 6 (ranged c a d) (whole c t)) :
    run c post s x (pc c + 1) 0 (prepared c a d (wordAt (len c)))
      (whole c t) := by
  refine sum c a d stop ?_
  refine unpack c a d stop ?_
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange start stop (TbTrace.moved rfl rfl rfl rfl)
        (TbTrace.moved rfl rfl rfl rfl)) rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

end RawRange

namespace RawDest
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace RawTarget RawMeasure
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat}

abbrev target (c : Site) (a : Args) := slot (part (off c a) (len c))
abbrev indexed (c : Site) (a : Args) (d : Data) :=
  here c a d ([slot .unit, blank, target c a, blank, blank] ++
    (dead 4 ++ [blank]))
abbrev rangeTags (c : Site) (v : Nat) :=
  (tags c (tag 2)).set (dst c + 2) (tag v)
abbrev both (c : Site) (t u : Nat) :=
  (rangeTags c t).set (dst c + 1) (tag u)
abbrev ready (c : Site) (a : Args) (d : Data) (ls : Slots) :=
  slots c a d ([slot .unit, target c a, target c a] ++
    (dead 6 ++ (blank :: ls))) (pointer d)

private theorem indexRange (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x)
    (full : Owner x t) (bound : off c a + len c ≤ page.length)
    (next : ∀ y v, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y v →
      run c post s y (pc c + 3) 0 (indexed c a d) (rangeTags c v)) :
    run c post s x (pc c + 2) 6 (RawRange.ranged c a d) (whole c t) := by
  let us := rangeTags c
  cases c
  all_goals
    refine h.index (us := us) full bound rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (TbTrace.argument rfl rfl rfl rfl
        (TbTrace.argument rfl rfl rfl rfl rfl)) rfl rfl rfl rfl
      (fun _ => LeafSlice.putLive rfl rfl) ?_
    intro y v hy dest grows
    exact next y v hy (k.keep grows) dest

private theorem reborrow (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x)
    (dest : Owner x t) (bound : off c a + len c ≤ page.length)
    (next : ∀ y u, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y u →
      run c post s y (pc c + 3) 3 (ready c a d (more c)) (both c t u)) :
    run c post s x (pc c + 3) 0 (indexed c a d) (rangeTags c t) := by
  cases c
  all_goals
    refine h.reborrow dest bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y hy own clear
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next y x.next hy (k.away clear) own

theorem prepare (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls)
    (k : Kept (index c a) ls s x) (eq : d.kind = kind c a)
    (tip : (x.path 1).tip = 2) (bound : off c a + len c ≤ page.length)
    (next : ∀ y t u, Running d (input c a) page s y ls →
      Kept (index c a) ls s y → Owner y u →
      run c post s y (pc c + 3) 3 (ready c a d (more c)) (both c t u)) :
    before c a d post s x := by
  have stop : off c a + len c < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  refine measure c a h k eq tip start ?_
  intro y v hy ky full
  refine RawRange.make c a d stop ?_
  refine indexRange c a hy ky full bound ?_
  intro z t hz kz dest
  exact reborrow c a hz kz dest bound (fun w => next w t)

end RawDest

namespace RawSource
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
open RawDest (both)
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat} {id root q : Nat}

abbrev left : Site → Slots
  | .offset => dead 6 ++ [blank]
  | _ => [.dead]

abbrev encoded (c : Site) (a : Args) (d : Data) :=
  RawDest.ready c a d ([blank, blank, blank, slot (arrayVal (bytes c a))] ++
    left c)

abbrev buffer (c : Site) (a : Args) (id : Nat) :=
  WriterSpill.allocation id ⟨len c, 0⟩ (storage (bytes c a))
abbrev ptr (id : Nat) := slot (.ptr (WriterSpill.pointer id))

abbrev holding (c : Site) (a : Args) (d : Data) (id : Nat)
    (src thin : LocalSlot) :=
  RawDest.ready c a d ([src, thin, ptr id, .indirect ⟨id, 0⟩] ++ left c)

abbrev refs (c : Site) (t u q : Nat) :=
  (both c t u).set (dst c + 12) (tag q)

theorem length (c : Site) (a : Args) : (bytes c a).length = len c := by
  cases c <;> rfl

-- The source array needs a distinct temporary even when the index
-- argument already resides in its own allocation.
theorem borrow (c : Site) (a : Args)
    (h : Running d (input c a) page s x ls) (k : Kept (index c a) ls s x)
    (owner : Owner x u)
    (next : ∀ y st,
      Running d (input c a) page st y (ls ++ [buffer c a s.mem.nextAllocId]) →
      Kept (index c a) ls st y →
      Held y st (buffer c a s.mem.nextAllocId) x.next →
      s.mem.nextAllocId < st.mem.nextAllocId →
      (y.path s.mem.nextAllocId).reader (x.next + 1) → Owner y u →
      run c post st y (tailBlock c - 1) 2
        (holding c a d s.mem.nextAllocId blank blank)
        (refs c t u (x.next + 1))) :
    run c post s x (tailBlock c - 1) 1 (encoded c a d) (both c t u) := by
  have count := length c a
  let st := WriterSpill.state s x.next ⟨len c, 0⟩ (storage (bytes c a))
  cases c
  all_goals
    refine h.hold (.array count) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y made
    exact next y st made.running (k.hold made) made.held (Nat.lt_succ_self _)
      made.reader (made.owner owner)

theorem reborrow (c : Site) (a : Args)
    (h : Running d (input c a) page s x (ls ++ [buffer c a id]))
    (k : Kept (index c a) ls s x)
    (owner : Owner x u) (held : Held x s (buffer c a id) root)
    (reader : (x.path id).reader q)
    (next : ∀ y,
      Running d (input c a) page s y (ls ++ [buffer c a id]) →
      Kept (index c a) ls s y → Owner y u → Held y s (buffer c a id) root →
      (y.path id).reader x.next →
      run c post s y (tailBlock c - 1) 3
        (holding c a d id blank (ptr id))
        ((refs c t u q).set (dst c + 11) (tag x.next))) :
    run c post s x (tailBlock c - 1) 2 (holding c a d id blank blank)
      (refs c t u q) := by
  have count := length c a
  cases c
  all_goals
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterArray.refDeref h.valid reader held.lookup count
        (by decide) (by decide) rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y valid grew fresh
    exact next y (h.extend valid grew) (k.extend grew) (owner.extend grew)
      (held.extend grew) fresh

end RawSource

namespace RawSource
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat} {id root q v : Nat}

abbrev wide (c : Site) (a : Args) (d : Data) (id : Nat) :=
  holding c a d id
    (slot (.slicePtr (WriterSpill.pointer id) (UInt64.ofNat (len c)))) .dead

abbrev sourceTags (c : Site) (t u q v : Nat) :=
  (refs c t u q).set (dst c + 10) (tag v)

abbrev body : Site → Body
  | .firstSum | .firstPage => body_1
  | .replaceSum | .replacePage => body_4
  | _ => body_2

private theorem clear (c : Site) (a : Args) (d : Data)
    (next : run c post s x (tailBlock c - 1) 5
      (wide c a d id) (sourceTags c t u q v)) :
    run c post s x (tailBlock c - 1) 4
      (holding c a d id
        (slot (.slicePtr (WriterSpill.pointer id) (UInt64.ofNat (len c)))) blank)
      (sourceTags c t u q v) := by
  cases c <;> exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

theorem cast (c : Site) (a : Args)
    (h : Running d (input c a) page s x (ls ++ [buffer c a id]))
    (k : Kept (index c a) ls s x)
    (owner : Owner x u) (held : Held x s (buffer c a id) root)
    (reader : (x.path id).reader v)
    (next : ∀ y,
      Running d (input c a) page s y (ls ++ [buffer c a id]) →
      Kept (index c a) ls s y → Owner y u → Held y s (buffer c a id) root →
      (y.path id).reader x.next →
      run c post s y (tailBlock c - 1) 5
        (wide c a d id) (sourceTags c t u q x.next)) :
    run c post s x (tailBlock c - 1) 3 (holding c a d id blank (ptr id))
      ((refs c t u q).set (dst c + 11) (tag v)) := by
  let xs := holding c a d id blank (ptr id)
  let ts := (refs c t u q).set (dst c + 11) (tag v)
  let st := atFrame s {id := 1} x (fn c) (tailBlock c - 1) 3 xs ts
  have count := length c a
  let i := dst c + 11
  let j := dst c + 10
  let site := c
  let tys := (body c).locals
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := i) (dst := j) (tys := tys) (ls := xs) (ts := ts)
    h.valid reader held.lookup count (by cases c <;> decide)
    (by cases c <;> decide) (by cases c <;> rfl)
    (by cases c <;> rfl) (by cases c <;> rfl) st rfl
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact clear (s := s) (x := y) (id := id) (q := q) (v := x.next)
      (t := t) (u := u) site a d
      (next y (h.extend ok more) (k.extend more)
        (owner.extend more) (held.extend more) fresh)

end RawSource
