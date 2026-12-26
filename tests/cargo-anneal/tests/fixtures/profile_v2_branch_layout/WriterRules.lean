-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterHeap
import TbSteps
import WriterNodes
import WriterEvents
import WriterSegment
import WriterBorrow

namespace WriterHeap
open Trusted.MirAst Trusted.MirSemantics WriterTree
open SharedHeap (Found Short)
open SharedTree (Same)
open TbTrace (tag)

variable {s : StateTb} {m : MemoryState} {x y : Heap}
  {id size t u off len : Nat}

theorem Valid.shape (h : Valid m x) (found : Found m id size) :
    ∃ tree, Shape (x.path id) tree := by
  let ⟨a, _, _, good⟩ := h.tracks id size found
  exact ⟨a.tree, good.shape⟩

theorem Valid.fresh (h : Valid m x) (f : Found m id size) :
    ¬ (x.path id).seen x.next :=
  fun bad => Nat.lt_irrefl _ (h.bound id size f _ bad)

theorem Valid.tip (h : Valid m x) (f : Found m id size) :
    (x.path id).tip < x.next := by
  let ⟨_, sh⟩ := h.shape f
  exact h.bound id size f _ (sh.known _ (.inl sh.tip))

theorem Valid.change {st : MiriTbState} {p : Path} (h : Valid m x)
    (found : Found m id size) (tree : Tracks id size p st)
    (same : Same id x.tree st) (j k : Nat)
    (incr : x.next ≤ k) (frames : Short st.frames j)
    (limit : ∀ t, p.seen t → t < k)
    (locks : ∀ i t, Protects st.frames i t →
      (∃ n, Found m i n) ∧ (x.set id p i).live t) :
    Valid m ⟨st, j, k, x.set id p⟩ := by
  refine ⟨frames, ?_, ?_, locks⟩
  · intro i n f t
    change (x.set id p i).seen t → t < k
    by_cases eq : id = i
    · subst i
      rw [set_here]
      exact limit t
    · rw [set_away _ _ eq]
      exact fun seen => Nat.lt_of_lt_of_le (h.bound i n f t seen) incr
  · intro i n f
    change Tracks i n (x.set id p i) st
    by_cases eq : id = i
    · subst i
      rw [set_here]
      let ⟨a, fa, _, len⟩ := found
      let ⟨b, fb, _, len'⟩ := f
      have ab := Option.some.inj (fa.symm.trans fb)
      subst b
      rw [← len', len]
      exact tree
    · rw [set_away _ _ eq]
      unfold Tracks
      rw [same i (Ne.symm eq)]
      exact h.tracks i n f

theorem Valid.noFresh (h : Valid m x) (found : Found m id size) :
    ¬ Fresh x id := by
  let ⟨_, someTree, _⟩ := h.tracks id size found
  intro no
  unfold Fresh at no
  rw [no] at someTree
  cases someTree

theorem Valid.preserve (h : Valid m x) (found : Found m id size)
    (tree : Tracks id size (x.path id) y.tree) (same : Same id x.tree y.tree)
    (frames : y.tree.frames = x.tree.frames) (frame : y.frame = x.frame)
    (next : y.next = x.next) (path : y.path = x.path) :
    Valid m y ∧ Preserves x y := by
  have keep : ∀ i n, Found m i n → Tracks i n (y.path i) y.tree := by
    intro i n f
    rw [path]
    by_cases eq : id = i
    · subst i
      let ⟨a, fa, _, len⟩ := found
      let ⟨b, fb, _, len'⟩ := f
      have ab := Option.some.inj (fa.symm.trans fb)
      subst b
      rw [← len', len]
      exact tree
    · unfold Tracks
      rw [same i (Ne.symm eq)]
      exact h.tracks i n f
  refine ⟨⟨?_, ?_, keep, ?_⟩, frames, Nat.le_of_eq frame.symm, ?_, ?_, ?_, ?_⟩
  · rw [frame, frames]
    exact h.frames
  · rw [next, path]
    exact h.bound
  · rw [frames, path]
    exact h.locks
  · rw [path]
    exact fun _ => rfl
  · rw [path]
    exact fun _ _ ok => ok
  · rw [path]
    exact fun _ _ ok => ok
  · intro i fresh
    have ne : id ≠ i := fun eq => h.noFresh found (eq.symm ▸ fresh)
    exact (same i (Ne.symm ne)).trans fresh

theorem access (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) {kind : MiriAccessKind}
    (ok : Access (x.path id) t kind .visitChildrenOfAccessed)
    (room : off + len ≤ size) :
    ∃ y, tbAccessMem (x.apply s) (some id) (some t) off len kind =
        .ok (y.apply s) ∧ Valid s.mem y ∧ Preserves x y := by
  let ⟨tree, step, keep, frames, same⟩ := rules.ranged id size _ _
    (valid.tracks id size found) (valid.protected id) t kind _ off len ok room
  refine ⟨{x with tree}, ?_, valid.preserve found keep same frames rfl rfl rfl⟩
  dsimp only [tbAccessMem, Heap.apply]
  rw [step]

theorem read (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (active : (x.path id).active t)
    (room : off + len ≤ size) :
    ∃ y, tbAccessMem (x.apply s) (some id) (some t) off len .read =
        .ok (y.apply s) ∧ Valid s.mem y ∧ Preserves x y :=
  access rules valid found ⟨.inl active, fun h => nomatch h⟩ room

theorem cut (rules : Rules) (valid : Valid m x) (found : Found m id size)
    (exclusive : Exclusive x id t) :
    Valid m {x with path := x.set id ((x.path id).cut t)} := by
  have tree := rules.cut (valid.tracks id size found) exclusive.1
  refine valid.change found tree (fun _ _ => rfl) _ _ (Nat.le_refl _)
    valid.frames (valid.bound id size found) ?_
  intro i u lock
  have old := valid.locks i u lock
  refine ⟨old.1, ?_⟩
  by_cases eq : id = i
  · subst i
    rw [set_here]
    exact .inl (exclusive.2 u lock)
  · rw [set_away _ _ eq]
    exact old.2

end WriterHeap

namespace WriterHeap
open Trusted.MirAst Trusted.MirSemantics WriterTree
open SharedHeap (Found Short)
open SharedTree (Same)
open TbTrace (tag)

variable {s : StateTb} {m : MemoryState} {x y : Heap}
  {id size t u off len : Nat}
variable {kind : MiriRefKind} {ptr : PtrVal} {frame : Option Nat}

-- Registering one tag changes no frame identifier. A new protector
-- either belongs to that tag or was already on the stack.
private theorem registration {tree : MiriTbState} {i t fresh : Nat}
    (h : Protects (miriRegisterProtectorOpt tree frame id fresh).frames i t) :
    Protects tree.frames i t ∨ (id = i ∧ fresh = t) := by
  cases frame with
  | none => exact .inl h
  | some fid =>
    let ⟨f, present, locked⟩ := h
    dsimp only [miriRegisterProtectorOpt] at present
    let ⟨prior, mem, eq⟩ := SharedNodes.mapSource present
    subst f
    cases b : Nat.beq prior.frameId fid with
    | false =>
      rw [b] at locked
      exact .inl ⟨prior, mem, locked⟩
    | true =>
      rw [b] at locked
      cases List.mem_append.mp locked with
      | inl old => exact .inl ⟨prior, mem, old⟩
      | inr last =>
        have e := List.mem_singleton.mp last
        cases e
        exact .inr ⟨rfl, rfl⟩

private theorem short {tree : MiriTbState} {n : Nat}
    (h : Short tree.frames n) (frame : Option Nat) (i t : Nat) :
    Short (miriRegisterProtectorOpt tree frame i t).frames n := by
  cases frame with
  | none => exact h
  | some fid =>
    intro f present
    let ⟨prior, mem, eq⟩ := SharedNodes.mapSource present
    subst f
    cases Nat.beq prior.frameId fid <;> exact h prior mem

def WritableAlloc (m : MemoryState) (id : Nat) :=
  ∀ a, miriFindAllocation id m.allocations = some a → a.mutability = .mut

structure Fork (x y : Heap) (id : Nat) (kind : MiriRefKind) (frame : Option Nat) :
    Prop where
  stack : y.tree.frames =
    (miriRegisterProtectorOpt x.tree frame id x.next).frames
  frameEq : y.frame = x.frame
  next : y.next = x.next + 1
  path : y.path = x.set id ((x.path id).fork x.next kind)
  fresh : ∀ j, Fresh x j → Fresh y j

theorem Fork.here (h : Fork x y id kind frame) :
    y.path id = (x.path id).fork x.next kind := by rw [h.path, set_here]

theorem Fork.away (h : Fork x y id kind frame) {i : Nat} (ne : id ≠ i) :
    y.path i = x.path i := by rw [h.path, set_away _ _ ne]

theorem Fork.shared (h : Fork x y id .shared none) : Preserves x y := by
  refine ⟨h.stack, Nat.le_of_eq h.frameEq.symm, ?_, ?_, ?_, h.fresh⟩
  · intro i
    by_cases e : id = i
    · subst i
      rw [h.here]
      rfl
    · rw [h.away e]
  · intro i t w
    by_cases e : id = i
    · subst i
      rw [h.here]
      exact w
    · rw [h.away e]
      exact w
  · intro i t r
    by_cases e : id = i
    · subst i
      rw [h.here]
      exact .inl r
    · rw [h.away e]
      exact r

theorem fork (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (ok : Kind (x.path id) t kind)
    (write : kind = .mutable → WritableAlloc s.mem id)
    (aid : ptr.allocId = some id) (room : ptr.offsetBytes.toNat + len ≤ size)
    {mode : MiriRetagMode} (implicitWrites : Bool)
    (check : miriCheckFrameOpt frame x.tree.frames = .ok ())
    (matchesMode : miriModeMatchesProt mode (miriIsProtectedOpt frame) = true)
    (retag : miriShouldRetag kind false mode {} = true) :
    ∃ y, tbReborrowOnePtr (x.apply s) frame mode implicitWrites kind false
        ptr (tag t) {} len = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Fork x y id kind frame := by
  let ⟨a, lookup, live, _⟩ := found
  let ⟨tree, step, tracks, stack, same⟩ := rules.borrow id size _ _
    (valid.tracks id size found) (valid.protected id) s.mem a lookup live
    x.next t kind _ len ok (fun e => write e a lookup) (valid.fresh found)
    (valid.tip found) room frame mode implicitWrites check matchesMode retag
  let p := (x.path id).fork x.next kind
  let y : Heap := ⟨tree, x.frame, x.next + 1, x.set id p⟩
  refine ⟨y, ?_, ?_, stack, rfl, rfl, rfl, ?_⟩
  · unfold tbReborrowOnePtr
    rw [aid]
    dsimp only [Heap.apply, tag, tbExtractPtrTag?]
    rw [step]
    dsimp only
    rw [Nat.beq_refl]
    rfl
  · refine valid.change found tracks same _ _ (Nat.le_succ _) ?_ ?_ ?_
    · rw [stack]
      exact short valid.frames _ _ _
    · intro u hu
      have seen : (x.path id).seen u ∨ u = x.next := by
        cases kind <;> exact hu
      exact seen.elim
        (fun old => Nat.lt_succ_of_lt (valid.bound id size found u old))
        (fun eq => Nat.lt_succ_of_le (Nat.le_of_eq eq))
    · intro i u lock
      rw [stack] at lock
      cases registration lock with
      | inr new =>
        rw [← new.1, ← new.2, set_here]
        refine ⟨⟨_, found⟩, ?_⟩
        cases kind with
        | mutable => exact .inl (.inr rfl)
        | shared => exact .inr (.inr rfl)
      | inl prior =>
        let ⟨existsSize, old⟩ := valid.locks i u prior
        refine ⟨existsSize, ?_⟩
        by_cases e : id = i
        · subst i
          rw [set_here]
          cases ok with
          | inl read =>
            rw [read.1]
            exact old.elim (fun w => .inl w) (fun r => .inr (.inl r))
          | inr writable =>
            rw [writable.1]
            exact old.elim (fun w => .inl (.inl w))
              (fun r => False.elim (writable.2.2 u r))
        · rw [set_away _ _ e]
          exact old
  · intro j fresh
    exact (same j (fun eq => valid.noFresh found (eq ▸ fresh))).trans fresh

theorem borrow (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (active : (x.path id).active t)
    (aid : ptr.allocId = some id) (room : ptr.offsetBytes.toNat + len ≤ size) :
    ∃ y, tbReborrowOnePtr (x.apply s) none .default_ false .shared false
        ptr (tag t) {} len = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Preserves x y ∧ (y.path id).reader x.next := by
  let ⟨y, step, ok, change⟩ := fork (mode := .default_) (frame := none)
    (kind := .shared) rules valid found (.inl ⟨rfl, active⟩)
    (fun h => nomatch h) aid room false rfl rfl rfl
  refine ⟨y, step, ok, change.shared, ?_⟩
  rw [change.here]
  exact .inr rfl

theorem Preserves.exclusive (h : Preserves x y) (old : Exclusive x id t) :
    Exclusive y id t := by
  refine ⟨h.writer id t old.1, ?_⟩
  intro u protectedTag
  rw [h.stack] at protectedTag
  let ⟨w, le⟩ := old.2 u protectedTag
  exact ⟨h.writer id u w, le⟩

def Heap.trim (x : Heap) (id t : Nat) : Heap :=
  {x with path := x.set id ((x.path id).cut t)}

theorem trim_at (x : Heap) (id t : Nat) :
    (x.trim id t).path id = (x.path id).cut t :=
  set_here _ _ _

theorem trim_away (x : Heap) {j : Nat} (ne : id ≠ j) (t : Nat) :
    (x.trim id t).path j = x.path j :=
  set_away _ _ ne

-- A mutable loan starts by retiring unprotected aliases, including
-- previous reborrows into overlapping slices.
theorem loan (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (old : Exclusive x id t)
    (write : WritableAlloc s.mem id)
    (aid : ptr.allocId = some id) (room : ptr.offsetBytes.toNat + len ≤ size)
    {mode : MiriRetagMode} (implicitWrites : Bool)
    (check : miriCheckFrameOpt frame x.tree.frames = .ok ())
    (matchesMode : miriModeMatchesProt mode (miriIsProtectedOpt frame) = true)
    (retag : miriShouldRetag .mutable false mode {} = true) :
    ∃ y, tbReborrowOnePtr (x.apply s) frame mode implicitWrites .mutable false
        ptr (tag t) {} len = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Fork (x.trim id t) y id .mutable frame := by
  refine fork rules (x := x.trim id t) (cut rules valid found old) found ?_
    (fun _ => write) aid room implicitWrites check matchesMode retag
  rw [trim_at]
  exact .inr ⟨rfl, rfl, fun _ h => h⟩

theorem write (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem id size) (old : Exclusive x id t)
    (room : off + len ≤ size) :
    ∃ y, tbAccessMem (x.apply s) (some id) (some t) off len .write =
        .ok (y.apply s) ∧ Valid s.mem y ∧ Preserves (x.trim id t) y := by
  refine access rules (x := x.trim id t) (cut rules valid found old)
    found ?_ room
  rw [trim_at]
  exact ⟨.inl (.inl rfl), fun _ => ⟨⟨old.1, Nat.le_refl _⟩, fun _ h => h⟩⟩

end WriterHeap

namespace WriterHeap

theorem rules : Rules :=
  let step := WriterSegment.segment WriterEvents.eventLaw
  let range := WriterTree.ranged step
  ⟨range, WriterBorrow.borrow WriterNodes.insertLaw range,
    WriterTree.release step, WriterNodes.cut⟩

end WriterHeap
