-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterRules
import CountRoots

namespace WriterExit
open WriterHeap Trusted.MirAst Trusted.MirSemantics
open SharedHeap (Short)

-- The frame stays on the stack throughout the release loop. Each step
-- preserves the paths, so later tags may refer to the same allocation.
private theorem release {m x} {f : MiriFrameProtectors} (rules : Rules)
    (h : Valid m x) (frame : f ∈ x.tree.frames)
    (access : ∀ id t, (id, t) ∈ f.protectedTags → (x.path id).writer t →
      ∀ u, ¬ (x.path id).reader u) :
    ∃ tree, miriReleaseTagListForward m x.tree f.protectedTags = .ok tree ∧
      Valid m {x with tree} ∧ Preserves x {x with tree} := by
  unfold miriReleaseTagListForward
  refine List.foldlRecOn (motive := fun result =>
    ∃ tree, result = MiriTbResult.ok tree ∧
      Valid m {x with tree} ∧ Preserves x {x with tree})
    f.protectedTags _ ⟨x.tree, rfl, h, Preserves.refl x⟩ ?_
  intro _ ih ⟨id, t⟩ hp
  let ⟨st, ok, valid, keep⟩ := ih
  let ⟨⟨size, found⟩, live⟩ := h.locks id t ⟨f, frame, hp⟩
  let ⟨a, lookup, alive, _⟩ := found
  let ⟨next, step, tracked, frames, same⟩ := rules.release id size _ st
    (valid.tracks id size found) (valid.protected id) t live (access id t hp)
  let ⟨valid', keep'⟩ := valid.preserve (y := {x with tree := next})
    found tracked same frames rfl rfl rfl
  refine ⟨next, ?_, valid', keep.trans keep'⟩
  simp only [ok, lookup, alive, ite_true, step]

theorem exit {m x fid tags fs} (rules : Rules) (h : Valid m x)
    (stack : x.tree.frames = ⟨fid, tags⟩ :: fs) (earlier : Short fs fid)
    (access : ∀ id t, (id, t) ∈ tags → (x.path id).writer t →
      ∀ u, ¬ (x.path id).reader u) :
    ∃ tree : MiriTbState, miriExitCallFrame m x.tree fid = .ok tree ∧
      tree.frames = fs ∧ Valid m {x with tree} ∧
      ∀ id, Fresh x id → miriFindAllocTree? id tree.allocTrees = none := by
  have top : ⟨fid, tags⟩ ∈ x.tree.frames := by
    rw [stack]
    exact .head _
  let ⟨st, released, valid, keep⟩ := release rules h top access
  have frames : st.frames = ⟨fid, tags⟩ :: fs := keep.stack.trans stack
  have popped : (miriEndCall st fid).frames = fs := by
    simp only [miriEndCall, frames, List.foldl_cons, Nat.beq_refl, ite_true,
      SharedRules.end_keeps_older earlier, List.nil_append]
  have older : (miriEndCall st fid).frames ⊆ x.tree.frames := by
    rw [popped, stack]
    exact fun _ hf => .tail _ hf
  refine ⟨miriEndCall st fid, ?_, popped,
    ⟨fun _ hf => h.frames _ (older hf), h.bound, valid.tracks, ?_⟩, keep.fresh⟩
  · simp only [miriExitCallFrame, miriFindFrame?, stack, List.foldl_cons,
      Nat.beq_refl, ite_true, SharedRules.lookup_skips_older earlier, released]
  · intro id t lock
    let ⟨f, hf, tagged⟩ := lock
    exact h.locks id t ⟨f, older hf, tagged⟩

end WriterExit

namespace WriterHeap
open Trusted.MirAst Trusted.MirSemantics WriterTree
open SharedHeap (Found Short)
open SharedTree (Same)
open TbTrace (tag)

variable {s : StateTb} {m : MemoryState} {x y : Heap} {id size t u len : Nat}
variable {z : Heap} {p : PtrVal}

def beginHeap (x : Heap) : Heap :=
  {x with
    frame := x.frame + 1
    tree := ⟨⟨x.frame, []⟩ :: x.tree.frames, x.tree.allocTrees⟩}

theorem beginFrame (h : Valid m x) :
    miriBeginFrame x.tree x.frame = .ok (beginHeap x).tree ∧
      Valid m (beginHeap x) := by
  refine ⟨?_, ?_, h.bound, h.tracks, ?_⟩
  · simp only [beginHeap, miriBeginFrame, miriFindFrame?,
      SharedRules.lookup_skips_older h.frames]
  · intro f hf
    cases hf with
    | head => exact Nat.lt_succ_self _
    | tail _ old => exact Nat.lt_succ_of_lt (h.frames f old)
  · intro i u lock
    let ⟨f, mem, tag⟩ := lock
    cases mem with
    | head => cases tag
    | tail _ old => exact h.locks i u ⟨f, old, tag⟩

theorem checkFrame {fs : List MiriFrameProtectors} {tags : List (Nat × Nat)}
    {fid : Nat} (earlier : Short fs fid) :
    miriCheckFrameOpt (some fid) (⟨fid, tags⟩ :: fs) = .ok () := by
  simp only [miriCheckFrameOpt, miriFindFrame?, List.foldl_cons, Nat.beq_refl,
    ite_true, SharedRules.lookup_skips_older earlier]

theorem Fork.register {fs : List MiriFrameProtectors} {tags : List (Nat × Nat)}
    {fid : Nat} {kind : MiriRefKind} (h : Fork x y id kind (some fid))
    (stack : x.tree.frames = ⟨fid, tags⟩ :: fs) (earlier : Short fs fid) :
    y.tree.frames = ⟨fid, tags ++ [(id, x.next)]⟩ :: fs := by
  simp only [h.stack, miriRegisterProtectorOpt, stack, List.map_cons,
    Nat.beq_refl, ite_true, SharedRules.register_skips_older earlier]

structure Active (x y : Heap) (id : Nat) : Prop where
  stack : y.tree.frames = ⟨x.frame, [(id, x.next)]⟩ :: x.tree.frames
  frames : x.frame < y.frame
  tip : ∀ i, (y.path i).tip = (x.path i).tip
  writer : ∀ i t, (x.path i).writer t → (y.path i).writer t
  reader : ∀ i t, (x.path i).reader t → (y.path i).reader t
  fresh : ∀ i, Fresh x i → Fresh y i
  tagged : (y.path id).reader x.next

theorem Active.keep {j : Nat} (a : Active x y id) (h : (x.path j).active t) :
    (y.path j).active t :=
  h.elim (fun e => .inl (e.trans (a.tip j).symm))
    (fun r => .inr (a.reader j t r))

theorem Active.extend (a : Active x y id) (b : Preserves y z) :
    Active x z id :=
  ⟨b.stack.trans a.stack, Nat.lt_of_lt_of_le a.frames b.frames,
    fun i => (b.tip i).trans (a.tip i),
    fun i t w => b.writer i t (a.writer i t w),
    fun i t r => b.reader i t (a.reader i t r),
    fun i f => b.fresh i (a.fresh i f), b.reader _ _ a.tagged⟩

theorem protect (h : Valid s.mem x) (found : Found s.mem id size)
    (active : (x.path id).active t) (aid : p.allocId = some id)
    (bound : p.offsetBytes.toNat + len ≤ size) (implicitWrites : Bool) :
    ∃ y, tbReborrowOnePtr ((beginHeap x).apply s) (some x.frame) .fnEntry
        implicitWrites .shared false p (tag t) {} len =
          .ok (y.apply s, tag x.next) ∧ Valid s.mem y ∧ Active x y id := by
  let ⟨y, step, ok, grows⟩ := fork (frame := some x.frame) (mode := .fnEntry)
    (kind := .shared) rules (beginFrame h).2 found (.inl ⟨rfl, active⟩)
    (fun e => nomatch e) aid bound implicitWrites (checkFrame h.frames) rfl rfl
  refine ⟨y, step, ok, grows.register (tags := []) rfl h.frames, ?_, ?_, ?_, ?_,
    grows.fresh, ?_⟩
  · rw [grows.frameEq]
    exact Nat.lt_succ_self _
  · intro i
    by_cases e : id = i
    · subst i
      rw [grows.here]
      rfl
    · rw [grows.away e]
      rfl
  · intro i u w
    by_cases e : id = i
    · subst i
      rw [grows.here]
      exact w
    · rw [grows.away e]
      exact w
  · intro i u r
    by_cases e : id = i
    · subst i
      rw [grows.here]
      exact .inl r
    · rw [grows.away e]
      exact r
  · rw [grows.here]
    exact .inr rfl

theorem beginCall (tm : TbTypeMeta) (pt : MirTy) (count : Option UInt64)
    (valid : Valid s.mem x) (found : Found s.mem id size)
    (active : (x.path id).active t) (aid : p.allocId = some id)
    (bytes : tbPointeeSize pt (count.map UInt64.toNat) none = some len)
    (bound : p.offsetBytes.toNat + len ≤ size) :
    ∃ y, tbBeginTransientSliceCall tm {} (x.apply s) (.ref .shared pt)
        (count.elim (.ptr p) (Val.slicePtr p)) (tag t) [] =
        .ok (x.frame, y.apply s, tag x.next) ∧ Valid s.mem y ∧ Active x y id := by
  let ⟨y, step, ok, grows⟩ := protect valid found active aid bound tm.implicitWrites
  refine ⟨y, ?_, ok, grows⟩
  have retag (st : StateTb) :
      tbReborrowVal st (some x.frame) .fnEntry tm.implicitWrites
          (.ref .shared pt) (count.elim (.ptr p) (Val.slicePtr p))
          (tag t) {} none =
        match tbPointeeSize pt (count.map UInt64.toNat) none with
        | none => .error .unsupported
        | some k => tbReborrowOnePtr st (some x.frame) .fnEntry
            tm.implicitWrites .shared false p (tag t) {} k := by
    cases count <;> rfl
  simp only [tbBeginTransientSliceCall, Heap.apply, (beginFrame valid).1, retag,
    bytes]
  dsimp only [beginHeap, Heap.apply] at step ⊢
  rw [step]

theorem readIntegerBytes (valid : Valid s.mem x)
    (found : Found s.mem id size) (active : (x.path id).active t)
    (alloc : p.allocId = some id) (bound : p.offsetBytes.toNat + len ≤ size)
    (noProv : ∀ a, findAllocation id s.mem.allocations = some a →
      tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take len) = true) :
    ∃ y, tbReadIntegerBytes (x.apply s) p (tag t) len =
        .ok (y.apply s) ∧ Valid s.mem y ∧ Preserves x y := by
  let ⟨y, step, ok, kept⟩ := read rules valid found active bound
  let ⟨a, lookup, _, _⟩ := found
  have hit : findAllocation id s.mem.allocations = some a :=
    (CountRoots.miriFindAllocation_eq id _).symm.trans lookup
  refine ⟨y, ?_, ok, kept⟩
  unfold tbReadIntegerBytes
  rw [alloc]
  dsimp only [tbExtractPtrTag?, tag]
  rw [step]
  dsimp only [Heap.apply]
  rw [hit]
  dsimp only
  rw [noProv a hit]
  rfl

theorem releaseCall (valid : Valid m x) (validY : Valid m y)
    (active : Active x y id) :
    ∃ tree, miriExitCallFrame m y.tree x.frame = .ok tree ∧
      Valid m {y with tree} ∧ Preserves x {y with tree} := by
  have no : ∀ i u, (i, u) ∈ [(id, x.next)] → (y.path i).writer u →
      ∀ t, ¬ (y.path i).reader t := by
    intro i u mem writer
    have pair := List.mem_singleton.mp mem
    cases pair
    let ⟨⟨n, found⟩, _⟩ := validY.locks id x.next
      ⟨⟨x.frame, [(id, x.next)]⟩, by rw [active.stack]; exact .head _, .head _⟩
    let ⟨_, shape⟩ := validY.shape found
    exact False.elim (shape.separate _ writer active.tagged)
  let ⟨tree, exit, frames, ok, keep⟩ := WriterExit.exit rules validY active.stack
    valid.frames no
  exact ⟨tree, exit, ok, frames, Nat.le_of_lt active.frames, active.tip,
    active.writer, active.reader, fun i fresh => keep i (active.fresh i fresh)⟩

theorem endCall (valid : Valid s.mem x) (validY : Valid s.mem y)
    (active : Active x y id) (v : Val) (tv : TbTagVal) :
    ∃ z, tbEndTransientSliceCall x.frame (.ok v s.mem, tv, y.apply s) =
        (.ok v s.mem, tv, z.apply s) ∧
      Valid s.mem z ∧ Preserves x z ∧ (∀ j, z.path j = y.path j) := by
  let ⟨tree, exit, ok, keeps⟩ := releaseCall valid validY active
  refine ⟨{y with tree}, ?_, ok, keeps, fun _ => rfl⟩
  dsimp only [tbEndTransientSliceCall, Heap.apply]
  rw [exit]

end WriterHeap
