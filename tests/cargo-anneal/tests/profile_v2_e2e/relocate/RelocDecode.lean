-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace Reloc.Decode
open Trusted.MirAst

private theorem gather (xs : List Block) :
    Native.collect (fun v => v) (xs.map some) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Native.collect, ih]
    rfl

private theorem recover {p : Program} {id : Nat} {b : Body} {x : Instance}
    (slot : p.bodies[id]? = some b)
    (ok : (b.isExternal || decide (Native.countLocals x.types > Native.countLocals b.locals)) = false)
    (arity : b.argumentCount = x.arity)
    (code : blocks b x = x.blocks.map some) : read p id x = some x := by
  unfold read
  rw [slot]
  change (if (b.isExternal || decide (Native.countLocals x.types > Native.countLocals b.locals))
    then none else (do
      let decoded ← Native.collect (fun v => v) (blocks b x)
      return { x with blocks := decoded, arity := b.argumentCount })) = _
  rw [ok, code, gather, arity]
  rfl

theorem slot38 :
    read MoveSeq.program 38 Input.childCount = some Input.childCount := by rfl
theorem slot39 :
    read MoveSeq.program 39 Input.childPage = some Input.childPage := by rfl
theorem slot10 :
    read MoveSeq.program 10 Input.getRoot = some Input.getRoot := by rfl
theorem slot11 :
    read MoveSeq.program 11 Input.header = some Input.header := by rfl
theorem slot1 :
    read MoveSeq.program 1 Input.helper = some Input.helper :=
  recover (b := MoveSeq.body_1) rfl rfl rfl rfl
theorem slot27 :
    read MoveSeq.program 27 Input.newTree = some Input.newTree := by rfl
theorem slot37 :
    read MoveSeq.program 37 Input.openReader = some Input.openReader := by rfl
theorem slot16 :
    read MoveSeq.program 16 Input.openWriter = some Input.openWriter := by rfl
theorem slot52 :
    read MoveSeq.program 52 Input.readCount = some Input.readCount := by rfl
theorem slot5 :
    read MoveSeq.program 5 Input.typedWord = some Input.typedWord := by rfl
theorem slot4 :
    read MoveSeq.program 4 Input.typedBytes = some Input.typedBytes := by rfl
theorem slot51 :
    read MoveSeq.program 51 Input.typedRootWord = some Input.typedRootWord := by rfl
theorem slot50 :
    read MoveSeq.program 50 Input.typedRootBytes = some Input.typedRootBytes := by rfl
theorem slot0 :
    read MoveSeq.program 0 Input.untyped = some Input.untyped := by rfl
theorem slot26 :
    read MoveSeq.program 26 Input.widthBytes = some Input.widthBytes := by rfl
theorem slot29 :
    read MoveSeq.program 29 Input.widthWord = some Input.widthWord := by rfl
theorem slot17 :
    read MoveSeq.program 17 Input.writeChild = some Input.writeChild := by rfl
theorem slot33 :
    read MoveSeq.program 33 Input.writeCount = some Input.writeCount := by rfl
theorem tbSlot38 :
    read MoveMir.program 38 Input.childCount = some Input.childCount := by rfl
theorem tbSlot39 :
    read MoveMir.program 39 Input.childPage = some Input.childPage := by rfl
theorem tbSlot10 :
    read MoveMir.program 10 Input.getRoot = some Input.getRoot := by rfl
theorem tbSlot11 :
    read MoveMir.program 11 Input.header = some Input.header := by rfl
theorem tbSlot1 :
    read MoveMir.program 1 Input.helper = some Input.helper :=
  recover (b := MoveMir.body_1) rfl rfl rfl rfl
theorem tbSlot27 :
    read MoveMir.program 27 Input.newTree = some Input.newTree := by rfl
theorem tbSlot37 :
    read MoveMir.program 37 Input.openReader = some Input.openReader := by rfl
theorem tbSlot16 :
    read MoveMir.program 16 Input.openWriter = some Input.openWriter := by rfl
theorem tbSlot52 :
    read MoveMir.program 52 Input.readCount = some Input.readCount := by rfl
theorem tbSlot5 :
    read MoveMir.program 5 Input.typedWord = some Input.typedWord := by rfl
theorem tbSlot4 :
    read MoveMir.program 4 Input.typedBytes = some Input.typedBytes := by rfl
theorem tbSlot51 :
    read MoveMir.program 51 Input.typedRootWord = some Input.typedRootWord := by rfl
theorem tbSlot50 :
    read MoveMir.program 50 Input.typedRootBytes = some Input.typedRootBytes := by rfl
theorem tbSlot0 :
    read MoveMir.program 0 Input.untyped = some Input.untyped := by rfl
theorem tbSlot26 :
    read MoveMir.program 26 Input.widthBytes = some Input.widthBytes := by rfl
theorem tbSlot29 :
    read MoveMir.program 29 Input.widthWord = some Input.widthWord := by rfl
theorem tbSlot17 :
    read MoveMir.program 17 Input.writeChild = some Input.writeChild := by rfl
theorem tbSlot33 :
    read MoveMir.program 33 Input.writeCount = some Input.writeCount := by rfl

-- Consume one checked slot at a time. Only the next read is
-- rewritten, keeping the remaining decoder as a continuation.
private theorem feed {α : Type} (x : Instance) (k : Instance → Option α) :
    (some x >>= k) = k x := rfl

private theorem compiled {p : Program} (k : Kind)
    (typed : read p (match k with | .word => 5 | .bytes => 4) k.typed = some k.typed)
    (fixed : read p (match k with | .word => 29 | .bytes => 26) k.fixed = some k.fixed)
    (get : read p (match k with | .word => 51 | .bytes => 50) k.get = some k.get)
    (helper : read p 1 Input.helper = some Input.helper)
    (newTree : read p 27 Input.newTree = some Input.newTree)
    (getRoot : read p 10 Input.getRoot = some Input.getRoot)
    (untyped : read p 0 Input.untyped = some Input.untyped)
    (header : read p 11 Input.header = some Input.header)
    (openReader : read p 37 Input.openReader = some Input.openReader)
    (readCount : read p 52 Input.readCount = some Input.readCount)
    (childCount : read p 38 Input.childCount = some Input.childCount)
    (childPage : read p 39 Input.childPage = some Input.childPage)
    (openWriter : read p 16 Input.openWriter = some Input.openWriter)
    (writeCount : read p 33 Input.writeCount = some Input.writeCount)
    (writeChild : read p 17 Input.writeChild = some Input.writeChild) :
    compile p k = some (source k) := by
  cases k <;> unfold compile <;> dsimp only at typed fixed get ⊢ <;>
    rw [typed, feed, fixed, feed, get, feed, helper, feed,
      newTree, feed, getRoot, feed, untyped, feed, header, feed, openReader, feed,
      readCount, feed, childCount, feed, childPage, feed, openWriter, feed,
      writeCount, feed, writeChild, feed] <;> rfl

theorem seq (k : Kind) : compile MoveSeq.program k = some (source k) := by
  cases k
  · exact compiled _ slot5 slot29 slot51 slot1 slot27
      slot10 slot0 slot11 slot37 slot52 slot38
      slot39 slot16 slot33 slot17
  · exact compiled _ slot4 slot26 slot50 slot1 slot27
      slot10 slot0 slot11 slot37 slot52 slot38
      slot39 slot16 slot33 slot17

theorem mir (k : Kind) : compile MoveMir.program k = some (source k) := by
  cases k
  · exact compiled _ tbSlot5 tbSlot29 tbSlot51 tbSlot1 tbSlot27
      tbSlot10 tbSlot0 tbSlot11 tbSlot37 tbSlot52 tbSlot38
      tbSlot39 tbSlot16 tbSlot33 tbSlot17
  · exact compiled _ tbSlot4 tbSlot26 tbSlot50 tbSlot1 tbSlot27
      tbSlot10 tbSlot0 tbSlot11 tbSlot37 tbSlot52 tbSlot38
      tbSlot39 tbSlot16 tbSlot33 tbSlot17

theorem faithful {p : Program} (h : ∀ k, compile p k = some (source k)) :
    Faithful p := by
  intro k r e xs s v a m
  constructor
  · intro execution
    obtain ⟨t, ht, len, run⟩ := execution
    rw [h] at ht
    cases Option.some.inj ht
    exact ⟨len, run⟩
  · intro execution
    exact ⟨source k, h k, execution⟩

theorem ensures {p : Program} (equiv : Faithful p)
    {k : Kind} {r : Plan} {e : Entry} {xs : List Data} {s m : Memory}
    {ret recv : Data} {post : Memory → Prop}
    (run : ExactRun k r (e.body (source k)) xs s ret recv m) (done : post m) :
    Ensures p k r e xs s ret recv post := by
  refine ⟨⟨m, (equiv ..).mpr run.1⟩, ?_⟩
  intro v a out h
  obtain ⟨hv, ha, hm⟩ := run.2 v a out ((equiv ..).mp h)
  exact ⟨hv.symm, ha.symm, hm ▸ done⟩

theorem correct {p : Program} (equiv : Faithful p)
    (empty : Empty) (law : Law) : Correct p := by
  refine ⟨equiv, ?_, ?_⟩
  · intro k r c s supported
    obtain ⟨u, t⟩ := empty k r c s supported
    exact ⟨ensures equiv u rfl, fun matched => ensures equiv (t matched) rfl⟩
  · intro k c s r h t supported formed grants bounded sum
    obtain ⟨m, result, helper, untyped, typed⟩ :=
      law k c s r h t supported formed grants bounded sum
    exact ⟨ensures equiv helper result, ensures equiv untyped result,
      fun matched => ensures equiv (typed matched) result⟩

theorem captured (empty : Empty) (law : Law) : Captured :=
  ⟨correct (faithful seq) empty law, correct (faithful mir) empty law⟩

end Reloc.Decode
