-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec
import ProfileTransfer
import Init.Data.List.TakeDrop

namespace Update
open Trusted.MirAst Dispatch
namespace CodeCheck

-- Compare the original steps and the complete continuation of every
-- block. Splitting off two prefixes lets the kernel check the longest
-- bodies without increasing the recursion limit.
private def replay (b d : Body) :=
  (observe b).blocks = (observe d).blocks ∧ frames id b = frames tbOp d

private def suffix (b : Body) (i : Nat) :=
  { b with basicBlocks := b.basicBlocks.drop i }

private def Rest (b d : Body) (i : Nat) :=
  replay (suffix b i) (suffix d i)

private def sectionAt (b : Body) (i : Nat) :=
  { b with basicBlocks := (b.basicBlocks.drop i).take 128 }

private theorem join {α β : Type} {f g : α → β} {xs ys : List α}
    (left : (xs.take 128).map f = (ys.take 128).map g)
    (right : (xs.drop 128).map f = (ys.drop 128).map g) :
    xs.map f = ys.map g := by
  have all := congr (congrArg (fun x y : List β => x ++ y) left) right
  simpa only [← List.map_append, List.take_append_drop] using all

private theorem part {b d : Body} {i : Nat}
    (next : replay (sectionAt b i) (sectionAt d i))
    (rest : Rest b d (i + 128)) : Rest b d i := by
  simp only [Rest, replay, sectionAt, suffix, frames, observe,
    ← List.drop_drop] at next rest ⊢
  exact ⟨join next.1 rest.1, join next.2 rest.2⟩

private theorem complete {b d : Body}
    (names : b.identity = d.identity)
    (arity : b.argumentCount = d.argumentCount)
    (external : b.isExternal = d.isExternal)
    (whole : Rest b d 0) :
    observe b = observe d ∧ frames id b = frames tbOp d := by
  simp only [Rest, replay, suffix, observe, frames, List.drop_zero] at whole
  refine ⟨?_, whole.2⟩
  simp only [observe, names, arity, external, whole.1]

private theorem tail99 : Rest WriteMir.body_99 WriteSeq.body_99 256 :=
  ⟨rfl, rfl⟩

private theorem body99 : Rest WriteMir.body_99 WriteSeq.body_99 0 :=
  part ⟨rfl, rfl⟩ (part ⟨rfl, rfl⟩ tail99)

private theorem tail137 : Rest WriteMir.body_137 WriteSeq.body_137 256 :=
  ⟨rfl, rfl⟩

private theorem body137 : Rest WriteMir.body_137 WriteSeq.body_137 0 :=
  part ⟨rfl, rfl⟩ (part ⟨rfl, rfl⟩ tail137)

private theorem tail191 : Rest WriteMir.body_191 WriteSeq.body_191 256 :=
  ⟨rfl, rfl⟩

private theorem body191 : Rest WriteMir.body_191 WriteSeq.body_191 0 :=
  part ⟨rfl, rfl⟩ (part ⟨rfl, rfl⟩ tail191)

private theorem tail196 : Rest WriteMir.body_196 WriteSeq.body_196 256 :=
  ⟨rfl, rfl⟩

private theorem body196 : Rest WriteMir.body_196 WriteSeq.body_196 0 :=
  part ⟨rfl, rfl⟩ (part ⟨rfl, rfl⟩ tail196)

-- The specification groups six functions at a time. Reinsert each
-- large comparison at its actual offset in the corresponding group.
private def Groups (xs ys : List Body) :=
  xs.map observe = ys.map observe ∧
  xs.map (frames id) = ys.map (frames tbOp)

private theorem push {b d : Body} {xs ys : List Body}
    (one : observe b = observe d ∧ frames id b = frames tbOp d)
    (rest : Groups xs ys) : Groups (b :: xs) (d :: ys) := by
  simp only [Groups, List.map_cons, one.1, one.2, rest.1, rest.2, and_self]

private theorem compared {xs ys : List Body} (g : Groups xs ys) :
    Dispatch.Agree xs ys ∧ xs.map (frames id) = ys.map (frames tbOp) :=
  ⟨Dispatch.agree g.1, g.2⟩

private theorem group96 : compatible 96 := by
  refine compared ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  exact push (complete rfl rfl rfl body99) ⟨rfl, rfl⟩

private theorem group132 : compatible 132 := by
  refine compared ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  exact push (complete rfl rfl rfl body137) ⟨rfl, rfl⟩

private theorem group186 : compatible 186 := by
  refine compared ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  exact push (complete rfl rfl rfl body191) ⟨rfl, rfl⟩

private theorem group192 : compatible 192 := by
  refine compared ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  refine push ⟨rfl, rfl⟩ ?_
  exact push (complete rfl rfl rfl body196) ⟨rfl, rfl⟩

theorem profiles : Profiles :=
  ⟨rfl,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   group96, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   group132, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, group186,
   group192, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩,
   ⟨Dispatch.agree rfl, rfl⟩, ⟨Dispatch.agree rfl, rfl⟩⟩

end CodeCheck
end Update
