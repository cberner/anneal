-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowRunClient
import GrowMathProof
import DeviceCallProof
import TagRunProof
import NativeWitness

namespace MVCC.GrowRun
open FileGrowth GrowOps DeviceCall GrowMath

variable {f : Format} {x : Layout} {k : Nat}

-- Group the side conditions in block order. All four routes
-- converge at DatabaseLayout::calculate and the length check.
private def tests (f : Format) (x : Layout) (k : Nat) (r : Route) : Prop :=
  let base := (True ∧ block f k < word) ∧ region f < word
  let hit := ((base ∧ 0 < x.full) ∧ 0 < x.tail) ∧ 2 * block f k < word
  let both := hit ∧ portion f x ≤ region f
  match r with
  | .first =>
    (((base ∧ x.full ≤ 0) ∧ current f x * 2 < word) ∧ block f k * 2 < word) ∧
      current f x + block f k * 2 < word
  | .whole => ((base ∧ 0 < x.full) ∧ x.tail = 0) ∧ current f x + region f < word
  | .fill =>
    ((both ∧ 2 * block f k < region f - portion f x) ∧ portion f x ≤ region f) ∧
      current f x + (region f - portion f x) < word
  | .extra =>
    (((both ∧ region f - portion f x ≤ 2 * block f k) ∧ 2 * region f < word) ∧
      current f x + 2 * region f < word) ∧ portion f x ≤ current f x + 2 * region f

private theorem safe {r : Route} (ok : Checked f x k r) : tests f x k r := by
  have b := ok.bounds
  have base := And.intro (And.intro True.intro b.request) b.capacity
  have path := ok.path
  cases r with
  | first =>
    have twice := b.twice
    rw [Nat.mul_comm] at twice
    exact ⟨⟨⟨⟨base, Nat.le_of_eq path⟩, b.single rfl⟩, twice⟩, b.singleAdd⟩
  | whole => exact ⟨⟨⟨base, path.1⟩, path.2⟩, b.increment⟩
  | fill =>
    have head := And.intro (And.intro base path.1) path.2.1
    exact ⟨⟨⟨⟨⟨head, b.twice⟩, b.tail⟩, path.2.2⟩, b.tail⟩, b.fill⟩
  | extra =>
    have head := And.intro (And.intro base path.1) path.2.1
    exact ⟨⟨⟨⟨⟨⟨head, b.twice⟩, b.tail⟩, path.2.2⟩, b.double⟩, b.sum⟩, b.extra⟩

-- Use the tail-recursive evaluator on long paths. Its result must
-- agree with the primitive interpreter on every block and state.
private def driven {D} (q : Request D) (fuel : Nat) :=
  match TagRun.drive (ReplayDevice.lift q.device ignoreState ignoreEvent) q.body fuel
      (some 0) (ReplayDevice.start q.initial) [] with
  | none => False
  | some (vs, y) => ControllerPath.decisions vs = q.path ∧ q.post y.data

private theorem passes {D} {q : Request D} {fuel} (checked : driven q fuel) :
    Passes q fuel := by
  unfold driven at checked
  rw [TagRun.driven] at checked
  unfold Passes execute
  cases eq : MirEval.run (ReplayDevice.lift q.device ignoreState ignoreEvent)
      q.body fuel (some 0) (ReplayDevice.start q.initial) with
  | none => rw [eq] at checked; cases checked
  | some pair => rw [eq] at checked; exact checked

private theorem pass1 (y : Layout) (pre : tests f x k .first)
    (length : x.len f ≤ y.len f) (e : Reply) :
    driven (query f x k .first y (bytes f x k .first) e) 72 := by
  cases e with
  | none => exact ⟨rfl, rfl, rfl, pre, length⟩
  | some err => cases err <;> exact ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass2 (y : Layout) (pre : tests f x k .whole)
    (length : x.len f ≤ y.len f) (e : Reply) :
    driven (query f x k .whole y (bytes f x k .whole) e) 72 := by
  cases e with
  | none => exact ⟨rfl, rfl, rfl, pre, length⟩
  | some err => cases err <;> exact ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass3Done (y : Layout) (pre : tests f x k .fill)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .fill y (bytes f x k .fill) none) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass3Resize (y : Layout) (pre : tests f x k .fill)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .fill y (bytes f x k .fill) (some .resize)) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass3Sync (y : Layout) (pre : tests f x k .fill)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .fill y (bytes f x k .fill) (some .sync)) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass3 (y : Layout) (pre : tests f x k .fill)
    (length : x.len f ≤ y.len f) (e : Reply) :
    driven (query f x k .fill y (bytes f x k .fill) e) 72 := by
  cases e with
  | none => exact pass3Done _ pre length
  | some err =>
    cases err with
    | resize => exact pass3Resize _ pre length
    | sync => exact pass3Sync _ pre length

private theorem pass4Done (y : Layout) (pre : tests f x k .extra)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .extra y (bytes f x k .extra) none) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass4Resize (y : Layout) (pre : tests f x k .extra)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .extra y (bytes f x k .extra) (some .resize)) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass4Sync (y : Layout) (pre : tests f x k .extra)
    (length : x.len f ≤ y.len f) :
    driven (query f x k .extra y (bytes f x k .extra) (some .sync)) 72 :=
  ⟨rfl, rfl, rfl, pre, length⟩

private theorem pass4 (y : Layout) (pre : tests f x k .extra)
    (length : x.len f ≤ y.len f) (e : Reply) :
    driven (query f x k .extra y (bytes f x k .extra) e) 72 := by
  cases e with
  | none => exact pass4Done _ pre length
  | some err =>
    cases err with
    | resize => exact pass4Resize _ pre length
    | sync => exact pass4Sync _ pre length

private theorem computed {r : Route} (ok : Checked f x k r) (e : Reply) :
    driven (query f x k r (after f x k) (target f x k * f.size) e) 72 := by
  rw [← ok.desired]
  have pre := safe ok
  have length := Nat.le_of_lt ok.expanded.length
  cases r with
  | first => exact pass1 _ pre length _
  | whole => exact pass2 _ pre length _
  | fill => exact pass3 _ pre length _
  | extra => exact pass4 _ pre length _

theorem law : Law := by
  intro f x k ok e
  have valid := GrowMath.law _ _ _ ok.math
  exact DeviceCall.law _ _ _ Links.law.allExtendMir.link_grow _
    (passes (computed valid e))

end MVCC.GrowRun
