-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCheckSpec
import ReturnBlocks

namespace Update.Machine.ReturnBlocks

-- Ending a temporary's lifetime is valid in a wrapper. Applying the
-- same rule to the result, root slot or worker must fail the check.
example : wrapperReturn ⟨[.storageDead 3], .return_, false⟩ = true := by rfl
example : wrapperReturn ⟨[.storageDead 0], .return_, false⟩ = false := by rfl
example : wrapperReturn ⟨[.storageDead 1000], .return_, false⟩ = false := by rfl
example : workerReturn ⟨[], .return_, false⟩ = true := by rfl
example : workerReturn ⟨[], .return_, true⟩ = false := by rfl
example : workerReturn ⟨[.storageDead 3], .return_, false⟩ = false := by rfl
example : workerReturn ⟨[.storageDead 3], .goto 0, false⟩ = true := by rfl

-- Reject either direction of disagreement about a worker pop.
example : aligned ⟨[], .return_, false⟩ .return_ = true := by rfl
example : aligned ⟨[], .return_, false⟩ (.jump 1) = false := by rfl
example : aligned ⟨[], .goto 1, false⟩ .return_ = false := by rfl
example : aligned ⟨[], .goto 1, false⟩ (.jump 1) = true := by rfl

-- A cleanup or an unhandled terminator is never an ordinary
-- worker return.
example : site true ⟨[], .return_, false⟩ = true := by rfl
example : site false ⟨[], .return_, true⟩ = false := by rfl
example : site true ⟨[], .goto 1, false⟩ = true := by rfl
example : site false ⟨[], .unwindResume, false⟩ = false := by rfl

-- A recognized operation can resume after the call. Neither an
-- absent successor nor a different library operation is covered.
example : wrapperOp (.coreCall .arcServiceRef [] ⟨2, []⟩ (some 3)
    .unreachable) = true := by rfl
example : wrapperOp (.coreCall .arcServiceRef [] ⟨2, []⟩ none
    .unreachable) = false := by rfl
example : wrapperOp (.coreCall .sliceLen [] ⟨2, []⟩ (some 3)
    .unreachable) = false := by rfl

-- From the continuation at block 2, a passive call can still run.
-- Reject a second edit or a path back to the edit, even when it is
-- reached through a single arm or the default of a switch.
example : staysPast 34 2 (.call 33 [] ⟨0, []⟩ (some 3) .unreachable) =
    true := by rfl
example : staysPast 34 2 (.call 34 [] ⟨0, []⟩ (some 3) .unreachable) =
    false := by rfl
example : staysPast 34 2 (.goto 1) = false := by rfl
example : staysPast 34 2 (.switchInt (.copy ⟨3, []⟩) ⟨[(0, 2)], 3⟩) =
    true := by rfl
example : staysPast 34 2 (.switchInt (.copy ⟨3, []⟩) ⟨[(0, 1)], 3⟩) =
    false := by rfl
example : staysPast 34 2 (.switchInt (.copy ⟨3, []⟩) ⟨[(0, 2)], 1⟩) =
    false := by rfl

-- The default matters as much as the explicit arms. Neither the
-- first arm alone nor agreement between two arms suffices.
open Trusted.MirAst Trusted.MirSemantics

private def branch (a b fallback : Nat) : TerminatorKind :=
  .switchInt (.move ⟨0, []⟩) ⟨[(0, a), (1, b)], fallback⟩

example : Caller.choice (branch 7 7 7) = false := by rfl
example : Caller.choice (branch 7 8 7) = true := by rfl
example : Caller.choice (branch 7 7 8) = true := by rfl
example : Caller.choice (.goto 1) = false := by rfl

-- Hold the switch and the frame fixed. Change or omit only the
-- projected value, including a value with the same low byte.
private noncomputable def agrees (b : Body) (f : FrameState) (mem : MemoryState)
    (v : Option Dispatch.Data) :=
  Caller.sameDiscr { b with locals := [.int .i8 false] }
    { f with locals := [.immediate (some (.scalar ⟨.i8, false, 1⟩))] }
    mem (fun _ => v) (branch 7 8 6)

example (b f m) : agrees b f m (some (.word 1)) = true := by rfl
example (b f m) : agrees b f m (some (.word 0)) = false := by rfl
example (b f m) : agrees b f m (some (.word 257)) = false := by rfl
example (b f m) : agrees b f m none = false := by rfl

-- Drop flags and core predicates use Boolean switches. A value
-- with the right low bit alone cannot stand in for the live flag.
private noncomputable def flag (b : Body) (f : FrameState) (mem : MemoryState)
    (live : Bool) (i : Nat) :=
  Caller.sameDiscr { b with locals := [.bool] }
    { f with locals := [.immediate (some (.bool live))] }
    mem (fun _ => some (.word i)) (branch 7 8 6)

example (b f m) : flag b f m false 0 = true := by rfl
example (b f m) : flag b f m true 1 = true := by rfl
example (b f m) : flag b f m false 1 = false := by rfl
example (b f m) : flag b f m true 3 = false := by rfl

-- Hold the raw instruction fixed and change just the projected
-- input, one destination, the order or the default.
private def chose (x : Direct.Arg) (arms : List (Nat × Nat)) (last : Nat) :=
  WorkerRoute.accepts (branch 7 8 6) (.switch x arms last)

example : chose (.move ⟨0, []⟩) [(0, 7), (1, 8)] 6 = true := by rfl
example : chose (.move ⟨1, []⟩) [(0, 7), (1, 8)] 6 = false := by rfl
example : chose (.copy ⟨0, []⟩) [(0, 7), (1, 8)] 6 = false := by rfl
example : chose (.move ⟨0, []⟩) [(0, 7), (1, 6)] 6 = false := by rfl
example : chose (.move ⟨0, []⟩) [(1, 8), (0, 7)] 6 = false := by rfl
example : chose (.move ⟨0, []⟩) [(0, 7), (1, 8)] 8 = false := by rfl
example : WorkerRoute.accepts (.goto 6) (.jump 6) = true := by rfl
example : WorkerRoute.accepts (.goto 6) (.jump 7) = false := by rfl

private def guardStep (next : Nat) :=
  WorkerRoute.accepts (.assert (.move ⟨0, []⟩) false (.overflow .add) 3 .unreachable)
    (.check (.move ⟨0, []⟩) false next)

example : guardStep 3 = true := by rfl
example : guardStep 4 = false := by rfl

private def library (next : Nat) :=
  WorkerRoute.accepts (.coreCall .sliceLen [] ⟨9, []⟩ (some 7) .unreachable)
    (.call .len [] 9 next)

example : library 7 = true := by rfl
example : library 6 = false := by rfl

-- A direct wrapper call carries the callee, result place and
-- continuation together. Move just one of them at a time.
private def forward : Trusted.MirAst.TerminatorKind :=
  .call 34 [] ⟨4, []⟩ (some 2) .unreachable

example : Route (fun _ => none) forward (.invoke 34 [] 4 2) := ⟨[], rfl⟩
example : ¬Route (fun _ => none) forward (.invoke 33 [] 4 2) := by
  rintro ⟨_, eq⟩
  cases eq
example : ¬Route (fun _ => none) forward (.invoke 34 [] 5 2) := by
  rintro ⟨_, eq⟩
  cases eq
example : ¬Route (fun _ => none) forward (.invoke 34 [] 4 3) := by
  rintro ⟨_, eq⟩
  cases eq

-- A service reply may leave the active child untouched and still
-- lose its caller. Inspect all four fields of the return link.
private def returning (e : Engine Unit) (f g : FrameState)
    (id pc : Nat) (dst : Place) (j : Nat) : Engine Unit :=
  { e with
    active := fun _ => some { f with retDst? := some dst, retTarget? := some j }
    suspended := fun _ => some { g with sysrootOp? := none, defId := id, blockIdx := pc } }

example (e f g) :
    Caller.parked (returning e f g 7 3 ⟨4, []⟩ 2) 7 3 4 2 () = true := by rfl
example (e f g) :
    Caller.parked (returning e f g 6 3 ⟨4, []⟩ 2) 7 3 4 2 () = false := by rfl
example (e f g) :
    Caller.parked (returning e f g 7 1 ⟨4, []⟩ 2) 7 3 4 2 () = false := by rfl
example (e f g) :
    Caller.parked (returning e f g 7 3 ⟨5, []⟩ 2) 7 3 4 2 () = false := by rfl
example (e f g) :
    Caller.parked (returning e f g 7 3 ⟨4, []⟩ 1) 7 3 4 2 () = false := by rfl

-- Entry 34 is the helper for this wrapper. The allocation service
-- in the same capture cannot establish the internal-call premise.
example : Caller.CallPush.Internal (sequential (insertId true)) 34 := rfl
example : Caller.CallPush.Internal (borrows (insertId true)) 34 := rfl
example : ¬Caller.CallPush.Internal (sequential (insertId true)) 59 := by
  intro h
  cases h
example : ¬Caller.CallPush.Internal (borrows (insertId true)) 59 := by
  intro h
  cases h

-- The child can write slot zero or a temporary while zero is absent.
-- It must not overwrite the ghost slot that tracks the shared root.
example (t : Dispatch.Regs) (dst : Nat) :
    EditCheck.destination t dst = true ↔
      dst ≠ 1000 ∧ (dst = 0 ∨ t 0 = none) := by
  unfold EditCheck.destination
  exact decide_eq_true_iff
example : EditCheck.destination (fun _ => none) 3 = true := by rfl
example : EditCheck.destination (fun _ => none) 1000 = false := by rfl
example : EditCheck.destination (fun _ => some (.word 1)) 3 = false := by rfl
example : EditCheck.destination (fun _ => some (.word 1)) 0 = true := by rfl

end Update.Machine.ReturnBlocks

namespace Update.Machine.Payment.Examples
open Spec Dispatch TreeFlow PageLog EditCheck

-- Consume the actual input of the two changes, independently of a
-- tree proof. A copy followed by retirement has different effects
-- from a retirement followed by a copy.
private def old : Page := ⟨0, 1, 0⟩
private def fresh : Page := ⟨0, 2, 0⟩
private def data : Bytes := [1, 2]
private def copy : Request := ⟨fresh, .copyBranch old [] []⟩
private def free : Request := ⟨old, .retire⟩
private def c : Config := ⟨4096, none, none, fun _ _ => False⟩

-- The projected writer has five result variants. The new checksum
-- of a built page differs from that of a promoted child.
example : stamp c .empty = some ⟨gone, 0, absent, []⟩ := by rfl
example : stamp c (.keep old 3) =
    some ⟨subtree old, 3, present (header old 999 3), [setRoot old 999 3]⟩ := by rfl
example : stamp c (.promote (old, 11) 3) =
    some ⟨collapse old 11, 3, present (header old 11 3), [setRoot old 11 3]⟩ := by rfl
example : (stamp c (.branch ⟨[(old, 11), (fresh, 12)], [[7]]⟩
    ⟨0, 3, 0⟩ 3)).map Stamp.root =
    some (present (header ⟨0, 3, 0⟩ 999 3)) := by rfl

private def cutting (ids : List Nat) (single : Bool) :=
  stamp c (.leaf old [1, 0, 3, 0] ids single fresh)

example : (cutting [1] true).map Stamp.reply =
    some (pendingLeaf [1, 0, 3, 0] (one 1)) := by rfl
example : (cutting [0, 2] false).map Stamp.count = some 1 := by rfl
example : cutting [0, 2] true = none := by rfl
example : cutting [] false = none := by rfl
example : cutting [1, 1] false = none := by rfl
example : cutting [2, 1] false = none := by rfl
example : cutting [3] true = none := by rfl
example : cutting [0, 1, 2, 3] false = none := by rfl

private noncomputable def valid :=
  check c (fun _ _ => some data) 0 [copy, free]

example : valid [(fresh, some data), (old, none)] = true := by rfl
example : valid [(old, none), (fresh, some data)] = false := by rfl
example : valid [(fresh, some [1]), (old, none)] = false := by rfl
example : valid [(fresh, some data)] = false := by rfl
example : valid [(fresh, none), (old, none)] = false := by rfl
example : valid [(fresh, some data), (old, some [])] = false := by rfl
example : valid [(fresh, some data), (old, none), (old, none)] = false := by rfl
example : valid [(fresh, some data), (⟨1, 1, 0⟩, none)] = false := by rfl

-- The second copy reads the first one's destination. The original
-- allocation contains different bytes at this address.
private def third : Page := ⟨0, 3, 0⟩
private def versions : Nat → Store
  | 0 => put (put (fun _ => none) old (some data)) fresh (some [8, 7])
  | _ => put (put (fun _ => none) old (some data)) fresh (some data)

private noncomputable def copies (out : Bytes) :=
  check c versions 0 [copy, ⟨third, .copyBranch fresh [] []⟩]
    [(fresh, some data), (third, some out)]

example : copies data = true := by rfl
example : copies [8, 7] = false := by rfl

-- An in-place insertion must read the version preceding the write.
-- Reading the result as input instead would insert the pair twice.
private def before : Bytes := [1, 0, 1, 0, 7, 8, 0, 0, 0, 0]
private def after : Bytes := [1, 0, 2, 0, 7, 9, 8, 10, 0, 0]
private def writing (i : Nat) :=
  put (fun _ => none) old (some (if i == 0 then before else after))
private noncomputable def insertion (i : Nat) :=
  check { c with keyWidth := some 1, valueWidth := some 1 } writing i
    [⟨old, .insert [([7], [8])] [] [9] [10]⟩] [(old, some after)]

example : insertion 0 = true := by rfl
example : insertion 1 = false := by rfl

private def bill : Schedule := ⟨[], [], [], none, [copy], [free]⟩
private def during (id : Nat) := Direct.Transfer.call id [] 0 0

example : timed bill (during Site.descendInsert) 0 1 = true := by rfl
example : timed bill (during Site.descendInsert) 1 2 = false := by rfl
example : timed bill (during Site.buildBranch) 1 2 = true := by rfl
example : timed bill (during Site.buildBranch) 0 1 = false := by rfl
example : timed bill (during Site.getPage) 0 1 = false := by rfl
example : timed bill (during Site.getPage) 2 2 = true := by rfl
example : timed bill (during Site.getPage) 3 3 = false := by rfl
example : covers bill id (during Site.descendDelete) 0 0 1
    [(0, 1), (1, 0), (0, 1)] = false := by rfl

-- No path witness or decoded answer enters this use of the law.
theorem oneStep (law : Law) {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
    {db : Direct.Backend τ} {h : History τ} {pos : σ → Nat} {x y : σ}
    (real : h.Valid db) (ok : h.accepts db c bill = true)
    (basis : Tracks a bill h pos)
    (step : Next e a.service x y) (depth : e.depth y = e.depth x)
    (fromZero : pos x = 0) (toOne : pos y = 1) :
    Direct.Run db c (a.state x) [copy] (a.state y) := by
  have approved : covers bill pos (during Site.descendInsert) x x y [(x, y)] = true := by
    simp only [covers, List.all_cons, List.all_nil, ordered, fromZero, toOne]
    rfl
  have paid := law σ τ e a db c bill h pos real ok basis _ x x y _
    (.stop step depth) approved
  have run := paid.2.1 (x, y) (.head _)
  rw [basis.2] at run
  simp only [charges, fromZero, toOne] at run
  exact run

end Update.Machine.Payment.Examples

namespace EditCheck.Worker
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine

example : expected Site.keyWidth [] Site.keyWidth [] = true := by rfl
example : expected Site.keyWidth [] Site.buildLeaf [] = false := by rfl
example : expected Site.buildLeaf [leafBuilder] Site.buildLeaf [unit] = false := by rfl

-- Keep the event, arguments and reply fixed and change only the
-- actual target. Width and finish use distinct raw numbers.
example : callMatches (invokes true Site.keyWidth) 45 [] [] = true := by rfl
example : callMatches (invokes true Site.keyWidth) 144 [] [] = false := by rfl
example : callMatches (invokes true Site.finish) 144 [unit] [unit] = true := by rfl
example : callMatches (invokes true Site.finish) 45 [unit] [unit] = false := by rfl
example : callMatches (invokes false Site.keyWidth) 45 [] [] = false := by rfl
example : callMatches (invokes false Site.keyWidth) 41 [] [] = true := by rfl

-- Test the shape of a partial branch with one more child than
-- keys. A 512 KiB page can hold 4096 children and 4095 u64 keys.
-- Repeat a separator because this tests argument comparison alone.
-- A change to the last child must still be observable.
private def lastChild : Nat → Nat → List Data
  | 0, j => [child ⟨0, j, 0⟩ 0]
  | n + 1, j => child ⟨0, n, 0⟩ 0 :: lastChild n j

private def separators : Nat → List Data
  | 0 => []
  | n + 1 => .bytes [1, 0, 0, 0, 0, 0, 0, 0] :: separators n

private theorem partsMatch (n : Nat) :
    compare (lastChild n 4095) (lastChild n 4095) = true ∧
    compare (lastChild n 4095) (lastChild n 4096) = false ∧
    compare (separators n) (separators n) = true := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have ok : sameValue (child ⟨0, n, 0⟩ 0) (child ⟨0, n, 0⟩ 0) = true := by
      simp only [child, number, sameValue, compare, Nat.beq_refl, Bool.true_and]
    rw [lastChild, lastChild, separators, compare, compare, compare,
      ok, ih.1, ih.2.1, ih.2.2]
    exact ⟨rfl, rfl, rfl⟩

private def branching (n j : Nat) : List Data :=
  [.alias 1000, .tagged 3 [.vector (lastChild n j), .vector (separators n)], .word 3]

private theorem checkLast (n : Nat) :
    callMatches (invokes true Site.finish) 144 (branching n 4095) (branching n 4095) = true ∧
    callMatches (invokes true Site.finish) 144 (branching n 4095) (branching n 4096) = false := by
  simp only [callMatches, branching, compare, sameValue, Nat.beq_refl,
    (partsMatch n).1, (partsMatch n).2.1, (partsMatch n).2.2]
  exact ⟨rfl, rfl⟩

example :
    callMatches (invokes true Site.finish) 144 (branching 4095 4095) (branching 4095 4095) = true ∧
    callMatches (invokes true Site.finish) 144 (branching 4095 4095) (branching 4095 4096) = false :=
  checkLast 4095

example : matchesData (some (.test True)) (.test True) = false := by rfl

example : Case.isRelease true 17 = true := by rfl
example : Case.isRelease true 45 = false := by rfl
example : Case.isRelease false 135 = true := by rfl
example : Case.isRelease false 139 = false := by rfl

example : complete [] [] 0 0 = true := by rfl
example : complete [.call Site.keyWidth [] (.column (some 8))] [] 0 0 = false := by rfl
example : complete [] [unit] 0 0 = false := by rfl
example : complete [] [] 1 2 = false := by rfl
example : events [.copy [] 0 0 []] [.copy [] 0 0 []] = false := by rfl
example : events [.call 44 [] unit] [.call 44 [] unit] = true := by rfl
example : events [.call 44 [] unit] [.call 44 [] (.word 0)] = false := by rfl

end EditCheck.Worker
