-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutBuild
import LayoutRead

namespace MVCC.LayoutStack
open FileGrowth LayoutOps DeviceCall

def format (b : Built) : Format :=
  ⟨b.template.size, b.template.pages, b.template.header⟩

def layout (b : Built) : Layout :=
  ⟨b.count, match b.tail with | some r => r.pages | none => 0⟩

def calculate (f : Format) (x : Layout) (k : Nat) :=
  LayoutBuild.query f (after f x k) (target f x k * f.size) (LayoutBuild.branch (after f x k))

structure Stack (M N : Type) where
  compute : Invocation M State
  before : Invocation M State
  measured : Invocation M State
  parent : Invocation N GrowOps.State

-- Use the actual return from calculate for both the inner length
-- check and the layout supplied to the parent. The projections for
-- the parent and child may use different underlying machines.
structure Entered (f : Format) (x : Layout) (k : Nat) (e : GrowOps.Reply)
    {M N} (t : Stack M N) (b : Built) : Prop where
  compute : Started (calculate f x k) t.compute
  value : (t.compute.view.read t.compute.input.after).get 0 = .built b
  before : Started (LayoutRead.length f x) t.before
  measured : Started (LayoutRead.length (format b) (layout b)) t.measured
  parent : Started (GrowRun.query f x k (route f x k) (layout b) (target f x k * f.size) e)
    t.parent

structure Result (f : Format) (x : Layout) (k : Nat) (e : GrowOps.Reply)
    {M N} (t : Stack M N) (b : Built) : Prop where
  exactLayout : b = build f (after f x k)
  same : format b = f ∧ layout b = after f x k
  before : (t.before.view.read t.before.input.after).get 0 = .number (x.len f)
  measured : (t.measured.view.read t.measured.input.after).get 0 =
    .number ((layout b).len (format b))
  nested : (t.compute.view.read t.compute.input.after).calls =
    LayoutBuild.nested f (layout b) (LayoutBuild.branch (layout b))
  used : Started (GrowRun.request f x k e) t.parent
  parent : (t.parent.view.read t.parent.input.after).effects =
    GrowRun.calls f (layout b) (target f x k * f.size) e
  returned : (t.parent.view.read t.parent.input.after).locals 0 = .reply e

abbrev Sample := Stack (ReplayDevice.Tracked State) (ReplayDevice.Tracked GrowOps.State)

structure Checked (f : Format) (x : Layout) (k : Nat) : Prop where
  old : LayoutRead.Checked f x
  newLayout : LayoutRead.Checked f (after f x k)
  construction : LayoutBuild.Constructed f (after f x k) (target f x k * f.size)
  available : ∀ e, ∃ (t : Sample) (b : Built), Entered f x k e t b
  records : ∀ e M N (t : Stack M N) b, Entered f x k e t b → Result f x k e t b

def Law :=
  ∀ f x k, GrowRun.Fits f x k → LayoutMath.row f f.capacity < GrowMath.word → Checked f x k

end MVCC.LayoutStack
