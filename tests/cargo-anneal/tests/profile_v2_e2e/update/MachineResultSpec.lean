-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineCallSpec
import UpdateFeedSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open Direct.Primitive (Success Returns)

-- The client sees the actual terminal value, including both variant
-- tags. Only payload decoding and the header layout are ABI specific.
structure Result where
  out : Out
  decode : Val → Option Data
  header : Option Data

def Result.Reads (r : Result) (fixed : Bool) (db : Store) : Option Bytes → Prop
  | none => r.out.ret = .adtVal 0 (.tuple [.adtVal 0 (.tuple [])])
  | some v => ∃ raw g,
      r.out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
      r.decode raw = some g ∧ Guard.Reads fixed g v ∧ Guard.value db g = some v

def result {σ : Type} (a : Layout σ) (r : Invocation σ) : Result :=
  ⟨r.output, a.payload r.output.callerMem, a.header r.output.callerMem⟩

-- Combine the supplied wrapper and controller traces into one run.
-- The postcondition uses the observed return and decoded header.
-- Drives in ForwardClientSpec handles a raw return under the local ABI.
def Client {σ : Type} (e : Engine σ) (entry : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (stack : Option (List Data → Prop))
    (calls : Data → List Event) (publish : Option Data)
    (post : Call.Visit → Result → List Event → Prop) :=
  Installed e entry m b ∧ ∀ a service r x, Leave e a entry →
    Successful e a service entry m b init r x →
    Replies m stack calls publish x →
    Observed e a service r x ∧ post x (result a r) r.finish

def Clients (entry : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (stack : Option (List Data → Prop)) (calls : Data → List Event)
    (publish : Option Data) (post : Call.Visit → Result → List Event → Prop) :=
  Client (sequential entry) entry m b init stack calls publish post ∧
  Client (borrows entry) entry m b init stack calls publish post

-- No recursive reply or reservation on empty deletion. First insertion
-- needs exactly one allocated page.
def Empty (fixed : Bool) (c : Config) (del : Direct.Instance) (post : Post) :=
  ∀ s k, Point.typed fixed k →
    Clients (removeId fixed) (Call.cut fixed c absent k) del
      (Driver.initial c k true absent) none (fun _ => []) none
      (fun _ r _ => r.Reads fixed s none ∧ r.header = some absent ∧
        post s 0 none k none none s none 0)

def Creates (fixed : Bool) (c : Config) (ins : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ q buf k v, RemovePath.Inputs c d (a.read x) → Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    Clients (insertId fixed) (Call.put fixed c absent k v) ins
      (initial c (.bytes k) (.bytes v) absent) none
      (fun _ => Direct.spawn c q k v (written c buf k v)) none
      (fun _ r _ => ∀ after, Direct.Run a c x [Grow.singleton q buf k v] after →
        r.Reads fixed (a.read after) none ∧
        r.header = some (present (header q 999 1)) ∧
        post (a.read x) 0 none k (some v) none (a.read after)
          (some (q, BitVec.ofNat 128 999)) 1)

def Misses (fixed : Bool) (c : Config) (cmp : Compare)
    (del : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Feed.Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k →
      let op := Direct.Primitive.miss (f.input c cmp) d (a.read x) c h v.root k
      Success op → ∃ t, Returns op t ∧ t.p = v.root ∧
        let n := v.rows.length
        let m := Call.deleteMethod fixed c t k sum.toNat n
        Clients (removeId fixed) m del (Driver.initial c k true m.before)
          (some (Frame.forwarded (!fixed) false c k absent t))
          (fun y => [Driver.loaded c t.p t.image,
            Event.call Site.descendDelete (Driver.Args c t.p t.image k true) y])
          none (fun _ r _ => ∀ after, Direct.Run a c x [] after →
            r.Reads fixed (a.read after) none ∧ r.header = some m.before ∧
            post (a.read x) h (some v) k none none (a.read after) (some (v.root, sum)) n)

end Update.Machine
