-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardExitSpec

namespace Update.Guard
open Spec Dispatch TreeFlow Driver PlanDelete Direct.Path

-- Re-run the returning path with the complete payload. The controller
-- uses guard 11 to mark the move of this value through the same frames.
def reply (result g : Data) := success (.fields [result, present g])

def Pass (b leaf : Bool) (c : Config) (p : Page) (bs key : Bytes)
    (res g : Data) :=
  let args := Args c p bs key true
  Trace (Direct.Path.deletion b) args
    [.call (memory b) [immutable p bs] (.page bs),
      .call (if leaf then 181 else 190) args (reply res g)] (reply res g)

def AtBranch (b : Bool) (a : Branch) (i : Nat) (p : Page) (page key : Bytes)
    (before after g : Data) :=
  Trace (eraseBranch b) (Args a.c a.p a.page key true)
    [.call (number b) [a.old] (num a.p),
     .call (fixed b) [] (width a.c.keyWidth),
     .call 26 [a.old, width a.c.keyWidth] a.rd,
     .call 139 [a.rd, .bytes key] (.fields [.word i, num p]),
     Direct.Path.load a.c p page,
     .call 191 (Args a.c p page key true) (reply before g),
     .call 189 [helper a.c, a.old, .word i, before] (success after)] (reply after g)

def AtTip (b : Bool) (s : Single) (key : Bytes) (own : Bool) (g : Data) :=
  let res := s.a.completed (one s.i) true own s.a.choice
  Trace (eraseLeaf b) (Args s.c s.p s.page key true)
    (openLeaf b s.c s.p s.page key s.i true ++
      [.call 180 (s.input true false)
        (success (.fields [res, Single.wanted false, g]))]) (reply res g)

def Bubble (b : Bool) (c : Config) (key : Bytes) (g : Data) : Search → Prop
  | .stop p bs _ i q own =>
    let s : Single := ⟨c, p, bs, i, q⟩
    Pass b true c p bs key (s.a.completed (one i) true own s.a.choice) g ∧
    AtTip b s key own g
  | .frame p bs ps ks i t after =>
    Pass b false c p bs key after g ∧
    AtBranch b ⟨c, p, bs, ps, ks⟩ i t.p t.image key
      (t.report c true true) after g ∧ Bubble b c key g t

def Forwarded (b : Direct.Instance) (c : Config) (t : Search) (k : Bytes)
    (sum n : Nat) (res after g : Data) :=
  let start := present (header t.p sum n)
  Direct.Returns c b (Driver.initial c k true start) (some after)
    [Driver.loaded c t.p t.image,
      .call Site.descendDelete (Args c t.p t.image k true) (reply res g),
      Driver.finish c res (n - 1)]
    [] (success (present g)) after

def source (j : RemovePath.Job) :=
  if j.delayed then Kind.pending else if j.own then Kind.shared else Kind.retained

def Deleted (fixed : Bool) (b : Direct.Instance) (c : Config)
    (t : Search) (k : Bytes) (sum n : Nat) (res after : Data)
    (j : RemovePath.Job) (old : Option Bytes) :=
  let start := present (header t.p sum n)
  ∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧ old = some v ∧
    let g := payload c j.a.p j.a.page i v (source j)
    Update.Returned fixed c j.a.p j.a.page i v ∧
    Direct.CutPath.HitWith g (!fixed) ⟨c, j.a.p, j.a.page, i, j.a.q⟩
      true j.own ∧
    j.delayed = Cut.fast true j.own j.a.choice ∧
    Bubble (!fixed) c k g t ∧ t.report c true true = res ∧
    Forwarded b c t k sum n res after g ∧
    Public.Remove fixed c b start after k (present g) ∧
    Reads fixed g v ∧ Drops fixed c g j i ∧
    ∀ held : Store, (j.delayed = true → held j.a.p = some j.a.page) →
      value held g = some v

end Update.Guard
