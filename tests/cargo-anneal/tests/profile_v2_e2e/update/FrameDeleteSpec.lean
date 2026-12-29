-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStackSpec
import GuardRemoveSpec

namespace Update.Frame
open Spec Dispatch TreeFlow Driver PlanDelete Direct.Path

def beginAt (args : List Data) (es : List Event) : Start :=
  ⟨0, init args, events es⟩

-- This links only the body, locals and external calls. In particular
-- no expected reply, test result or control-flow choice is an input.
def Stacked (b : Trusted.MirAst.Body) (x : Start) (ps : List Code) :
    List Code → Prop :=
  fun chain => chain = ⟨b, x⟩ :: ps

def singleAnswer (s : Single) (own : Bool) (g : Data) :=
  success (.fields [s.a.completed (one s.i) true own s.a.choice,
    Single.wanted false, g])

section
open Direct.CutPath

def tailCalls (g : Data) (b : Bool) (s : Single) (own : Bool) :=
  if own then borrow ::
    (events [.call 166 [allocator s.c, num s.p, tracking] unit] ++
      .skip 119 [.page s.page, s.keySpan] ::
      events [.call 22 [.page s.page, s.valueSpan] g])
  else .skip 120 [s.a.old, s.keySpan] ::
    (events [Direct.CutPath.number b s] ++
      queue s.p :: events [.call 24 [s.a.old, s.valueSpan] g])

def singleStart (g : Data) (b : Bool) (s : Single) (own : Bool) : Start :=
  let d := s.a.choice
  let calls := [Event.call (memory b) [s.a.old] (.page s.page),
    .call (fixed b) [] (width s.c.keyWidth),
    .call (fixed b) [] (width s.c.valueWidth),
    .call 49 [.page s.page, width s.c.keyWidth, width s.c.valueWidth] s.a.rd,
    .call 50 [s.a.rd] (.word s.a.n),
    .call 177 [helper s.c, s.a.rd, s.a.ix] (s.a.result d),
    Direct.CutPath.number b s,
    .call 179 [allocator s.c, num s.p] (boolean own)] ++ decision g b s true own d
  let start := events calls
  ⟨0, init (s.input true false),
    if Cut.fast true own d then start else start ++ tailCalls g b s own⟩

end

-- The inner helper returns to the leaf or branch controller.
-- The controller returns through delete_helper. In both places the
-- service response must come from the preceding frame's execution.
def pass (b leaf : Bool) (c : Config) (p : Page) (bs key : Bytes)
    (out : Data) :=
  let args := Args c p bs key true
  beginAt args [.call (memory b) [immutable p bs] (.page bs),
    .call (if leaf then 181 else 190) args out]

def atLeaf (b hit : Bool) (s : Single) (key : Bytes) (v : Data) :=
  beginAt (Args s.c s.p s.page key true)
    (openLeaf b s.c s.p s.page key s.i hit ++
      if hit then [.call 180 (s.input true false) v]
      else [.call (number b) [s.a.old] (num s.p), Direct.Path.release s.p s.page])

def atBranch (b hit : Bool) (a : Branch) (i : Nat) (t : Search)
    (key : Bytes) (out after : Data) :=
  -- Call 189 receives the result inside the reply of call 191.
  -- A malformed reply cannot supply a successful repair event.
  let repair := match out with
    | .tagged 0 [.fields [before, _]] =>
      [Event.call 189 [helper a.c, a.old, .word i, before] (success after)]
    | _ => []
  beginAt (Args a.c a.p a.page key true)
    ([.call (number b) [a.old] (num a.p),
      .call (fixed b) [] (width a.c.keyWidth),
      .call 26 [a.old, width a.c.keyWidth] a.rd,
      .call 139 [a.rd, .bytes key] (.fields [.word i, num t.p]),
      load a.c t.p t.image, .call 191 (Args a.c t.p t.image key true) out] ++
      if hit then repair
      else [Direct.Path.release a.p a.page])

def response (hit : Bool) (g v : Data) :=
  if hit then Guard.reply v g else Driver.answer v false

def ReturnVia (b leaf : Bool) (c : Config) (p : Page) (bs key : Bytes)
    (controller : Start) (child chain : List Code) :=
  ∃ layer out, Stacked (if leaf then eraseLeaf b else eraseBranch b)
    controller child layer ∧ Answers layer out ∧
    Stacked (deletion b) (pass b leaf c p bs key out) layer chain

def CutCalls (b hit : Bool) (c : Config) (key : Bytes) (g : Data) :
    Search → List Code → Prop
  | .stop p bs _ i q own, chain =>
    let s : Single := ⟨c, p, bs, i, q⟩
    let v := singleAnswer s own g
    ∃ child, (if hit then Stacked (Direct.CutPath.erase b)
      (singleStart g b s own) [] child ∧ Answers child v else child = []) ∧
      ReturnVia b true c p bs key (atLeaf b hit s key v) child chain
  | .frame p bs ps ks i t after, chain =>
    let out := response hit g (t.report c true hit)
    ∃ child, CutCalls b hit c key g t child ∧ Answers child out ∧
      ReturnVia b false c p bs key
        (atBranch b hit ⟨c, p, bs, ps, ks⟩ i t key out after) child chain

def Deletion (byte hit : Bool) (c : Config) (key : Bytes) (g : Data)
    (t : Search) (res : Data) :=
  ∃ ps, CutCalls byte hit c key g t ps ∧ Answers ps (response hit g res)

-- A client can supply the whole list of dynamic returns. Each
-- continuation receives the actual child value. In particular it
-- does not need a proof of Answers for any part of that list.
def pair (b leaf : Bool) (c : Config) (p : Page) (bs key : Bytes)
    (build : Data → Start) (lower : List Data → Prop) : List Data → Prop
  | x :: y :: ys =>
    lower ys ∧
    Executes ⟨if leaf then eraseLeaf b else eraseBranch b,
      build (ys.head?.getD unit)⟩ y ∧
    Executes ⟨deletion b, pass b leaf c p bs key y⟩ x
  | _ => False

def leafResult (b hit : Bool) (s : Single) (own : Bool) (g : Data) :
    List Data → Prop :=
  if hit then fun out =>
    match out with
    | [v] => Executes ⟨Direct.CutPath.erase b, singleStart g b s own⟩ v
    | _ => False
  else fun out => out = []

def forwarded (b hit : Bool) (c : Config) (key : Bytes) (g : Data) :
    Search → List Data → Prop
  | .stop p bs _ i q own =>
    let s : Single := ⟨c, p, bs, i, q⟩
    pair b true c p bs key (atLeaf b hit s key) (leafResult b hit s own g)
  | .frame p bs ps ks i t after =>
    pair b false c p bs key
      (fun v => atBranch b hit ⟨c, p, bs, ps, ks⟩ i t key v after)
      (forwarded b hit c key g t)

end Update.Frame
