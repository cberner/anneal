-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksSpec

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

open Driver PlanDelete Direct.Path

-- Enter insert_helper at its first block. Both continuations use
-- the observed child reply. The charge decoder starts at the service
-- cut, where the builder's primitive inputs are available.
def add (ctx : Publish.Context) (p initial : Frame.Code) : Rule :=
  fun child code account =>
    Frame.receive initial child = some code ∧
    match ctx with
    | .leaf t bs =>
      account = fun _ => Publish.leafWrites t bs p.start
    | .branch l bs =>
      account = fun _ => child.bind (Publish.branchWrites l bs p.start)

def adds : List Publish.Context → List Frame.Code → List Frame.Code → List Rule
  | h :: t, p :: ps, a :: rest => add h p a :: adds t ps rest
  | _, _, _ => []

def passive (body : Body) (init : Data → Frame.Start) : Rule :=
  fun child code account =>
    code = ⟨body, init (child.getD unit)⟩ ∧ account = fun _ => some []

def pass (b leaf : Bool) (c : Config) (p : Page) (bs key : Bytes) :=
  passive (Direct.Path.deletion b) (Frame.pass b leaf c p bs key)

def miss (b : Bool) (c : Config) (k : Bytes) : Driver.Search → List Rule
  | .stop p bs _ i q _ =>
    [pass b true c p bs k,
     passive (eraseLeaf b) (Frame.atLeaf b false ⟨c, p, bs, i, q⟩ k)]
  | .frame p bs ps ks i t after =>
    pass b false c p bs k :: passive (eraseBranch b)
      (fun v => Frame.atBranch b false ⟨c, p, bs, ps, ks⟩ i t k v after) ::
    miss b c k t

-- The slot helper can leave a single deferred erase. Use the actual
-- slot reply to decide whether a page was already retired.
def slot (b : Bool) (c : Config) (g : Data) (j : RemovePath.Job) : Rule :=
  fun _ code account =>
    let s : Single := ⟨c, j.a.p, j.a.page, j.a.ids.headD 0, j.a.q⟩
    code = ⟨Direct.CutPath.erase b, Frame.singleStart g b s j.own⟩ ∧
      account = Publish.cutAt j

-- A parent obtains the inputs to the repair from the preceding
-- return. Interpret its service trace at that input. No repair
-- answer or publication log is supplied to the public caller.
def erase (b : Bool) (c : Config) (k : Bytes) (g : Data) :
    Publish.Route → List Rule
  | .tip j =>
    let s : Single := ⟨c, j.a.p, j.a.page, j.a.ids.headD 0, j.a.q⟩
    [pass b true c j.a.p j.a.page k,
     passive (eraseLeaf b) (Frame.atLeaf b true s k), slot b c g j]
  | .branch w op t =>
    let repair : Rule := fun child code account =>
      let v := child.getD unit
      ∃ answer changes,
        Publish.Trail.Charged b w t.search.p op v answer changes ∧
        code = ⟨eraseBranch b, Frame.atBranch b true w.a w.i t.search k v answer⟩ ∧
        account = fun _ => some changes
    pass b false c w.parent w.a.page k :: repair :: erase b c k g t

def rules (fixed : Bool) (c : Config) (k : Bytes) : Subcall → List Rule
  | .idle => []
  | .put ctx ps es => adds ctx ps es
  | .miss t => miss (!fixed) c k t
  | .cut g t => erase (!fixed) c k g t

def Checked (fixed : Bool) (c : Config) (k : Bytes) (e : Engine σ)
    (a : Adapter σ τ) (d : Subcall) (path : List (σ × σ)) (dst : Nat) (y : σ) :=
  let xs := samples fixed e a.abi path
  xs.map Sample.id = d.frames.map (native fixed) ∧
    a.abi.reg y dst = read xs ∧
    ∃ bills, (Charges.groups fixed e a path).reverse = [] :: bills ∧
      Inspect (rules fixed c k d) xs bills

-- Produce a program at every level, even if a local condition on
-- the primitive inputs would otherwise hold vacuously. The second
-- conclusion applies only at a descent in the worker's event list.
def Law (fixed : Bool) (c : Config) (k : Bytes) (q : Schedule) (d : Subcall) :=
  (∀ ys bills, Charges.Each fixed c k ys bills d →
    Prepared (rules fixed c k d) ys bills) ∧
  ∀ (σ τ : Type) (e : Engine σ) (a : Adapter σ τ) path dst y id args out,
    Event.call id args out ∈ q.events → recursive id = true →
    Checked fixed c k e a d path dst y →
      Charges.Observed fixed c k e a d path dst y

end Update.Descent.Blocks
