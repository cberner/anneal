-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentTraceSpec

namespace Update.Descent.Charges
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open Direct.Path

-- Read publications in execution order. Each helper return ends
-- one group, including any write on the return itself. The final
-- group records any writes after the last observed pop.
def prepend (rs : List Request) : List (List Request) → List (List Request)
  | [] => [rs]
  | x :: xs => (rs ++ x) :: xs

def groups (fixed : Bool) (e : Engine σ) (a : Adapter σ τ) :
    List (σ × σ) → List (List Request)
  | [] => [[]]
  | edge :: tail =>
    if (capture fixed e a.abi edge).isSome then
      a.published edge :: groups fixed e a tail
    else prepend (a.published edge) (groups fixed e a tail)

-- Pair each batch with its frame in the same outermost-first
-- order as the recorded return values. A branch uses the actual
-- reply of the child when interpreting its own builder calls.
inductive Insert : List Publish.Context → List Frame.Code → List Data →
    List (List Request) → Prop where
  | leaf {t bs} {p : Frame.Code} {y rs} :
    Publish.leafWrites t bs p.start = some rs →
    Insert [.leaf t bs] [p] [y] [rs]
  | branch {l bs ctx} {p : Frame.Code} {ps y ys rs bills child} :
    Insert ctx ps ys bills → ys.head? = some child →
    Publish.branchWrites l bs p.start child = some rs →
    Insert (.branch l bs :: ctx) (p :: ps) (y :: ys) (rs :: bills)

-- The deletion helper forwards an answer without publishing. On
-- a hit, the innermost slot helper owns the leaf edit. Only the
-- branch frame can publish the repairs selected by its child.
inductive Erase (b : Bool) (c : Config) (k : Bytes) (g : Data) :
    Publish.Route → List Data → List (List Request) → Prop where
  | tip {j : RemovePath.Job} {vs bill} :
    Frame.forwarded b true c k g j.start vs →
    vs[2]?.bind (Publish.cutAt j) = some bill →
    Erase b c k g (.tip j) vs [[], [], bill]
  | branch {w op} {child : Publish.Route} {x y ys bill bills answer} :
    Erase b c k g child ys bills →
    Publish.Trail.Charged b w child.search.p op (ys.head?.getD unit) answer bill →
    Frame.Executes ⟨eraseBranch b, Frame.atBranch b true w.a w.i child.search
      k (ys.head?.getD unit) answer⟩ y →
    Frame.Executes ⟨Direct.Path.deletion b, Frame.pass b false c w.parent
      w.a.page k y⟩ x →
    Erase b c k g (.branch w op child) (x :: y :: ys) ([] :: bill :: bills)

def Each (fixed : Bool) (c : Config) (k : Bytes) (ys : List Data)
    (bills : List (List Request)) : Subcall → Prop
  | .idle => False
  | .put ctx ps es => Frame.Nested es ys ∧ Insert ctx ps ys bills
  | .miss t =>
    Frame.forwarded (!fixed) false c k absent t ys ∧
      bills = List.replicate ys.length []
  | .cut saved route => Erase (!fixed) c k saved route ys bills

-- No scheduled value or write list is an argument here. The
-- receiver must read exactly the outermost result. No changes
-- may follow its return within this call.
def Observed (fixed : Bool) (c : Config) (k : Bytes) (e : Engine σ)
    (a : Adapter σ τ) (d : Subcall) (path : List (σ × σ)) (dst : Nat) (y : σ) :=
  ∃ ys bills, Recorded fixed e a.abi d path ys ∧
    a.abi.reg y dst = ys.head? ∧
    (groups fixed e a path).reverse = [] :: bills ∧
    Each fixed c k ys bills d

noncomputable def total (bills : List (List Request)) := bills.reverse.flatten

-- Every successful replay has exactly one such partition. This
-- also distinguishes misplaced writes with the right aggregate.
def Assigned (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall) :=
  ∀ ys rs, d.Runs fixed c k ys rs →
    ∃ bills, Each fixed c k ys bills d ∧ total bills = rs ∧
      ∀ other, Each fixed c k ys other d → other = bills

def Law (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall) :=
  Assigned fixed c k d ∧
  ∀ (σ τ : Type) (e : Engine σ) (a : Adapter σ τ) path dst y,
    Observed fixed c k e a d path dst y → Delivery fixed c k e a d path dst y

end Update.Descent.Charges
