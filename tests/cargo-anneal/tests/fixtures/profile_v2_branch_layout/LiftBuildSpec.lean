-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafActionSpec
import BatchWriteSpec

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Layer where
  a : Branch
  sum : BitVec 128
  key : Bytes
  value : Bytes
  right : Bool
  i : Nat
  child : Page
  data : Bytes

def forward (r : Result) (x : Child) (other : Option (Bytes × Child)) : Result :=
  ⟨x, other, r.inserted, r.old⟩

def patch (page : Bytes) (i : Nat) (x : Child) :=
  let m := Data.fields [.page page]
  [Event.call Site.branchMut [.page page] m,
   .call Site.writeChild [m, .word i, num x.1, .word x.2.toNat] unit]

namespace Layer

def c (l : Layer) := l.a.c
def p (l : Layer) := l.a.p
def root (l : Layer) : Child := (l.p, l.sum)
def parent (l : Layer) : Source :=
  ⟨l.c, l.p, l.a.page, l.sum, 0, l.key, l.value⟩
def childSource (l : Layer) : Source :=
  ⟨l.c, l.child, l.data, l.a.sum l.i, 0, l.key, l.value⟩
def last (l : Layer) := decide (l.i = l.a.ps.length - 1)
def rightmost (l : Layer) := l.right && l.last

def choose (l : Layer) :=
  Event.call Site.childForKey [l.a.rd, .bytes l.key] (.fields [.word l.i, num l.child])

def descend (l : Layer) (r : Result) :=
  [LeafCall.memory l.parent, LeafCall.kw l.parent, l.a.openPage,
    l.choose, l.a.checksum l.i, readRoot l.childSource] ++
    (if l.right then [l.a.count] else []) ++
    [Event.call Site.descendInsert (l.childSource.call l.rightmost) (success r.arg)]

def called (l : Layer) (r : Result) (es : List Event) (out : Result) :=
  Trace body_102 (l.parent.call l.right) (l.descend r ++ es) (success out.arg)

def offsets (l : Layer) (r : Result) :=
  [(1, helper l.c), (2, l.a.old), (3, .word l.sum.toNat), (584, l.a.rd),
    (588, .word l.i), (589, num l.child), (593, .word (l.a.sum l.i).toNat),
    (597, r.arg)]

def back (l : Layer) (r out : Result) (pc : Nat) :=
  Run body_102 (success out.arg) pc (Dispatch.pack (l.offsets r))

def Same (l : Layer) (r : Result) :=
  r.left.1 = l.child ∧ r.left.2.toNat = (l.a.sum l.i).toNat

def compare (l : Layer) (r : Result) :=
  Event.call Site.equal [num r.left.1, num l.child] (.test (r.left.1 = l.child))

def kept (l : Layer) (r : Result) :=
  l.called r [l.compare r, l.a.readNumber] (forward r l.root none)

def gate (l : Layer) (r : Result) (own : Bool) :=
  [l.compare r, l.a.readNumber, l.a.permission own]

def inplace (l : Layer) (r : Result) :=
  l.called r (l.gate r true ++
    [l.a.readNumber, l.a.acquire, Event.call Site.memoryMut [writable l.p] (.page l.a.page)] ++
    patch l.a.page l.i r.left ++ [Event.call Site.builtNumber [writable l.p] (num l.p)])
    (forward r (l.p, stale) none)

def copied (l : Layer) (r : Result) (q : Page) (buf : Bytes) :=
  let mem := LeafCall.memory l.parent
  let alloc := Event.call Site.allocate [allocator l.c, .word l.a.page.length, tracking]
    (success (writable q))
  l.called r (l.gate r false ++
    [l.a.readNumber, mem, alloc, .call Site.memoryMut [writable q] (.page buf),
     mem, .copy buf 0 buf.length l.a.page, .call Site.memoryMut [writable q] (.page l.a.page)] ++
    patch l.a.page l.i r.left ++
    [Event.call Site.builtNumber [writable q] (num q), released l.c l.p])
    (forward r (q, stale) none)

end Layer

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def Base (l : Layer) (d : Directory) (s : Store) :=
  Supported l.c ∧ Disjoint d ∧ Present l.c s d ∧
    d l.p = some (.branch l.a.ps l.a.ks) ∧ s l.p = some l.a.page ∧
    l.a.ps[l.i]? = some l.child

def Visited (l : Layer) :=
  l.a.Access ∧ l.i < l.a.ps.length ∧ l.a.ps.length = l.a.ks.length + 1 ∧
    l.a.ps.length + 1 < 2 ^ 64

def edit (l : Layer) (r : Result) : Op :=
  .redirect l.a.ps l.a.ks l.i r.left.1 r.left.2

def Copy (l : Layer) (d : Directory) (q : Page) (buf : Bytes) :=
  Storage l.c d q buf l.a.page.length ∧ buf.length = l.a.page.length

def copiedSteps (l : Layer) (r : Result) (q : Page) : List Request :=
  [⟨q, .copyBranch l.p l.a.ps l.a.ks⟩, ⟨q, edit l r⟩, ⟨l.p, .retire⟩]

-- Start from the parent image current after the recursive call.
-- The result supplies an actual child and its checksum, which need
-- not be the deferred checksum when the lower layer takes a fast path.
def NoSibling : Prop :=
  ∀ l d s r, Base l d s → r.sibling = none → r.left.1.valid →
    Visited l ∧ Equality r.left.1 l.child ∧
    (l.Same r → l.kept r ∧ Verified l.c d s []) ∧
    (¬l.Same r →
      l.inplace r ∧ Verified l.c d s [⟨l.p, edit l r⟩] ∧
      ∀ q buf, Copy l d q buf → l.copied r q buf ∧
        Verified l.c d s (copiedSteps l r q))

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

-- Compute the builder vectors and the MIR calls from the same stream.
-- A saved page contributes its original checksum at the read index.
inductive Item where
  | node (x : Child)
  | key (k : Bytes)
  | keep (i : Nat) (p : Page)
  | copy (i : Nat) (k : Bytes)

def keys : List Item → List Bytes
  | [] => []
  | .node _ :: xs | .keep _ _ :: xs => keys xs
  | .key k :: xs | .copy _ k :: xs => k :: keys xs

def nodes (a : Branch) : List Item → List Child
  | [] => []
  | .key _ :: xs | .copy _ _ :: xs => nodes a xs
  | .node x :: xs => x :: nodes a xs
  | .keep i p :: xs => (p, a.sum i) :: nodes a xs

def readKey (a : Branch) (i : Nat) (k : Bytes) :=
  Event.call Site.key [a.rd, .word i] (present (.bytes k))

def events (a : Branch) : List Item → List Event
  | [] => []
  | .node x :: xs => pushChild x :: events a xs
  | .key k :: xs => pushKey Site.pushBorrowed k :: events a xs
  | .keep i p :: xs =>
    a.child i p :: a.checksum i :: pushChild (p, a.sum i) :: events a xs
  | .copy i k :: xs =>
    readKey a i k :: pushKey Site.pushSlice k :: events a xs

structure Add where
  l : Layer
  r : Result
  k : Bytes
  y : Child

namespace Add

def a (b : Add) := b.l.a
def sibling (b : Add) := { b.r with sibling := some (b.k, b.y) }

def emit (b : Add) (i : Nat) (p : Page) (tail : List Item) :=
  if i = b.l.i then
    Item.node b.r.left :: .key b.k :: .node b.y :: tail
  else Item.keep i p :: tail

def tail (b : Add) (i : Nat) : List Page → List Bytes → List Item
  | p :: ps, k :: ks =>
    .copy i k :: b.emit (i + 1) p (b.tail (i + 1) ps ks)
  | _, _ => []

def plan (b : Add) :=
  match b.a.ps with
  | [] => []
  | p :: ps => b.emit 0 p (b.tail 0 ps b.a.ks)

def parts (b : Add) : Parts := ⟨nodes b.a b.plan, keys b.plan⟩

def prepare (b : Add) :=
  [b.a.count, Event.call Site.keyWidth [] (width b.l.c.keyWidth),
    Branch.create b.l.c (b.a.ps.length + 1)]

def split (b : Add) :=
  splitBranch b.l.c b.parts.keys.length b.parts.keys.flatten.length

def finish (b : Add) (es : List Event) :=
  Event.call Site.splitBranchTest [branchBuilder] (.test b.split) ::
    (es ++ [b.a.readNumber, released b.l.c b.l.p])

-- Read the first child separately, before opening the range 1..n.
def gather (b : Add) (p : Page) (ps : List Page) (es : List Event) :=
  let loop := b.tail 0 ps b.a.ks
  b.prepare ++ (events b.a (b.emit 0 p []) ++
    b.a.count :: (events b.a loop ++ b.finish es))

end Add

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def splitPages (x y : Page) (k : Bytes) :=
  [Event.call Site.splitBranch [branchBuilder] (success (.fields [writable x, .bytes k, writable y])),
   Event.call Site.builtNumber [writable x] (num x), .call Site.ownBytes [.bytes k] (.bytes k),
   .call Site.builtNumber [writable y] (num y)]

def built (b : Add) (es : List Event) (out : Result) :=
  ∃ p ps, b.a.ps = p :: ps ∧ b.l.called b.sibling (b.gather p ps es) out

def grow (b : Add) (p : Page) :=
  built b (Branch.build p) (forward b.r (p, stale) none)

def promote (b : Add) (p q : Page) (k : Bytes) :=
  built b (splitPages p q k) (forward b.r (p, stale) (some (k, q, stale)))

-- Up to two neighboring branches and one separator can reach a
-- single split. Insertion into one branch only adds one separator.
structure Fits (c : Config) (b : Parts) : Prop where
  count : b.nodes.length = b.keys.length + 1
  limit : b.keys.length ≤ 131071
  valid : childrenValid b.pages
  width : Width c.keyWidth b.keys
  lengths : Keys b.keys

def storage (c : Config) (d : Directory) (g : Rebuild.Grant) (ks : List Bytes) :=
  Storage c d g.p g.buf (BranchBuild.size c.keyWidth ks) ∧
    Narrow.BranchSuccess c ks

def mid (b : Parts) := Nat.div b.keys.length 2
def leftKeys (b : Parts) := b.keys.take (mid b)
def rightKeys (b : Parts) := b.keys.drop (mid b + 1)
def single (b : Parts) (g : Rebuild.Grant) : Request :=
  ⟨g.p, b.build g.buf⟩

def left (b : Parts) (g : Rebuild.Grant) : Request :=
  ⟨g.p, .buildBranch g.buf (b.pages.take (mid b + 1)) (leftKeys b)
    (nodeSum b.nodes)⟩

def right (b : Parts) (h : Rebuild.Grant) : Request :=
  ⟨h.p, .buildBranch h.buf (b.pages.drop (mid b + 1)) (rightKeys b)
    (fun j => nodeSum b.nodes (mid b + 1 + j))⟩

def Keep (c : Config) (d : Directory) (s : Store) (rs : List Request) :=
  Verified c d s rs ∧
    ∀ p node, d p = some node → Rebuild.releasedAfter c d s rs p

def Packed (c : Config) (b : Parts) (d : Directory) (s : Store) :=
  let split := splitBranch c b.keys.length b.keys.flatten.length
  b.size c < 2 ^ 63 ∧
  (¬split → ∀ g : Rebuild.Grant, storage c d g b.keys →
    Keep c d s [single b g]) ∧
  (split → ∃ k, b.keys[mid b]? = some k ∧
    ∀ g h, storage c d g (leftKeys b) →
      storage c (PageLog.advance d (left b g)) h (rightKeys b) →
      Keep c d s [left b g, right b h])

def PackLaw : Prop :=
  ∀ c b d s, Supported c → Fits c b → b.keys ≠ [] →
    Disjoint d → Present c s d → Packed c b d s

def Insert : Prop :=
  ∀ (b : Add) d s, Base b.l d s → Keys b.a.ks → b.r.left.1.valid →
    b.y.1.valid → Key b.l.c b.k →
    Visited b.l ∧ b.parts.keys.length = b.a.ks.length + 1 ∧
    b.parts.nodes.length = b.a.ps.length + 1 ∧ Fits b.l.c b.parts ∧
    Packed b.l.c b.parts d s ∧
    (¬b.split → ∀ p, grow b p) ∧
    (b.split → ∃ sep, b.parts.keys[mid b.parts]? = some sep ∧
      ∀ p q, promote b p q sep)

def Law : Prop := NoSibling ∧ PackLaw ∧ Insert

end TreeFlow.Lift
