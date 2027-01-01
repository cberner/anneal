-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiMir
import MultiGroupSpec
import MapEditSpec

namespace Ordered.Multimap
open Spec TableApi TableProgress.Multi

-- The adapter supplies local layout decisions. In particular, a leaf
-- that fits by size may still exceed the inline count field.
structure Layout where
  tree : Bool
  small : Bool
  fits : Bool
  leaf : Bool

-- The key of a member row is a value. Its payload has width zero.
-- The decoder supplies the same rows for the point and range readers.
abbrev Decode := Bytes → List Entry

def membersAt (d : Decode) (xs : List Entry) (k : Bytes) :=
  ((lookup k xs).map d).getD []

def pairs (d : Decode) : List Entry → Nat
  | [] => 0
  | e :: es => (d e.2).length + pairs d es

def Valid (c : Config) (d : Decode) (xs : List Entry) :=
  ordered c xs ∧ pairs d xs < 2 ^ 64 ∧
  ∀ k raw, lookup k xs = some raw → d raw ≠ [] ∧ ordered c (d raw)

-- Split the range of indices at the unique insertion position. The
-- comparison against that position is true only on the first slot
-- of the suffix. In the end gap it is false throughout the loop.
structure Input where
  layout : Layout
  v : Bytes
  n : Nat
  hit : Bool
  last : Bool
  slots : List (Bool × Bytes)

def ordinary (xs : List Entry) := xs.map (fun x => (false, x.1))

def mark : List Entry → List (Bool × Bytes)
  | [] => []
  | x :: xs => (true, x.1) :: ordinary xs

def input (l : Layout) (v : Bytes) (left right : List Entry) (old : Option Bytes) :=
  let tail := changeValue v old right
  Input.mk l v (left ++ tail).length old.isSome tail.isEmpty
    (ordinary left ++ mark tail)

def test (i : Input) (atPos : Bool) : Decision → Bool
  | .present => i.n != 0
  | .missing => i.n == 0
  | .tree => i.layout.tree
  | .found => i.hit
  | .absent => !i.hit
  | .live => i.n != 1
  | .single => i.n == 1
  | .leaf => i.layout.leaf
  | .other => !atPos
  | .atSlot => atPos
  | .atEnd => i.last
  -- The promotion arm has already ruled out an inline hit. The
  -- subtree searches the copied rows and must also report a miss.
  | .agree => !i.hit
  | .fits => i.layout.fits
  | .small => i.layout.small

inductive Event where
  | call (a : MultiAction)
  | append (key : Bytes)
  | check
  | out (a : MultiAnswer)
  | abort

def effect (i : Input) (key : Bytes) : MultiAction → Event
  | .appendOld => .append key
  | .appendNew => .append i.v
  | a => .call a

-- Expand the finite iterator at each back edge. The page loop uses
-- the same traversal with one queue operation per retired page.
noncomputable def run (i : Input) (slot : Bool × Bytes) : Flow → List Event
  | .emit a rest => effect i slot.2 a :: run i slot rest
  | .choose t a b => if test i slot.1 t then run i slot b else run i slot a
  | .each body done => i.slots.flatMap (fun x => run i x body) ++ run i slot done
  | .attempt next => .check :: run i slot next
  | .again => []
  | .out .found => [.out (if i.hit then .yes else .no)]
  | .out .count => [.out (.number i.n)]
  | .out .zero => [.out (if i.n == 0 then .yes else .no)]
  | .out a => [.out a]
  | .abort => [.abort]

noncomputable def trace (i : Input) (m : Controller) := run i (false, []) m.code

-- A failed service can end the call at any check, including in a
-- nested loop. Only successful histories carry the content guarantee.
inductive Returns : List Event → List Event → Option MultiAnswer → Prop where
  | error {es} : Returns (.check :: es) [] none
  | pass {es xs r} : Returns es xs r → Returns (.check :: es) xs r
  | step {es xs r a} : Returns es xs r →
      Returns (.call a :: es) (.call a :: xs) r
  | write {es xs r k} : Returns es xs r →
      Returns (.append k :: es) (.append k :: xs) r
  | done {a} : Returns [.out a] [] (some a)

-- Omitting checks preserves the exact observable prefix, including
-- all earlier writes. An earlier failure cannot skip a later effect.
def observed : List Event → List Event
  | [] => []
  | .check :: es => observed es
  | e :: es => e :: observed es

def Finishes (es : List Event) :=
  ∀ before after, es = before ++ .check :: after →
    Returns es (observed before) none

def Executes (i : Input) (m : Controller) (events : List Event) (a : MultiAnswer) :=
  Returns (trace i m) events (some a) ∧ Finishes (trace i m)

def writes (xs : List Entry) := xs.map (fun e => Event.append e.1)

-- The subtree service edits precisely the old member rows. Promotion
-- copies the old leaf first. Collapse publishes the surviving root
-- leaf before freeing its page.
noncomputable def insertCalls (l : Layout) (xs ys : List Entry) (hit : Bool) : List Event :=
  [.call .lookup] ++
  (if xs.isEmpty then
    if l.small then writes ys ++ [.call .inline]
    else [.call .addMember, .call .publish]
  else if l.tree then [.call .addMember, .call .publish]
  else if hit then []
  else if l.small && l.fits then writes ys ++ [.call .inline]
  else [.call .promote, .call .addMember, .call .publish]) ++
  if hit then [] else [.call .inc]

noncomputable def deleteCalls (l : Layout) (xs ys : List Entry) (hit : Bool) : List Event :=
  [.call .lookup] ++ (if !xs.isEmpty && l.tree then [.call .cutMember] else []) ++
  if hit then
    (if ys.isEmpty then [.call .erase]
    else if !l.tree then writes ys ++ [.call .inline]
    else if l.leaf && l.small then [.call .inline, .call .freeRoot]
    else [.call .publish]) ++ [.call .dec]
  else []

def fixed (f : Bool) (a b : Controller) := if f then a else b
def readIter (f : Bool) := fixed f Mir.words_readIter Mir.slices_readIter
def mutIter (f : Bool) := fixed f Mir.words_mutIter Mir.slices_mutIter
def readEmpty (f : Bool) := fixed f Mir.words_readEmpty Mir.slices_readEmpty
def mutEmpty (f : Bool) := fixed f Mir.words_mutEmpty Mir.slices_mutEmpty
def mutPair (f : Bool) := fixed f Mir.words_mutPair Mir.slices_mutPair
def mutFull (f : Bool) := fixed f Mir.words_mutFull Mir.slices_mutFull
def readPair (f : Bool) := fixed f Mir.words_readPair Mir.slices_readPair
def readFull (f : Bool) := fixed f Mir.words_readFull Mir.slices_readFull
def ownedPair (f : Bool) := fixed f Mir.words_ownedPair Mir.slices_ownedPair
def ownedFull (f : Bool) := fixed f Mir.words_ownedFull Mir.slices_ownedFull
def readGroups (f : Bool) := fixed f Mir.words_readGroups Mir.slices_readGroups
def mutGroups (f : Bool) := fixed f Mir.words_mutGroups Mir.slices_mutGroups
def readValues (f : Bool) := fixed f Mir.words_readValues Mir.slices_readValues
def mutValues (f : Bool) := fixed f Mir.words_mutValues Mir.slices_mutValues
def readCount (f : Bool) := fixed f Mir.words_readCount Mir.slices_readCount
def mutCount (f : Bool) := fixed f Mir.words_mutCount Mir.slices_mutCount
def rangeOwned (f : Bool) := fixed f Mir.words_rangeOwned Mir.slices_rangeOwned
def getOwned (f : Bool) := fixed f Mir.words_getOwned Mir.slices_getOwned
def getInner (f : Bool) := fixed f Mir.words_getInner Mir.slices_getInner
def readBounds (f : Bool) := fixed f Mir.words_readBounds Mir.slices_readBounds
def mutBounds (f : Bool) := fixed f Mir.words_mutBounds Mir.slices_mutBounds
def retire (f : Bool) := fixed f Mir.words_retire Mir.slices_retire
def removeAll (f : Bool) := fixed f Mir.words_removeAll Mir.slices_removeAll
def cutPair (f : Bool) := fixed f Mir.words_cutPair Mir.slices_cutPair
def putPair (f : Bool) := fixed f Mir.words_putPair Mir.slices_putPair
def removePair (f : Bool) := fixed f Mir.words_removePair Mir.slices_removePair
def insertPair (f : Bool) := fixed f Mir.words_insertPair Mir.slices_insertPair

-- The two executions use the same old set and cut. The outer update
-- can store any encoding of the resulting nonempty set. The empty set
-- has no directory entry, even when it was the final pair in the table.
def install (cmp : Compare) (xs : List Entry) (k raw : Bytes) (ys : List Entry) :=
  edit cmp k (if ys.isEmpty then none else some raw) xs

-- The storage service supplies raw on publication. The rows and count
-- follow independently from Applied, even before choosing an encoding.
-- Instantiating Published at that raw ties the concrete directory and
-- all subsequent lookups to this edit.
def Published (c : Config) (cmp : Compare) (d : Decode) (xs : List Entry)
    (k : Bytes) (ys : List Entry) (count : Nat) :=
  ∀ raw, (ys ≠ [] → d raw = ys) →
    let zs := install cmp xs k raw ys
    Valid c d zs ∧ pairs d zs = count ∧ membersAt d zs k = ys ∧
    (lookup k zs = none ↔ ys = []) ∧
    (∀ q, q ≠ k → lookup q zs = lookup q xs) ∧
    Edit.Conserved c k (lookup k xs) (if ys.isEmpty then none else some raw) xs zs

def flag (hit : Bool) : MultiAnswer := if hit then .yes else .no

-- Interpret the successful calls independently of their control flow.
-- An inline builder starts empty. Promotion seeds the private tree by
-- copying the old leaf. Only a directory write can expose either result.
structure State where
  visible : List Bytes
  builder : List Bytes
  privateRows : List Entry
  count : Nat

def start (l : Layout) (xs : List Entry) (n : Nat) : State :=
  ⟨xs.map Prod.fst, [], if l.tree then xs else [], n⟩

def applyEvent (cmp : Compare) (v : Bytes) (xs : List Entry) (s : State) :
    Event → State
  | .append key => { s with builder := s.builder ++ [key] }
  | .call .promote => { s with privateRows := xs }
  | .call .addMember => { s with privateRows := edit cmp v (some []) s.privateRows }
  | .call .cutMember => { s with privateRows := edit cmp v none s.privateRows }
  | .call .publish => { s with visible := s.privateRows.map Prod.fst }
  | .call .inline =>
    -- A collapse copies the surviving leaf without any builder calls.
    { s with visible := if s.builder.isEmpty then s.privateRows.map Prod.fst
                        else s.builder }
  | .call .erase => { s with visible := [] }
  | .call .inc => { s with count := s.count + 1 }
  | .call .dec => { s with count := s.count - 1 }
  | .call .subtractGroup => { s with count := s.count - xs.length }
  | _ => s

def Applied (cmp : Compare) (v : Bytes) (l : Layout) (xs : List Entry) (n : Nat)
    (events : List Event) (ys : List Entry) (count : Nat) :=
  let last := events.foldl (applyEvent cmp v xs) (start l xs n)
  last.visible = ys.map Prod.fst ∧ last.count = count

def Mutation (f add : Bool) (c : Config) (cmp : Compare) (d : Decode)
    (xs : List Entry) (k v : Bytes) (l : Layout) :=
  let vs := membersAt d xs k
  let old := lookup v vs
  let hit := old.isSome
  let value := if add then some [] else none
  let ys := edit cmp v value vs
  let n := pairs d xs
  let events := if add then insertCalls l vs ys hit else deleteCalls l vs ys hit
  let count := if add then (if hit then n else n + 1) else (if hit then n - 1 else n)
  ∃ left right,
    vs = left ++ changeValue v old right ∧
    ys = left ++ changeValue v value right ∧
    (∀ e, e ∈ left → c.lt e.1 v) ∧ (∀ e, e ∈ right → c.lt v e.1) ∧
    ordered c ys ∧ (∀ q, lookup q ys = if q = v then value else lookup q vs) ∧
    Executes (input l v left right old)
      (if add then insertPair f else removePair f)
      [.call (if add then .put else .cut), .call .disarm] .forward ∧
    Executes (input l v left right old) (if add then putPair f else cutPair f)
      events (flag hit) ∧
    Applied cmp v l vs n events ys count ∧
    (¬add ∧ hit → 0 < n) ∧
    Published c cmp d xs k ys count

def Edits := ∀ f add c cmp d xs k v l, KeyOrder c cmp → Valid c d xs →
  (add = true → (lookup v (membersAt d xs k)).isSome = false →
    pairs d xs + 1 < 2 ^ 64) → Mutation f add c cmp d xs k v l

-- The decoder is local to the value guard. Each inline index returns
-- a guard for that member's bytes. A subtree is a real scan image with
-- a zero-width value column. Its keys play the role of multimap values.
variable {f : Bool}

def Decodes (g : Scan.Guard) (bs : Bytes) (vs : List Entry) : Group f → Prop
  | .leaf key n _ => n = vs.length ∧ ∀ j e, vs[j]? = some e →
      ∃ lo hi,
        key j = Update.oldGuard (.tagged 3 [.page bs]) lo (hi - lo) Point.absent ∧
        bs.extract lo hi = e.1 ∧ g.valueLo < lo ∧ lo ≤ hi ∧ hi ≤ g.valueHi ∧ g.valueHi ≤ bs.length
  | .branch i _ _ _ _ => i.rows .unbounded .unbounded = vs

def branch : Group f → Bool
  | .leaf .. => false
  | .branch .. => true

def stream (vs : List Entry) (p : Pool) (g : Scan.Guard) (bs : Bytes) (ds : List Scan.Side) :
    Group f → Prop
  | .leaf key _ _ => Inline pool (embedded f g bs) key 0 vs.length ds
  | .branch i _ _ _ _ =>
    ∃ v rs, Scan.Starts i.world i.source .unbounded .unbounded v ∧
      Steps i.world (members p) vs.length v (.live []) ds rs ∧
      Scan.Answers vs ds rs ∧ WalkProgress.Budget i.world vs.length ds.length rs ∧
      (Scan.Reliable i.world → rs = Scan.normal vs ds)

def simple (n : Nat) (tree : Bool := false) (pages : List Dispatch.Data := []) :=
  Input.mk ⟨tree, false, false, false⟩ [] n false false
    (pages.map (fun _ => (false, [])))

def PointCalls (f : Bool) (vs : List Entry) :=
  let i := simple vs.length
  let calls := [.call .lookup, Event.call (if vs.isEmpty then .empty else .openGroup)]
  let a : MultiAnswer := if vs.isEmpty then .empty else .group
  Executes i (mutValues f) calls a ∧ Executes i (readValues f) calls a ∧
  Executes i (getInner f) calls a ∧
  Executes i (getOwned f) [.call .read, .call .own] .owned

def groupSize : Group f → Nat
  | .leaf _ n _ => n
  | .branch i _ _ _ _ => (i.rows .unbounded .unbounded).length

-- The projected lookup returns the collection guard passed unchanged
-- to from_collection. The owned constructor retains that same iterator.
inductive Gets (g : Scan.Guard) (bs raw : Bytes) (group : Group f) :
    Controller → Dispatch.Data → Prop where
  | read {m} (call : Executes (simple (groupSize group)) m
      [.call .lookup, .call .openGroup] .group) (opened : Constructed g bs raw group) :
      Gets g bs raw group m (initial g bs group)
  | own {v} (call : Executes (simple (groupSize group)) (getOwned f)
      [.call .read, .call .own] .owned) (child : Gets g bs raw group (getInner f) v) :
      Gets g bs raw group (getOwned f) (TableProgress.Multi.persistent v)

def PointReads (f : Bool) (d : Decode) (xs : List Entry) (k : Bytes) :=
  let vs := membersAt d xs k
  PointCalls f vs ∧
  match lookup k xs with
  | none => ∀ image : Image f (some 0), image.source = none →
      ∀ ds, Walk image .unbounded .unbounded (members pool) ds
  | some raw =>
    ∀ g bs (group : Group f), Scan.Slices g bs (k, raw) → Decodes g bs vs group →
      let v := initial g bs group
      Gets g bs raw group (mutValues f) v ∧ Gets g bs raw group (readValues f) v ∧
      Gets g bs raw group (getOwned f) (TableProgress.Multi.persistent v) ∧
      ∀ ds, stream vs pool g bs ds group

-- arc_view borrows the allocation for immutable and Arc-backed pages.
-- An owned or writable guard copies just the collection. The original
-- guard, including the pending removal, stays in the iterator window.
inductive Backing where
  | immutable
  | shared
  | owned
  | writable (position : Nat)

def original (f : Bool) (g : Scan.Guard) (bs raw : Bytes) : Backing → Dispatch.Data
  | .immutable => held g bs
  | .shared => Update.oldGuard (.tagged 3 [.page bs]) g.valueLo
      (g.valueHi - g.valueLo) Point.absent
  | .owned => Update.oldGuard (.tagged 2 [.page raw]) 0 raw.length Point.absent
  | .writable pos => Update.oldGuard (.tagged 1 [TreeFlow.writable g.page])
      g.valueLo (g.valueHi - g.valueLo) (.tagged 1 [.word pos, .column (Point.fieldWidth f)])

def copiedView : Backing → Bool
  | .immutable | .shared => false
  | .owned | .writable _ => true

def arcSpan (g : Scan.Guard) (raw : Bytes) (b : Backing) :=
  if copiedView b then { g with valueLo := 0, valueHi := raw.length } else g

def arcBytes (bs raw : Bytes) (b : Backing) := if copiedView b then raw else bs

def removedLeaf (f : Bool) (g : Scan.Guard) (bs raw : Bytes) (b : Backing) :=
  { embedded f (arcSpan g raw b) (arcBytes bs raw b) with collection := original f g bs raw b }

def Delivered (p : Pool) (g : Scan.Guard) (bs raw : Bytes) (b : Backing)
    (vs : List Entry) : Group f → Prop
  | .leaf key n _ =>
    let view := arcSpan g raw b
    let l := removedLeaf f g bs raw b
    Executes (simple vs.length) (retire f) [.call .leafValues] .inline ∧
    TableApi.Returns .newLeafKeys (leafInputs l)
      (leafCalls l (.range view.valueLo view.valueHi) raw n) (window l 0 n) ∧
    ∀ ds, Inline pool l key 0 vs.length ds
  | .branch i t sum src fits =>
    Executes (simple vs.length true) (retire f) [.call .treeValues] .tree ∧
    Created i t ∧ ∀ ds, stream vs p g bs ds (.branch i t sum src fits)

def Delivery (f : Bool) (d : Decode) (p : Pool) (k raw : Bytes) :=
  ∀ g bs b (group : Group f), Scan.Slices g bs (k, raw) →
    branch group = !p.retired.isEmpty →
    Decodes (arcSpan g raw b) (arcBytes bs raw b) (d raw) group →
      Delivered p g bs raw b (d raw) group

def Removal (f : Bool) (c : Config) (cmp : Compare) (d : Decode)
    (xs : List Entry) (k : Bytes) (p : Pool) :=
  let vs := membersAt d xs k
  let i := simple vs.length (!p.retired.isEmpty) p.retired
  ordered c vs ∧ PointReads f d xs k ∧ vs.length ≤ pairs d xs ∧
  Published c cmp d xs k [] (pairs d xs - vs.length) ∧
  match lookup k xs with
  | none => vs = [] ∧ Executes i (removeAll f) [.call .erase, .call .empty] .empty ∧
    ∀ emptyImage : Image f (some 0), emptyImage.source = none →
      ∀ ds, Walk emptyImage .unbounded .unbounded (members pool) ds
  | some raw =>
    let events := Event.call .erase :: p.retired.map (fun _ => Event.call .queue) ++
      [.call .subtractGroup, .call .retire]
    Delivery f d p k raw ∧ Executes i (removeAll f) events .group ∧
      Applied cmp [] i.layout vs (pairs d xs) events [] (pairs d xs - vs.length)

def RemoveAll := ∀ f c cmp d xs k p, KeyOrder c cmp → Valid c d xs →
  Removal f c cmp d xs k p

def Metadata (f : Bool) (n : Nat) :=
  let i := simple n
  let isZero := flag (n == 0)
  Executes i (readCount f) [] (.number n) ∧ Executes i (mutCount f) [] (.number n) ∧
  Executes i (readEmpty f) [.call .len] isZero ∧ Executes i (mutEmpty f) [.call .len] isZero

def Ranges (f : Bool) (n : Nat) :=
  let i := simple n
  Executes i (mutIter f) [.call .full] .forward ∧
  Executes i (readIter f) [.call .full] .forward ∧
  Executes i (mutBounds f) [.call .scan] .range ∧
  Executes i (readBounds f) [.call .scan] .range ∧
  (∀ m, m ∈ [mutGroups f, readGroups f, mutFull f, readFull f, mutPair f, readPair f] →
    Executes i m [.call .bounds] .forward) ∧
  ∀ m, m ∈ [rangeOwned f, ownedFull f, ownedPair f] →
    Executes i m [.call .bounds, .call .own] .owned

-- Interpret the projected argument and return slots. A scan consumes
-- a2 and a3 on the same tree. The bounds calls pass the two fields of
-- key_bounds to that helper. The owned constructor keeps its cursor.
-- The full call from iter supplies RangeFull to the corresponding range.
inductive Opened (i : Image f none) (n : Nat) :
    Controller → Endpoint Bytes → Endpoint Bytes → Bool → Scan.Data → Prop where
  | scan {m a b v} (run : Executes (simple n) m [.call .scan] .range)
      (start : Scan.Starts i.world i.source a b v) :
      Opened i n m a b false v
  | borrow {m a b v} (mutable : Bool)
      (run : Executes (simple n) m [.call .bounds] .forward)
      (child : Opened i n (if mutable then mutBounds f else readBounds f) a b false v) :
      Opened i n m a b false v
  | own {m a b v} (run : Executes (simple n) m [.call .bounds, .call .own] .owned)
      (child : Opened i n (readBounds f) a b false v) :
      Opened i n m a b true v
  | iter {v} (mutable : Bool)
      (run : Executes (simple n) (if mutable then mutIter f else readIter f)
        [.call .full] .forward)
      (child : Opened i n (if mutable then mutFull f else readFull f)
        .unbounded .unbounded false v) :
      Opened i n (if mutable then mutIter f else readIter f) .unbounded .unbounded false v

def Openings (i : Image f none) (n : Nat) (a b : Endpoint Bytes) (v : Scan.Data) :=
  Opened i n (mutPair f) a b false v ∧ Opened i n (readPair f) a b false v ∧
  Opened i n (ownedPair f) a b true v ∧
  (∀ x y, a = .included x → b = .excluded y →
    Opened i n (mutGroups f) a b false v ∧ Opened i n (readGroups f) a b false v ∧
    Opened i n (rangeOwned f) a b true v) ∧
  (a = .unbounded → b = .unbounded →
    Opened i n (mutIter f) a b false v ∧ Opened i n (readIter f) a b false v ∧
    Opened i n (ownedFull f) a b true v)

-- The returned cursor is the input to the first step, including when
-- the caller immediately drops it or reverses direction after one step.
def Traversal (i : Image f none) (n : Nat) (a b : Endpoint Bytes) (acts : Actions) (ds) :=
  let xs := i.rows a b
  ∃ v rs, Openings i n a b v ∧
    Steps i.world acts xs.length v (.live []) ds rs ∧
    Scan.Answers xs ds rs ∧ WalkProgress.Budget i.world xs.length ds.length rs ∧
    (Scan.Reliable i.world → rs = Scan.normal xs ds)

-- Require the decoder only on guards obtained from the directory.
-- The same masked value span drives construction and member iteration.
def decoded (d : Decode) (decode : Point.Guard → Bytes → Group f)
    (plan : Nat → Entry → List Scan.Side) : Actions :=
  { groups decode plan with
    item := fun n side e g bs =>
      let group := decode (collectionGuard g bs) e.2
      groupRow side e g bs (plan n e) group ∧
        stream (d e.2) pool g bs (plan n e) group }

def Browse := ∀ f (i : Image f none) d, Valid i.cfg d (Update.rows i.source) →
  let n := pairs d (Update.rows i.source)
  Metadata f n ∧ Ranges f n ∧
  ∀ a b, Scan.Legal i.cfg a → Scan.Legal i.cfg b →
    ordered i.cfg (i.rows a b) ∧
    (∀ k raw, (k, raw) ∈ i.rows a b ↔
      lookup k (Update.rows i.source) = some raw ∧
      matchesLower i.cfg k a ∧ matchesUpper i.cfg k b) ∧
    ∀ (decode : Point.Guard → Bytes → Group f),
      (∀ e g bs, e ∈ i.rows a b → Scan.Backed i.world g e → i.store g.page = some bs →
        Decodes g bs (d e.2) (decode (collectionGuard g bs) e.2)) →
      ∀ plan ds, Traversal i n a b (decoded d decode plan) ds

-- Instantiate the row law on any pair of actual structural changes.
-- A copied leaf and a preexisting subtree may have different pages.
-- Only their rows must agree. The directory publishes the encoding
-- of the surviving rows, or erases the key when the root disappears.
def NestedChanges :=
  ∀ c inner cmp d s h t k v op db level root s' h' t' db' level' root' raw,
    KeyOrder c cmp → Valid c d (Update.rows t) →
    Update.rows t' = membersAt d (Update.rows t) k →
    Update.Change inner cmp s' h' t' v op (lookup v (Update.rows t')) db' level' root' →
    (Update.rows root' ≠ [] → d raw = Update.rows root') →
    Update.Change c cmp s h t k (if (Update.rows root').isEmpty then none else some raw)
      (lookup k (Update.rows t)) db level root →
    pairs d (Update.rows t) + (Update.rows root').length < 2 ^ 64 + (Update.rows t').length →
    Valid c d (Update.rows root) ∧
    membersAt d (Update.rows root) k = edit cmp v op (Update.rows t') ∧
    pairs d (Update.rows root) + (Update.rows t').length =
      pairs d (Update.rows t) + (Update.rows root').length ∧
    (∀ q, q ≠ k → lookup q (Update.rows root) = lookup q (Update.rows t))

structure Law : Prop where
  edits : Edits
  remove : RemoveAll
  reads : Browse
  nested : NestedChanges

end Ordered.Multimap
