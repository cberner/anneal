-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

-- The redb v3 page format in tree_store/btree_base.rs and
-- tree_store/page_store/base.rs. Bytes in padding, checksum slots and
-- the unused tail are unconstrained. The page store supplies the bytes.
-- No allocation, checksum or transaction behavior is assumed of MIR.
abbrev Bytes := List (BitVec 8)
abbrev Entry := Bytes × Bytes

structure Config where
  pageSize : Nat
  keyWidth : Option Nat
  valueWidth : Option Nat
  lt : Bytes → Bytes → Prop

-- Indices within a region count blocks of the given order. In a region
-- of at most 2^20 base pages, an order-d block occupies 2^d base pages.
structure Page where
  region : Nat
  index : Nat
  order : Nat

def Page.start (p : Page) := p.index * 2 ^ p.order
def Page.stop (p : Page) := (p.index + 1) * 2 ^ p.order

def Page.valid (p : Page) : Prop :=
  p.region < 1048576 ∧ p.order ≤ 20 ∧ p.stop ≤ 1048576

def separate (a b : Page) : Prop :=
  a.region ≠ b.region ∨ a.stop ≤ b.start ∨ b.stop ≤ a.start

abbrev Store := Page → Option Bytes

def little : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => BitVec.ofNat 8 n :: little w (Nat.div n 256)

def Page.encode (p : Page) : Bytes :=
  little 8 (p.index + 1048576 * p.region + 576460752303423488 * p.order)

def storedPage (c : Config) (s : Store) (p : Page) (used : Bytes) : Prop :=
  p.valid ∧ 0 < c.pageSize ∧ ∃ tail,
    s p = some (used ++ tail) ∧
    (used ++ tail).length = c.pageSize * 2 ^ p.order ∧
    (used ++ tail).length < 18446744073709551616

-- The end of each variable-width item is relative to the page start,
-- even in the second column of a leaf. Fixed-width columns omit the table.
def ends (atByte : Nat) : List Bytes → Bytes
  | [] => []
  | x :: xs =>
    little 4 (atByte + x.length) ++ ends (atByte + x.length) xs

def offsets (width : Option Nat) (atByte : Nat) (xs : List Bytes) : Bytes :=
  if width.isSome then [] else ends atByte xs

def offsetBytes (n : Nat) (fixed : Bool) : Nat := if fixed then 0 else 4 * n

def fitsColumn (width : Option Nat) (atByte : Nat) (xs : List Bytes) : Prop :=
  match width with
  | none => atByte + xs.flatten.length < 4294967296
  | some w => ∀ x, x ∈ xs → x.length = w

def ordered (c : Config) (xs : List Entry) : Prop :=
  xs.Pairwise (fun a b => c.lt a.1 b.1)

def keyStart (c : Config) (n : Nat) : Nat :=
  4 + offsetBytes n c.keyWidth.isSome + offsetBytes n c.valueWidth.isSome

noncomputable def payload (xs : List Entry) : Nat :=
  (xs.map Prod.fst).flatten.length + (xs.map Prod.snd).flatten.length

noncomputable def leafSize (c : Config) (xs : List Entry) : Nat :=
  keyStart c xs.length + payload xs

noncomputable def image (c : Config) (pad : BitVec 8) (xs : List Entry) :
    Bytes :=
  let ks := xs.map Prod.fst
  let vs := xs.map Prod.snd
  let keys := keyStart c xs.length
  let vals := keys + ks.flatten.length
  [1, pad] ++ little 2 xs.length ++ offsets c.keyWidth keys ks ++
    offsets c.valueWidth vals vs ++ ks.flatten ++ vs.flatten

-- The page writer must supply the specified bytes and encodable columns.
-- It need not establish the count, nonemptiness or key order.
def placed (c : Config) (s : Store) (p : Page) (xs : List Entry) : Prop :=
  let keys := keyStart c xs.length
  let vals := keys + (xs.map Prod.fst).flatten.length
  fitsColumn c.keyWidth keys (xs.map Prod.fst) ∧
    fitsColumn c.valueWidth vals (xs.map Prod.snd) ∧
    ∃ pad, storedPage c s p (image c pad xs)

def leaf (c : Config) (s : Store) (p : Page) (xs : List Entry) : Prop :=
  xs ≠ [] ∧ xs.length < 65536 ∧ ordered c xs ∧ placed c s p xs

-- The two child arrays use 16 and 8 bytes per child, respectively.
def branchSize (n payload : Nat) (fixed : Bool) : Nat :=
  8 + 24 * (n + 1) + offsetBytes n fixed + payload

-- Builders write canonical child numbers. The raw decoder also accepts
-- reserved bits that this tree invariant excludes.
def branch (c : Config) (s : Store) (p : Page) (children : List Page)
    (ks : List Bytes) (used : Bytes) : Prop :=
  let n := ks.length
  let keys := 8 + 24 * (n + 1) + offsetBytes n c.keyWidth.isSome
  ks ≠ [] ∧ n < 65536 ∧ children.length = n + 1 ∧
    fitsColumn c.keyWidth keys ks ∧ storedPage c s p used ∧
    ∃ (pad : BitVec 8) (rest sums : Bytes),
      rest.length = 4 ∧ sums.length = 16 * children.length ∧
      used = [2, pad] ++ little 2 n ++ rest ++ sums ++
        children.flatMap Page.encode ++ offsets c.keyWidth keys ks ++ ks.flatten

-- A witness records only the pages and entries reached from this root.
-- Every component below is checked against the bytes in the same store.
structure View where
  root : Page
  below : List Page
  rows : List Entry

def View.pages (v : View) := v.root :: v.below
noncomputable def contents (vs : List View) := vs.flatMap View.rows

-- The left subtree ends at or below its separator. Keys in the suffix
-- must be strictly greater. The separator need not be an actual leaf key.
inductive Partition (c : Config) : List View → List Bytes → Prop where
  | last (v : View) : Partition c [v] []
  | next {v : View} {vs : List View} {k : Bytes} {ks : List Bytes}
      (left : ∀ e, e ∈ v.rows → e.1 = k ∨ c.lt e.1 k)
      (right : ∀ e, e ∈ contents vs → c.lt k e.1)
      (rest : Partition c vs ks) :
      Partition c (v :: vs) (k :: ks)

-- Height counts branches. All children have the same height, and every
-- page interval occurs only once, including the root. The hard occupancy
-- bounds are the u16 count and allocated capacity. A successful split or
-- merge may use a larger allocation for long keys or values.
def WellFormedTree (c : Config) (s : Store) : Nat → View → Prop
  | 0, t => t.below = [] ∧ leaf c s t.root t.rows
  | h + 1, t =>
    ∃ (vs : List View) (ks : List Bytes) (used : Bytes),
      branch c s t.root (vs.map View.root) ks used ∧
      Partition c vs ks ∧ t.rows = contents vs ∧
      t.below = vs.flatMap View.pages ∧ t.pages.Pairwise separate ∧
      ∀ v, v ∈ vs → WellFormedTree c s h v

def Transitive (c : Config) : Prop :=
  ∀ a b d, c.lt a b → c.lt b d → c.lt a d

-- Changing unrelated store entries must leave the subtree intact. In
-- particular, a store may allocate a fresh page or retire an old root
-- while keeping the bytes reached through a surviving child unchanged.
def FrameStable (c : Config) (s : Store) (h : Nat) (t : View) : Prop :=
  ∀ other : Store, (∀ p, p ∈ t.pages → other p = s p) →
    WellFormedTree c other h t

def TreeLaws : Prop :=
  ∀ c s h t, WellFormedTree c s h t →
    t.rows ≠ [] ∧ (Transitive c → ordered c t.rows) ∧
    t.pages.Pairwise separate ∧ FrameStable c s h t

-- Redb promotes the middle key, leaves the first i+1 children in the
-- left branch, and starts the right one at child i+1. The inverse operation
-- puts a separator between two sibling key lists. These laws concern the
-- split and merge of ordered child sequences, before allocating pages.
def live (vs : List View) : Prop := ∀ v, v ∈ vs → v.rows ≠ []

def divides (c : Config) (l : List View) (k : Bytes) (r : List View) : Prop :=
  (∀ x, x ∈ contents l → x.1 = k ∨ c.lt x.1 k) ∧
  (∀ x, x ∈ contents r → c.lt k x.1)

def SplitAt (c : Config) (vs : List View) (ks : List Bytes) (i : Nat) : Prop :=
  let l := vs.take (i + 1)
  let r := vs.drop (i + 1)
  ∃ k, ks[i]? = some k ∧
    Partition c l (ks.take i) ∧ Partition c r (ks.drop (i + 1)) ∧
    divides c l k r ∧ contents l ++ contents r = contents vs

def BranchLaws : Prop :=
  ∀ c, Transitive c →
    (∀ vs ks, Partition c vs ks → live vs → 3 ≤ ks.length →
      let i := Nat.div ks.length 2
      0 < (ks.take i).length ∧ 0 < (ks.drop (i + 1)).length ∧
      SplitAt c vs ks i) ∧
    (∀ l r ks js k, Partition c l ks → Partition c r js →
      live l → divides c l k r →
      Partition c (l ++ r) (ks ++ (k :: js)) ∧
      contents (l ++ r) = contents l ++ contents r)

-- The store must write the specified branch bytes and allocate disjoint
-- space. The live subtrees can move to a new snapshot while their reachable
-- pages stay unchanged. No postcondition about their order or height is
-- assumed of the store.
noncomputable def assemble (p : Page) (vs : List View) : View :=
  ⟨p, vs.flatMap View.pages, contents vs⟩

def written (c : Config) (s : Store) (p : Page) (vs : List View)
    (ks : List Bytes) : Prop :=
  (∃ used, branch c s p (vs.map View.root) ks used) ∧
    (assemble p vs).pages.Pairwise separate

def subtrees (c : Config) (s : Store) (h : Nat) (vs : List View) : Prop :=
  ∀ v, v ∈ vs → WellFormedTree c s h v

-- check_tree in btree_pack.rs only compares a separator with the
-- greatest key on its left and the least key on its immediate right.
-- Either boundary may have a different encoding from the separator.
inductive Endpoints (c : Config) : List View → List Bytes → Prop where
  | last (v : View) : Endpoints c [v] []
  | next {v w : View} {vs : List View} {k : Bytes} {ks : List Bytes}
      (left : ∃ a, v.rows.getLast? = some a ∧ (a.1 = k ∨ c.lt a.1 k))
      (right : ∃ b, w.rows.head? = some b ∧ c.lt k b.1)
      (rest : Endpoints c (w :: vs) ks) :
      Endpoints c (v :: w :: vs) (k :: ks)

def EndpointLaw : Prop :=
  ∀ c, Transitive c → ∀ s h vs ks, subtrees c s h vs →
    (Endpoints c vs ks ↔ Partition c vs ks)

def retained (s next : Store) (vs : List View) : Prop :=
  ∀ v, v ∈ vs → ∀ p, p ∈ v.pages → next p = s p

-- Split a full sequence and promote its separator into a fresh root.
-- Conversely, fold a separator and both sibling sequences into one page
-- when it fits. The store may retire all superseded branch pages.
def Rebalance : Prop :=
  ∀ c, Transitive c → ∀ s next h,
    (∀ vs ks, Partition c vs ks → subtrees c s h vs → retained s next vs →
      3 ≤ ks.length → let i := Nat.div ks.length 2
      ∃ k, ks[i]? = some k ∧
        ∀ a b p,
          let l := vs.take (i + 1)
          let r := vs.drop (i + 1)
          let nodes := [assemble a l, assemble b r]
          written c next a l (ks.take i) →
          written c next b r (ks.drop (i + 1)) →
          written c next p nodes [k] →
          WellFormedTree c next (h + 2) (assemble p nodes) ∧
          (assemble p nodes).rows = contents vs) ∧
    (∀ l r ks js k p, Partition c l ks → Partition c r js →
      subtrees c s h (l ++ r) → retained s next (l ++ r) → divides c l k r →
      written c next p (l ++ r) (ks ++ (k :: js)) →
      WellFormedTree c next (h + 1) (assemble p (l ++ r)) ∧
        (assemble p (l ++ r)).rows = contents l ++ contents r)

-- LeafBuilder stops at the first pair reaching half the payload, but
-- leaves at least one pair on the right. Clamp the division to the two
-- u16 count fields. An oversized singleton gets its own larger page.
def division (remaining : Nat) : List Entry → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: xs =>
    let bytes := x.1.length + x.2.length
    if remaining ≤ bytes then 1 else division (remaining - bytes) (y :: xs) + 1

def clamp (n i : Nat) : Nat := min (max i (n - 65535)) 65535

def single (xs : List Entry) : List (List Entry) :=
  if xs.isEmpty then [] else [xs]

noncomputable def pack (c : Config) (xs : List Entry) : List (List Entry) :=
  if 1 < xs.length ∧ (c.pageSize < leafSize c xs ∨ 65535 < xs.length) then
    let i := clamp xs.length (division (Nat.div (payload xs) 2) xs)
    [xs.take i, xs.drop i]
  else single xs

-- A nonempty underfull leaf may absorb a neighbor in either direction.
-- Leave a single large value alone. Recheck both limits after a merge.
noncomputable def absorbs (c : Config) (kept peer : List Entry) : Bool :=
  !kept.isEmpty && decide (leafSize c kept < Nat.div c.pageSize 3) &&
    !(decide (peer.length = 1) && decide (c.pageSize ≤ leafSize c peer))

noncomputable def repair (c : Config) (editLeft : Bool) (l r : List Entry) :
    List (List Entry) :=
  let merge := if editLeft then absorbs c l r else absorbs c r l
  if merge then pack c (l ++ r) else single l ++ single r

-- A branch cannot split with fewer than three keys. It must leave at
-- least one key on each side of the separator it promotes. The largest
-- merge has two full siblings and the separator between them.
def splitBranch (c : Config) (n bytes : Nat) : Prop :=
  3 ≤ n ∧ (c.pageSize < branchSize n bytes c.keyWidth.isSome ∨ 65535 < n)

-- Occupancy is not a minimum fill ratio. The byte cut can overshoot on
-- one large pair or stop early to keep the final pair on the right.
-- The clamp may change that cut only to saturate one of the two counts.
def OccupancyLaw : Prop :=
  (∀ xs : List Entry, 1 < xs.length → xs.length ≤ 131070 →
    let half := Nat.div (payload xs) 2
    let i := division half xs
    let j := clamp xs.length i
    (∀ k, 0 < k → k < i → payload (xs.take k) < half) ∧
    (half ≤ payload (xs.take i) ∨ i + 1 = xs.length) ∧
    0 < j ∧ j < xs.length ∧ j ≤ 65535 ∧ xs.length - j ≤ 65535 ∧
    (j = i ∨ j = 65535 ∨ xs.length - j = 65535)) ∧
  (∀ c xs, pack c xs = [xs] →
    xs.length = 1 ∨ leafSize c xs ≤ c.pageSize) ∧
  (∀ c kept peer, absorbs c kept peer = true ↔
    kept ≠ [] ∧ leafSize c kept < Nat.div c.pageSize 3 ∧
    (peer.length = 1 → leafSize c peer < c.pageSize)) ∧
  ∀ c n bytes, n ≤ 131071 →
    (splitBranch c n bytes →
      let i := Nat.div n 2
      0 < i ∧ i ≤ 65535 ∧ 0 < n - (i + 1) ∧ n - (i + 1) ≤ 65535) ∧
    (¬ splitBranch c n bytes → n ≤ 65535 ∧
      (n ≤ 2 ∨ branchSize n bytes c.keyWidth.isSome ≤ c.pageSize))

inductive Plan (c : Config) : List Entry → List (List Entry) → Prop where
  | write (xs : List Entry) (count : xs.length ≤ 131070) : Plan c xs (pack c xs)
  | delete (side : Bool) (l r : List Entry)
      (left : l.length ≤ 65535) (right : r.length ≤ 65535) :
      Plan c (l ++ r) (repair c side l r)

-- A certificate records the surviving old pages and the writes to the
-- new store. The children of one new branch must have the same height.
-- Joining two runs, promoting them or returning a single surviving child
-- covers growth and contraction of the root. A join concatenates runs.
-- The written premise of promote checks separation across all children
-- and the parent. Intermediate runs have no cross-subtree guarantee.
inductive Rebuild (c : Config) (old next : Store) :
    Nat → List Entry → List View → Prop where
  | keep {h : Nat} {v : View} (was : WellFormedTree c old h v)
      (same : ∀ p, p ∈ v.pages → next p = old p) :
      Rebuild c old next h v.rows [v]
  | leaves {xs : List Entry} {vs : List View}
      (plan : Plan c xs (vs.map View.rows))
      (bytes : ∀ v, v ∈ vs → v.below = [] ∧ placed c next v.root v.rows) :
      Rebuild c old next 0 xs vs
  | join {h : Nat} {xs ys : List Entry} {l r : List View}
      (left : Rebuild c old next h xs l) (right : Rebuild c old next h ys r) :
      Rebuild c old next h (xs ++ ys) (l ++ r)
  | promote {h : Nat} {xs : List Entry} {vs : List View}
      {p : Page} {ks : List Bytes}
      (children : Rebuild c old next h xs vs) (bounds : Endpoints c vs ks)
      (bytes : written c next p vs ks) :
      Rebuild c old next (h + 1) xs [assemble p vs]

def PackingLaw : Prop :=
  (∀ c pad xs, (image c pad xs).length = leafSize c xs) ∧
  (∀ c xs groups, Plan c xs groups → groups.flatten = xs ∧
    ∀ ys, ys ∈ groups → ys ≠ [] ∧ ys.length < 65536) ∧
  ∀ c, Transitive c → ∀ old next h xs vs,
    Rebuild c old next h xs vs → ordered c xs →
    contents vs = xs ∧ subtrees c next h vs

-- The numeric contract covers all valid inputs, even ones too large
-- to construct a page. Overflow of any intermediate aborts because
-- every term in the mathematical total is nonnegative.
def word (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def result (cm : CallerMemory) (n : Nat) : TerminalOut :=
  if n < 18446744073709551616 then .returned ⟨word n, cm⟩ else .aborted cm

def dimensions : List Val → Option (Nat × Nat × Bool)
  | [.scalar n, .scalar payload, .optionVal fixed] =>
    some (n.bits.toNat, payload.bits.toNat, fixed.isSome)
  | _ => none

def required (q : Query) : Option TerminalOut :=
  match dimensions q.args with
  | none => none
  | some (n, bytes, fixed) =>
    some (result q.callerMem (branchSize n bytes fixed))

def pageNumber (q : Query) : Option TerminalOut :=
  some (.returned ⟨word 8, q.callerMem⟩)

def Exact (p : Program) (i : DefId) (q : Query) (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p i) q out ∧
    ¬ DivergesV2 (entryProgForBody p i) q ∧
    SatisfiesPostV2 (entryProgForBody p i) q (fun o => o = out)

def Specifies (p : Program) (i : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ b, Trusted.MirSemantics.getElem? p.bodies i = some b ∧
    b.identity = name ∧ ∀ q, ValidEntryArgsV2 b q →
      ∃ out, model q = some out ∧ Exact p i q out

-- On page dimensions the result must be the exact serialized length,
-- never an abort. Count the bytes actually occupied in the store, even
-- if the allocated buffer also has room for more entries.
def BranchLaw (p : Program) : Prop :=
  ∀ c s id pages keys used, branch c s id pages keys used →
    used.length = branchSize keys.length keys.flatten.length c.keyWidth.isSome ∧
    ∀ b q, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
      ValidEntryArgsV2 b q →
      dimensions q.args =
        some (keys.length, keys.flatten.length, c.keyWidth.isSome) →
      Exact p 0 q (.returned ⟨word used.length, q.callerMem⟩)

-- After a deletion redb passes a lone child to the caller without
-- building a branch. An underfull branch goes to a sibling merge,
-- except at the root where finish_deletion writes it as a new root.
-- These are builder decisions. A build can still fail to allocate.
inductive BranchAction where
  | single (child : Page)
  | merge
  | build

noncomputable def finishBranch (c : Config) (atRoot : Bool)
    (first : Page) (rest : List Page) (ks : List Bytes) : BranchAction :=
  if rest.isEmpty then .single first
  else if branchSize ks.length ks.flatten.length c.keyWidth.isSome <
      Nat.div c.pageSize 3 then
    if atRoot then .build else .merge
  else .build

-- finalize_branch_builder can decide to merge before writing a page.
-- Tie the decision to the captured size on prospective branch inputs.
-- The strict cutoff requires room for three times the next byte
-- count. This accounts for page sizes that are not multiples of three.
def FinishLaw (p : Program) : Prop :=
  (∀ c root child, finishBranch c root child [] [] = .single child) ∧
  ∀ (c : Config) first (rest : List Page) (ks : List Bytes),
    rest.length = ks.length → ks ≠ [] →
    branchSize ks.length ks.flatten.length c.keyWidth.isSome <
      18446744073709551616 →
    ∀ b q, Trusted.MirSemantics.getElem? p.bodies 0 = some b →
      ValidEntryArgsV2 b q →
      dimensions q.args =
        some (ks.length, ks.flatten.length, c.keyWidth.isSome) →
      ∃ n, Exact p 0 q (.returned ⟨word n, q.callerMem⟩) ∧
        n = branchSize ks.length ks.flatten.length c.keyWidth.isSome ∧
        finishBranch c true first rest ks = .build ∧
        finishBranch c false first rest ks =
          if (n + 1) * 3 ≤ c.pageSize then .merge else .build

-- A page number uses two 20-bit fields and a 5-bit order. Redb masks
-- each field before packing, including for out-of-range arguments.
def byteVal (b : BitVec 8) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

def arrayVal (bs : Bytes) : Val := .array (bs.map byteVal)

def pageVal (p : Page) : Val := .tuple [
  .scalar ⟨.i32, false, BitVec.ofNat 128 p.region⟩,
  .scalar ⟨.i32, false, BitVec.ofNat 128 p.index⟩,
  .scalar ⟨.i8, false, BitVec.ofNat 128 p.order⟩]

def encodeNumber (q : Query) : Option TerminalOut :=
  match q.args with
  | [.tuple [.scalar r, .scalar i, .scalar o]] =>
    let p : Page := ⟨r.bits.toNat % 1048576, i.bits.toNat % 1048576,
      o.bits.toNat % 32⟩
    some (.returned ⟨arrayVal p.encode, q.callerMem⟩)
  | _ => none

-- A reader starts from a page number, never a witness for its rows.
-- As in the accessor fast path the input must have a valid image.
-- These functions do not validate arbitrary or damaged input.
def readNat : Nat → Bytes → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, b :: bs => b.toNat + 256 * readNat n bs

def readNumber (bs : Bytes) : Page :=
  let n := readNat 8 bs
  let order := Nat.div n 576460752303423488
  let region := Nat.mod (Nat.div n 1048576) 1048576
  ⟨region, Nat.mod n (2 ^ (20 - order)), order⟩

-- Valid entry arguments to from_le_bytes supply exactly eight u8
-- scalars. The projection is used only under that typing condition.
def inputByte (v : Val) : BitVec 8 :=
  match v with
  | .scalar x => BitVec.ofNat 8 x.bits.toNat
  | _ => 0

def decodeNumber (q : Query) : Option TerminalOut :=
  match q.args with
  | [.array vs] =>
    some (.returned ⟨pageVal (readNumber (vs.map inputByte)), q.callerMem⟩)
  | _ => none

def readNumbers : Nat → Bytes → List Page
  | 0, _ => []
  | n + 1, data => readNumber data :: readNumbers n (data.drop 8)

-- Return the column and the unread suffix. A variable-width column
-- starts at an absolute byte position and has one u32 end per item.
def readColumn (width : Option Nat) : Nat → Nat → Bytes → Bytes →
    List Bytes × Bytes
  | 0, _, _, data => ([], data)
  | n + 1, pos, table, data =>
    let len := match width with
      | some w => w
      | none => readNat 4 table - pos
    let rest := readColumn width n (pos + len) (table.drop 4) (data.drop len)
    (data.take len :: rest.1, rest.2)

inductive Node where
  | leaf (rows : List Entry)
  | branch (children : List Page) (keys : List Bytes)

noncomputable def readLeaf (c : Config) (n : Nat) (bs : Bytes) : Node :=
  let keyTable := bs.drop 4
  let valueTable := keyTable.drop (offsetBytes n c.keyWidth.isSome)
  let data := valueTable.drop (offsetBytes n c.valueWidth.isSome)
  let pos := keyStart c n
  let keys := readColumn c.keyWidth n pos keyTable data
  let values := readColumn c.valueWidth n (pos + keys.1.flatten.length)
    valueTable keys.2
  .leaf (keys.1.zip values.1)

def readBranch (c : Config) (n : Nat) (bs : Bytes) : Node :=
  let children := (bs.drop 8).drop (16 * (n + 1))
  let table := children.drop (8 * (n + 1))
  let bytes := offsetBytes n c.keyWidth.isSome
  let keys := readColumn c.keyWidth n (8 + 24 * (n + 1) + bytes)
    table (table.drop bytes)
  .branch (readNumbers (n + 1) children) keys.1

noncomputable def readPage (c : Config) (s : Store) (p : Page) : Option Node :=
  match s p with
  | none => none
  | some bs =>
    let n := readNat 2 (bs.drop 2)
    match (bs.headD 0).toNat with
    | 1 => some (readLeaf c n bs)
    | 2 => some (readBranch c n bs)
    | _ => none

def readChildren (get : Page → Option View) : List Page → Option (List View)
  | [] => some []
  | p :: ps =>
    match get p with
    | none => none
    | some v => (readChildren get ps).map (fun vs => v :: vs)

noncomputable def readTree (c : Config) (s : Store) :
    Nat → Page → Option View
  | 0, _ => none
  | fuel + 1, p =>
    match readPage c s p with
    | none => none
    | some (.leaf rows) => some ⟨p, [], rows⟩
    | some (.branch ps _) =>
      (readChildren (readTree c s fuel) ps).map (assemble p)

-- For a fixed configuration, including the key and value widths, the
-- root and store determine the height and view. Reading a valid image
-- recovers rows, separators and child numbers despite padding or unused bytes.
def DecodingLaw : Prop :=
  (∀ c s p xs, leaf c s p xs → readPage c s p = some (.leaf xs)) ∧
  (∀ c s p ps ks used, branch c s p ps ks used →
    (∀ q, q ∈ ps → q.valid) → readPage c s p = some (.branch ps ks)) ∧
  ∀ c s h t, WellFormedTree c s h t →
    (∀ fuel, readTree c s fuel t.root = if h < fuel then some t else none) ∧
    ∀ k u, WellFormedTree c s k u → t.root = u.root → h = k ∧ t = u

-- Neither conversion needs a pointer argument. Construct the actual
-- calls for every valid page and every valid caller memory.
def CodecLaw (p : Program) (write read : DefId) : Prop :=
  ∀ page : Page, page.valid → ∀ cm, validCallerMemory cm = true →
    Exact p write ⟨[pageVal page], cm⟩ (.returned ⟨arrayVal page.encode, cm⟩) ∧
    Exact p read ⟨[arrayVal page.encode], cm⟩ (.returned ⟨pageVal page, cm⟩)

/-!
## Ordered map and cursor laws

The configured decoder determines the rows at a root in a store. The next laws
describe algorithms on those rows and on individual decoded pages.
The named MIR bodies in `specs` below cover cursor bounds and u64 key
comparison as well as page sizing and page numbers. A walk, rebuild
or scan is a model operation. Proving the corresponding redb function
requires a separate link from its execution to that operation.
-/

-- The lower cut is the gap before the first admitted entry. The upper
-- cut is the gap after the last admitted entry. The MIR functions carry
-- the borrowed slice itself, including its pointer and length.
inductive Endpoint (α : Type) where
  | included (key : α)
  | excluded (key : α)
  | unbounded

inductive Gap (α : Type) where
  | start
  | past
  | before (key : α)
  | afterKey (key : α)

def lower {α : Type} : Endpoint α → Gap α
  | .included x => .before x
  | .excluded x => .afterKey x
  | .unbounded => .start

def upper {α : Type} : Endpoint α → Gap α
  | .included x => .afterKey x
  | .excluded x => .before x
  | .unbounded => .past

def fromBound : Val → Option (Endpoint Val)
  | .adtVal 0 (.tuple [k]) => some (.included k)
  | .adtVal 1 (.tuple [k]) => some (.excluded k)
  | .adtVal 2 (.tuple []) => some .unbounded
  | _ => none

def gapVal : Gap Val → Val
  | .start => .adtVal 0 (.tuple [])
  | .past => .adtVal 1 (.tuple [])
  | .before k => .adtVal 2 (.tuple [k])
  | .afterKey k => .adtVal 3 (.tuple [k])

def endpoint (cut : Endpoint Val → Gap Val) (q : Query) : Option TerminalOut :=
  match q.args with
  | [b] => match fromBound b with
    | some arg => some (.returned ⟨gapVal (cut arg), q.callerMem⟩)
    | none => none
  | _ => none

-- Model a read of a serialized key. In particular the gap computation
-- cannot silently change which bytes the caller may subsequently read.
inductive Reads (cm : CallerMemory) : Val → Bytes → Prop where
  | slice (p : PtrVal) (n : UInt64) (xs : List UInt8)
      (read : byteCmpRead (entryMemoryWithCaller cm) p n.toNat = .ok xs)
      (size : xs.length = n.toNat) :
      Reads cm (.slicePtr p n) (xs.map UInt8.toBitVec)

inductive EndpointAt (cm : CallerMemory) :
    Endpoint Val → Endpoint Bytes → Prop where
  | included {v k} (h : Reads cm v k) :
      EndpointAt cm (.included v) (.included k)
  | excluded {v k} (h : Reads cm v k) :
      EndpointAt cm (.excluded v) (.excluded k)
  | unbounded : EndpointAt cm .unbounded .unbounded

inductive GapAt (cm : CallerMemory) : Gap Val → Gap Bytes → Prop where
  | start : GapAt cm .start .start
  | past : GapAt cm .past .past
  | before {v k} (h : Reads cm v k) : GapAt cm (.before v) (.before k)
  | afterKey {v k} (h : Reads cm v k) : GapAt cm (.afterKey v) (.afterKey k)

-- All map laws are conditional on the key implementation providing a
-- strict total order on the serialized keys. Equality is byte equality.
-- This contract fits canonical encodings, including u64 and byte strings.
abbrev Compare := Bytes → Bytes → OrderingVal

structure KeyOrder (c : Config) (cmp : Compare) : Prop where
  trans : Transitive c
  less : ∀ x y, cmp x y = .less ↔ c.lt x y
  equal : ∀ x y, cmp x y = .equal ↔ x = y
  greater : ∀ x y, cmp x y = .greater ↔ c.lt y x

def lookup (q : Bytes) : List Entry → Option Bytes
  | [] => none
  | (k, v) :: xs => if q = k then some v else lookup q xs

-- The map of a root is determined by the entries of its reachable leaves.
-- A nonempty tree can still have a missing key.
def View.get (t : View) (q : Bytes) := lookup q t.rows

-- Search a half-open interval of key indices. The same index selects
-- a branch child, including the final child when all separators are less
-- than the query. Exhaustion and invalid probes are explicit failures.
def search (cmp : Compare) (q : Bytes) (ks : List Bytes) :
    Nat → Nat → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := Nat.div (lo + hi) 2
      match ks[mid]? with
      | none => none
      | some k =>
        match cmp q k with
        | .less => search cmp q ks fuel lo mid
        | .equal => some (mid, true)
        | .greater => search cmp q ks fuel (mid + 1) hi
    else some (lo, false)

def position (cmp : Compare) (q : Bytes) (ks : List Bytes) :=
  search cmp q ks (ks.length + 1) 0 ks.length

def Located (c : Config) (ks : List Bytes) (q : Bytes)
    (i : Nat) (hit : Bool) : Prop :=
  i ≤ ks.length ∧ (hit = true ↔ ks[i]? = some q) ∧
  (∀ j k, ks[j]? = some k → j < i → c.lt k q) ∧
  (∀ j k, ks[j]? = some k → i ≤ j → k = q ∧ i = j ∨ c.lt q k)

def FindLaw (c : Config) (cmp : Compare) (t : View) : Prop :=
  ∀ q, (∀ v, t.get q = some v ↔ (q, v) ∈ t.rows) ∧
    ∃ i hit, position cmp q (t.rows.map Prod.fst) = some (i, hit) ∧
      Located c (t.rows.map Prod.fst) q i hit ∧
      t.get q = (if hit then (t.rows[i]?).map Prod.snd else none)

def RouteLaw (c : Config) (cmp : Compare) : Prop :=
  ∀ vs ks, Partition c vs ks → live vs → ∀ q,
    ∃ i hit child, position cmp q ks = some (i, hit) ∧
      vs[i]? = some child ∧ lookup q (contents vs) = child.get q

def earlier (cmp : Compare) (e : Entry) : Gap Bytes → Bool
  | .start => false
  | .past => true
  | .before k => match cmp e.1 k with | .less => true | _ => false
  | .afterKey k => match cmp e.1 k with | .greater => false | _ => true

def matchesLower (c : Config) (k : Bytes) : Endpoint Bytes → Prop
  | .included a => a = k ∨ c.lt a k
  | .excluded a => c.lt a k
  | .unbounded => True

def matchesUpper (c : Config) (k : Bytes) : Endpoint Bytes → Prop
  | .included b => k = b ∨ c.lt k b
  | .excluded b => c.lt k b
  | .unbounded => True

def forward (cmp : Compare) (lo hi : Gap Bytes) (xs : List Entry) :=
  (xs.dropWhile (fun e => earlier cmp e lo)).takeWhile
    (fun e => earlier cmp e hi)

def backward (cmp : Compare) (lo hi : Gap Bytes) (xs : List Entry) :=
  (xs.reverse.dropWhile (fun e => !earlier cmp e hi)).takeWhile
    (fun e => !earlier cmp e lo)

def ScanLaw (c : Config) (cmp : Compare) (t : View) : Prop :=
  ∀ a b, let xs := forward cmp (lower a) (upper b) t.rows
         ordered c xs ∧ backward cmp (lower a) (upper b) t.rows = xs.reverse ∧
         ∀ k v, (k, v) ∈ xs ↔ t.get k = some v ∧
           matchesLower c k a ∧ matchesUpper c k b

def changeValue (k : Bytes) (value : Option Bytes) (xs : List Entry) :=
  match value with
  | none => xs
  | some v => (k, v) :: xs

-- Insert a missing key, replace a present key or remove the key. The
-- map law relates this ordered row edit to pointwise functional update.
def edit (cmp : Compare) (k : Bytes) (value : Option Bytes) :
    List Entry → List Entry
  | [] => changeValue k value []
  | e :: es =>
    match cmp k e.1 with
    | .less => changeValue k value (e :: es)
    | .equal => changeValue k value es
    | .greater => e :: edit cmp k value es

def EditLaw (c : Config) (cmp : Compare) (t : View) : Prop :=
  ∀ k value, let ys := edit cmp k value t.rows
             ordered c ys ∧
             ∀ q, lookup q ys = if q = k then value else t.get q

def MapLaws : Prop :=
  ∀ c cmp, KeyOrder c cmp → RouteLaw c cmp ∧
    ∀ s h t, WellFormedTree c s h t →
      FindLaw c cmp t ∧ ScanLaw c cmp t ∧ EditLaw c cmp t

-- Relate the exact machine output to the decoded cuts used in the two
-- scan directions. Each encoded bound must actually occur in the query.
def CursorLaw (p : Program) (i : Nat) (model : Endpoint Bytes → Gap Bytes) :=
  ∀ b q arg x key, Trusted.MirSemantics.getElem? p.bodies i = some b →
    ValidEntryArgsV2 b q → q.args = [arg] → fromBound arg = some x →
    EndpointAt q.callerMem x key →
    ∃ g, Exact p i q (.returned ⟨gapVal g, q.callerMem⟩) ∧
      GapAt q.callerMem g (model key)

-- Relocation copies each page, then rewrites the two arrays after
-- the branch header. Decode the old child numbers from the source
-- bytes. The page store may replace checksums, but it must preserve
-- the header, key table, keys and unused tail. A branch has canonical
-- child numbers, so re-encoding an unmoved child leaves its bytes intact.
noncomputable def rewriteChildren (move : Page → Page) (n : Nat)
    (bs sums : Bytes) : Bytes :=
  let data := (bs.drop 8).drop (16 * n)
  let children := readNumbers n data
  bs.take 8 ++ sums ++ (children.map move).flatMap Page.encode ++
    data.drop (8 * n)

def Copied (move : Page → Page) (bs : Bytes) (out : Option Bytes) : Prop :=
  match (bs.headD 0).toNat with
  | 1 => out = some bs
  | 2 =>
    let n := readNat 2 (bs.drop 2) + 1
    ∃ sums, sums.length = 16 * n ∧ out = some (rewriteChildren move n bs sums)
  | _ => False

-- The map describes the pages actually moved, with identity for an
-- unchanged page. The store supplies disjoint blocks of the same size.
def Moved (s next : Store) (move : Page → Page) (pages : List Page) : Prop :=
  ∀ p, p ∈ pages →
    (move p).valid ∧ (move p).order = p.order ∧
    (∀ q, q ∈ pages → separate p q → separate (move p) (move q)) ∧
    ∀ bs, s p = some bs → Copied move bs (next (move p))

def relocate (move : Page → Page) (t : View) : View :=
  ⟨move t.root, t.below.map move, t.rows⟩

def Relocation : Prop :=
  ∀ c s next move h t, WellFormedTree c s h t →
    Moved s next move t.pages →
    WellFormedTree c next h (relocate move t) ∧
      ∀ q, (relocate move t).get q = t.get q

-- Specialize the comparator contract to byte strings. The core operation
-- reads the shorter prefix and breaks ties by length. The mathematical
-- comparison below reads whole lists from left to right.
def order : ByteCmp → OrderingVal
  | .lt => .less
  | .eq => .equal
  | .gt => .greater

noncomputable def compareBytes (a b : Bytes) : OrderingVal :=
  order (byteListCmp (a.map UInt8.ofBitVec) (b.map UInt8.ofBitVec))

noncomputable def byteKeys (c : Config) : Config :=
  { c with lt := fun a b => compareBytes a b = .less }

def ByteLaw : Prop :=
  (∀ c, KeyOrder (byteKeys c) compareBytes) ∧
  ∀ cm p n a r l b,
    Reads cm (.slicePtr p n) a → Reads cm (.slicePtr r l) b →
    execByteCmp (entryMemoryWithCaller cm) .cmp (p, n) (r, l) .ordering =
      .ok (.ordering (compareBytes a b), entryMemoryWithCaller cm)

-- Splice at a binary-search result. On a hit, skip exactly the old
-- entry. On a miss, insert before the first strictly greater key.
def splice (q : Bytes) (value : Option Bytes) (xs : List Entry)
    (i : Nat) (found : Bool) : List Entry :=
  xs.take i ++ changeValue q value (xs.drop (if found then i + 1 else i))

-- A replacement can occupy one or several pages. Siblings outside the
-- search path retain their entries in the same relative order.
noncomputable def plug : List View → Nat → List Entry → List Entry
  | [], _, _ => []
  | _ :: vs, 0, ys => ys ++ contents vs
  | v :: vs, i + 1, ys => v.rows ++ plug vs i ys

-- Follow child page numbers through a well-formed tree. Each step uses
-- the search result on that page. The walk records both the value read
-- and the rows to be serialized if the caller applies the edit. It does
-- not assume the result of any lookup or the effect of any map update.
inductive Walk (c : Config) (s : Store) (cmp : Compare) (q : Bytes)
    (value : Option Bytes) :
    Nat → View → List Page → Option Bytes → List Entry → Prop where
  | terminal {v : View} {i : Nat} {hit : Bool}
      (data : leaf c s v.root v.rows)
      (atKey : position cmp q (v.rows.map Prod.fst) = some (i, hit)) :
      Walk c s cmp q value 0 v [v.root]
        (if hit then v.rows[i]?.map Prod.snd else none)
        (splice q value v.rows i hit)
  | descend {h : Nat} {v : View} {vs : List View} {ks : List Bytes}
      {raw : Bytes} {i : Nat} {hit : Bool} {child : View}
      {path : List Page} {prior : Option Bytes} {ys : List Entry}
      (data : branch c s v.root (vs.map View.root) ks raw)
      (part : Partition c vs ks) (rows : v.rows = contents vs)
      (below : v.below = vs.flatMap View.pages)
      (children : subtrees c s h vs)
      (atKey : position cmp q ks = some (i, hit))
      (atChild : vs[i]? = some child)
      (down : Walk c s cmp q value h child path prior ys) :
      Walk c s cmp q value (h + 1) v (v.root :: path) prior (plug vs i ys)

def WalkLaw : Prop :=
  ∀ c cmp, KeyOrder c cmp → ∀ s h v, WellFormedTree c s h v →
    ∀ q value,
      (∃ path prior ys, Walk c s cmp q value h v path prior ys) ∧
      ∀ path prior ys, Walk c s cmp q value h v path prior ys →
        path.length = h + 1 ∧ (∀ p, p ∈ path → p ∈ v.pages) ∧
        prior = v.get q ∧ ordered c ys ∧
        ∀ x, lookup x ys = if x = q then value else v.get x

-- A successful update can return an empty tree, replace the root or
-- leave it at its former height. Relate the root in the new page store
-- to every key, including the overwritten or removed entry.
def MutationLaw : Prop :=
  ∀ c cmp, KeyOrder c cmp → ∀ s h v, WellFormedTree c s h v →
    ∀ q value path prior ys, Walk c s cmp q value h v path prior ys →
      ∀ next level (root : Option View),
        Rebuild c s next level ys root.toList →
        prior = v.get q ∧
        (match root with
          | none => ys = []
          | some t => WellFormedTree c next level t ∧ t.rows = ys) ∧
        ∀ x, root.bind (fun t => t.get x) = if x = q then value else v.get x

-- Start at a page number and decode only the selected path. Distinguish
-- an absent key (some none) from a failed read or exhausted fuel (none).
noncomputable def seek (c : Config) (s : Store) (cmp : Compare) (q : Bytes) :
    Nat → Page → Option (List Page × Option Bytes)
  | 0, _ => none
  | fuel + 1, p =>
    match readPage c s p with
    | none => none
    | some (.leaf xs) =>
      match position cmp q (xs.map Prod.fst) with
      | none => none
      | some (i, hit) =>
        some ([p], if hit then xs[i]?.map Prod.snd else none)
    | some (.branch ps ks) =>
      match position cmp q ks with
      | none => none
      | some (i, _) =>
        match ps[i]? with
        | none => none
        | some child => (seek c s cmp q fuel child).map
            (fun result => (p :: result.1, result.2))

noncomputable def readKey (c : Config) (s : Store) (cmp : Compare)
    (fuel : Nat) (root : Option Page) (q : Bytes) : Option (Option Bytes) :=
  match root with
  | none => some none
  | some p => (seek c s cmp q fuel p).map Prod.snd

-- A full decode followed by a scan specifies the range result. It
-- abstracts away the cursor's incremental descent and I/O schedule.
noncomputable def readRange (c : Config) (s : Store) (cmp : Compare)
    (fuel : Nat) (p : Page) (a b : Endpoint Bytes) (rev : Bool) :=
  (readTree c s fuel p).map fun t =>
    if rev then backward cmp (lower a) (upper b) t.rows
    else forward cmp (lower a) (upper b) t.rows

-- Compare the pages actually visited with the update path. Each lookup
-- or scan starts at the root number in the corresponding store, using
-- the same configuration and key order before and after a move or edit.
def AccessLaw : Prop :=
  ∀ c cmp, KeyOrder c cmp → ∀ s h t, WellFormedTree c s h t →
    let get := readKey c s cmp (h + 1) (some t.root)
    (∀ q, get q = some (t.get q)) ∧
    (∀ a b, ∃ xs,
      readRange c s cmp (h + 1) t.root a b false = some xs ∧
      readRange c s cmp (h + 1) t.root a b true = some xs.reverse ∧
      ordered c xs ∧ ∀ k v, (k, v) ∈ xs ↔ get k = some (some v) ∧
        matchesLower c k a ∧ matchesUpper c k b) ∧
    (∀ next move, Moved s next move t.pages → ∀ q,
      readKey c next cmp (h + 1) (some (move t.root)) q = get q) ∧
    ∀ q value path prior ys, Walk c s cmp q value h t path prior ys →
      seek c s cmp q (h + 1) t.root = some (path, prior) ∧
      ∀ next level (root : Option View),
        Rebuild c s next level ys root.toList → ∀ x,
        readKey c next cmp (level + 1) (root.map View.root) x =
          if x = q then some value else get x

-- A u64 key has exactly eight little-endian bytes. Extend its order
-- to arbitrary lists for KeyOrder by placing a leading 1 above the
-- most significant byte. Equal-length inputs add the same constant.
def rank : Bytes → Nat
  | [] => 1
  | b :: bs => b.toNat + 256 * rank bs

def compareWords (a b : Bytes) : OrderingVal :=
  if rank a < rank b then .less
  else if rank a = rank b then .equal else .greater

def wordKeys (c : Config) : Config :=
  { c with keyWidth := some 8, lt := fun a b => rank a < rank b }

-- The integer reader copies the initialized bytes of the slice into
-- an array. A wrong length reaches the unwrap on the error path.
noncomputable def wordSource (m : MemoryState) : Val → Option Bytes
  | .slicePtr p n =>
    if n.toNat = 8 then
      match p.allocId with
      | none => none
      | some id =>
        match readBytes m ⟨id, p.offsetBytes.toNat⟩ 8 0 with
        | .error _ => none
        | .ok bs => (initBytes? bs).map (List.map UInt8.toBitVec)
    else none
  | _ => none

noncomputable def wordInput (cm : CallerMemory) :=
  wordSource (entryMemoryWithCaller cm)

def uint64 (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

noncomputable def fromWord (q : Query) : Option TerminalOut :=
  match q.args with
  | [v] => some (match wordInput q.callerMem v with
    | none => .aborted q.callerMem
    | some bs => .returned ⟨uint64 (readNat 8 bs), q.callerMem⟩)
  | _ => none

noncomputable def compareWord (q : Query) : Option TerminalOut :=
  match q.args with
  | [v, w] =>
    some (match wordInput q.callerMem v, wordInput q.callerMem w with
    | some a, some b => .returned ⟨.ordering (compareWords a b), q.callerMem⟩
    | _, _ => .aborted q.callerMem)
  | _ => none

def WordLaw (p : Program) (cmp read : DefId) : Prop :=
  (∀ c, KeyOrder (wordKeys c) compareWords) ∧
  (∀ a b : Bytes, a.length = 8 → b.length = 8 →
    (compareWords a b = .less ↔ readNat 8 a < readNat 8 b)) ∧
  (∀ body q v bytes, Trusted.MirSemantics.getElem? p.bodies read = some body →
    ValidEntryArgsV2 body q → q.args = [v] → Reads q.callerMem v bytes →
    bytes.length = 8 →
    Exact p read q (.returned ⟨uint64 (readNat 8 bytes), q.callerMem⟩)) ∧
  ∀ body q v w a b, Trusted.MirSemantics.getElem? p.bodies cmp = some body →
    ValidEntryArgsV2 body q → q.args = [v, w] →
    Reads q.callerMem v a → Reads q.callerMem w b →
    a.length = 8 → b.length = 8 →
    Exact p cmp q (.returned ⟨.ordering (compareWords a b), q.callerMem⟩)

-- The fixed-width case borrows the left key even when a shorter
-- prefix would separate the two children. For &[u8], shorten the
-- right key only if that also saves space relative to the left one.
abbrev Separator := Bytes → Bytes → Bytes

-- Number of equal bytes seen before a mismatch or either end.
def common : Bytes → Bytes → Nat
  | a :: xs, b :: ys => if a = b then common xs ys + 1 else 0
  | _, _ => 0

def byteSeparator (width : Option Nat) (a b : Bytes) : Bytes :=
  if width.isSome then a else
    let n := common a b + 1
    if n < a.length ∧ n < b.length then b.take n else a

def Separates (c : Config) (pick : Separator) : Prop :=
  ∀ a b, c.lt a b →
    (a = pick a b ∨ c.lt a (pick a b)) ∧ c.lt (pick a b) b ∧
      (pick a b).length ≤ a.length ∧ (c.keyWidth.isSome → pick a b = a)

-- Generate the branch's keys from the actual adjacent extrema. A
-- missing child or empty child makes this computation fail.
def separators (pick : Separator) : List View → Option (List Bytes)
  | [] => none
  | [v] => if v.rows.isEmpty then none else some []
  | v :: w :: vs =>
    match v.rows.getLast?, w.rows.head?, separators pick (w :: vs) with
    | some a, some b, some ks => some (pick a.1 b.1 :: ks)
    | _, _, _ => none

def SeparatorLaw : Prop :=
  (∀ c, Separates (byteKeys c) (byteSeparator c.keyWidth)) ∧
  (∀ c, Separates (wordKeys c) (fun a _ => a)) ∧
  ∀ c cmp, KeyOrder c cmp → ∀ pick, Separates c pick →
    ∀ old next h xs vs, Rebuild c old next h xs vs → ordered c xs →
      2 ≤ vs.length →
      ∃ ks, separators pick vs = some ks ∧ ks.length + 1 = vs.length ∧
        Partition c vs ks ∧ ∀ p, written c next p vs ks →
          WellFormedTree c next (h + 1) (assemble p vs) ∧
          ∀ q, readKey c next cmp (h + 2) (some p) q = some (lookup q xs)

-- An absent root is the empty map. The first insertion needs one
-- encoded leaf, even for a value larger than an order-zero page.
-- The count equation distinguishes replacement and unsuccessful
-- removal from insertion and successful removal. It describes row
-- counts, independently of arithmetic in redb's BtreeHeader.
def RootLaw : Prop :=
  ∀ c cmp, KeyOrder c cmp → ∀ s,
    (∀ q, readKey c s cmp 0 none q = some none) ∧
    (∀ next p k v, placed c next p [(k, v)] →
      let t : View := ⟨p, [], [(k, v)]⟩
      Rebuild c s next 0 t.rows [t] ∧ WellFormedTree c next 0 t ∧
      ∀ x, readKey c next cmp 1 (some p) x =
        some (if x = k then some v else none)) ∧
    ∀ h t, WellFormedTree c s h t →
      ∀ q value path prior ys, Walk c s cmp q value h t path prior ys →
        ∀ next level (root : Option View),
          Rebuild c s next level ys root.toList →
          (contents root.toList).length + prior.toList.length =
            t.rows.length + value.toList.length

-- At fixed width redb returns the entire left key, as a borrowed Cow.
-- The Value and Key methods below are the u64 instantiation.
def fixedWidth (q : Query) : Option TerminalOut :=
  some (.returned ⟨.optionVal (some (word 8)), q.callerMem⟩)

def borrowedLeft (q : Query) : Option TerminalOut :=
  match q.args with
  | [a, _] => some (.returned ⟨.adtVal 0 (.tuple [a]), q.callerMem⟩)
  | _ => none

def FixedLaw (p : Program) (i : Nat) : Prop :=
  ∀ body q v w a b, Trusted.MirSemantics.getElem? p.bodies i = some body →
    ValidEntryArgsV2 body q → q.args = [v, w] →
    Reads q.callerMem v a → Reads q.callerMem w b →
    a.length = 8 → b.length = 8 → compareWords a b = .less →
    ∃ r key, Exact p i q (.returned ⟨.adtVal 0 (.tuple [r]), q.callerMem⟩) ∧
      Reads q.callerMem r key ∧ key = a ∧ key.length = 8 ∧
        readNat 8 key < readNat 8 b

def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0
        "rust-path-v1::tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes"
        required ∧
      Specifies p 3
        "rust-path-v1::tree_store::page_store::base::PageNumber::serialized_size"
        pageNumber ∧
      BranchLaw p ∧ TreeLaws ∧ BranchLaws ∧ Rebalance ∧ PackingLaw ∧
      EndpointLaw ∧ OccupancyLaw ∧ DecodingLaw ∧
      Specifies p 4
        "rust-path-v1::tree_store::page_store::base::PageNumber::to_le_bytes"
        encodeNumber ∧
      Specifies p 5
        "rust-path-v1::tree_store::page_store::base::PageNumber::from_le_bytes"
        decodeNumber ∧
      CodecLaw p 4 5 ∧ FinishLaw p ∧
      Specifies p 1
        "rust-path-v1::tree_store::btree_cursor::Position::<'a>::from_lower_bound"
        (endpoint lower) ∧
      Specifies p 2
        "rust-path-v1::tree_store::btree_cursor::Position::<'a>::from_upper_bound"
        (endpoint upper) ∧
      CursorLaw p 1 lower ∧ CursorLaw p 2 upper ∧
      MapLaws ∧ Relocation ∧ ByteLaw ∧ WalkLaw ∧ MutationLaw ∧ AccessLaw ∧
      Specifies p 6 "rust-path-v1::<u64 as types::Key>::compare" compareWord ∧
      Specifies p 8 "rust-path-v1::<u64 as types::Value>::from_bytes" fromWord ∧
      WordLaw p 6 8 ∧ SeparatorLaw ∧ RootLaw ∧
      Specifies p 7
        "rust-path-v1::tree_store::btree_base::branch_separator::<u64>"
        borrowedLeft ∧
      Specifies p 9 "rust-path-v1::<u64 as types::Value>::fixed_width"
        fixedWidth ∧
      Specifies p 10 "rust-path-v1::<u64 as types::Key>::separator"
        borrowedLeft ∧
      FixedLaw p 7 }

end Spec
