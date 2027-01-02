-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes an abstract Key refines the encoded comparison and codec laws.
-- anneal-assumes the open read-only table shares its tree's transaction.
-- anneal-assumes public get uses reflexive Borrow on u64 or byte slices.
-- anneal-assumes mutable table loans preserve the root and cursor state.
-- anneal-assumes faithful cursor values, tags, box addresses and moves.
-- anneal-assumes finite allocations and no unmodeled drop effects.
-- anneal-assumes removal guards drop before the next cursor operation.
-- anneal-assumes reflexive Borrow, matching encodings and widths for edits.
-- anneal-assumes the finite data and storage services in mutable traces.
-- anneal-assumes cursor guard handles pin the old bytes through release.
-- anneal-assumes detached reads use the scan resolver with PageHint::None.
-- anneal-assumes removal grants meet the delete and install contracts.
-- anneal-assumes poisoning a transaction prevents commit.
-- anneal-assumes buffer front and back return the stored end pairs.
-- anneal-assumes next_key maps buffered_next or uses the opening key.
-- anneal-assumes typed range projection keeps loans, tags and vector contents.
-- anneal-assumes every stored key is encodable for complete generic scans.
-- anneal-assumes generic controllers refine the call and body projections.
-- anneal-assumes the generic K and V use the same fixed or variable width.
-- anneal-assumes successful read services when combining reads with updates.
-- anneal-assumes table MIR keeps operands, field order and call identities.
-- anneal-assumes wrapper references share live handles across service calls.
-- anneal-assumes a table and its tree share the root slot and transaction.
-- anneal-assumes guards retain the transaction and pin pages until release.
-- anneal-assumes table callbacks, clones, drops and storage calls terminate.
-- anneal-assumes successful loans, copies and releases have enough space.
-- anneal-assumes the saved path iterator yields every frame once, leaf to root.
-- anneal-assumes local free handles retain queued pages through the merge.
-- anneal-assumes the allocator appends only pages not freed immediately.
-- anneal-assumes primitive drops preserve projected control and live loans.
-- anneal-assumes cursor cleanup merges pending frees before it returns.
-- anneal-assumes the selected range and Borrow instances preserve keys.
-- anneal-assumes comparisons and predicates return without unwinding.
-- anneal-assumes a shared initial map and the exact selected deletion order.
-- anneal-assumes a live box projects its pointee through the data pointer.
-- anneal-assumes a mutable step consumes one live row or reports a fault.
-- anneal-assumes decoding yields stored group bytes, counts and valid roots.
-- anneal-assumes returned tree loans identify the current readable header.
-- anneal-assumes parked batches retain key bytes and distinct indexes.
-- anneal-assumes stale-key erase returns an optional old guard or a fault.
-- anneal-assumes an erase returns root and retired pages; a miss keeps both.
-- anneal-assumes reborrowed writes reach the following service transition.
-- anneal-assumes page locks succeed and page iterators visit each item once.
-- anneal-assumes codec, storage and primitive page grants terminate.
-- anneal-assumes pending edit tokens resolve in the held private version.
-- anneal-assumes enabled steps for edit progress until the public return.
-- anneal-assumes passive calls and nested worker helpers finish for progress.
-- anneal-assumes multimap searches split ordered keys and members at the query.
-- anneal-assumes builders encode appended pairs and report exact sizes.
-- anneal-assumes tree edits realize their ordered splits behind live handles.
-- anneal-assumes each retired subtree page is enumerated exactly once.
-- anneal-assumes successful multimap edits fit validated sizes and counts.
-- anneal-assumes entry and value guards keep the loan to the selected key.
-- anneal-assumes a rebuild reply supplies that key's native edit and new lease.
-- anneal-assumes leaf replacement writes the new bytes at its returned offset.
-- anneal-assumes the insert service lends exactly the new reserved span.
-- anneal-assumes releasing the writable reservation publishes its final bytes.

prelude
import ModeSpec
import UpdateCheckSpec
import MapEditSpec
import ScanSpec
import TypedRangeSpec
import TableReadSpec
import EndpointSpec
import OwnedSpec
import ResumeSpec
import MutSpec
import RelocSpec
import TableApiSpec
import ProgressSpec
import MultiSetSpec
import PredicateMapSpec
import OrderedHistorySpec
import EntrySpec

namespace Ordered
open Spec TreeFlow

-- Flatten the leaves in child order. A missing root represents the
-- empty map. Lookup and range both use this same finite sequence.
def Get (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (k : Bytes) (expected : Option Bytes) : Option View → Prop
  | none => (∀ req, Point.Empty req fixed) ∧ expected = none
  | some t => ∀ req, ∃ image reply, s t.root = some image ∧
      Point.Created req fixed ⟨t.root, image⟩ t.rows.length ∧
      Point.Read req fixed c cmp s ⟨t.root, image⟩ t.rows.length k
        (fun _ => none) reply ∧
      Point.Correct fixed (fun _ => none) expected reply ∧
      Point.Outcome req fixed c cmp s ⟨t.root, image⟩ t.rows.length k
        (fun _ => none) reply

def Count (fixed : Bool) (n : Nat) : Option View → Prop
  | none => Update.Count fixed absent n
  | some t => ∀ sum : BitVec 128,
      Update.Count fixed (present (header t.root sum.toNat n)) n

def reader (fixed : Bool) (c : Config) (cmp : Compare) (s : Store) : Scan.World :=
  ⟨c, s, cmp, Scan.probes fixed c cmp, fun _ _ => true⟩

-- The client can interleave the two directions. Decode the actual
-- guard results independently of the expected sequence.
def Range (w : Scan.World) (root : Option View) (a b : Endpoint Bytes)
    (xs : List Entry) :=
  ∀ ds, ∃ start raw, Scan.Starts w root a b start ∧
    Scan.Executes w start (.live []) ds (Scan.normal xs ds) ∧
    raw.map (Scan.observeReply w) = (Scan.normal xs ds).map some ∧
    ∀ v out, Scan.Starts w root a b v →
      (Scan.Calls w v (.live []) ds out ↔ out = raw)

structure Reads (fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (root : Option View) (xs : List Entry) : Prop where
  keys : ordered c xs
  reopen : Update.Readback.Reads fixed c cmp s root
  len : Count fixed xs.length root
  get : ∀ k, Point.typed fixed k → Get fixed c cmp s k (lookup k xs) root
  range : ∀ a b, Scan.Legal c a → Scan.Legal c b →
    let selected := forward cmp (lower a) (upper b) xs
    ordered c selected ∧ backward cmp (lower a) (upper b) xs = selected.reverse ∧
    (∀ k v, (k, v) ∈ selected ↔ lookup k xs = some v ∧
      matchesLower c k a ∧ matchesUpper c k b) ∧
    Range (reader fixed c cmp s) root a b selected

-- Invoke new with the typed range. It must enter from_bounds with the
-- computed pair, preserve the caller's root and resolver, and return the
-- very cursor that produces the requested sequence of forward and reverse
-- steps. Use the same raw guard sequence for both profiles.
def Constructed (w : Scan.World) (root : Option View) (q : Scan.Typed.Input)
    (xs : List Entry) :=
  ∀ ds, ∃ start raw, (∀ tb, Scan.Typed.Opens (Scan.Typed.program tb) q w root start) ∧
    Scan.Executes w start (.live []) ds (Scan.normal xs ds) ∧
    raw.map (Scan.observeReply w) = (Scan.normal xs ds).map some ∧
    ∀ tb v out, Scan.Typed.Opens (Scan.Typed.program tb) q w root v →
      (Scan.Calls w v (.live []) ds out ↔ out = raw)

def Constructors : Prop :=
  Scan.Typed.Law ∧
  ∀ (q : Scan.Typed.Input) c cmp s root xs,
    Reads q.fixed c cmp s root xs → Scan.Legal c q.lower → Scan.Legal c q.upper →
    let selected := forward cmp (lower q.lower) (upper q.upper) xs
    ordered c selected ∧
    backward cmp (lower q.lower) (upper q.upper) xs = selected.reverse ∧
    (∀ k v, (k, v) ∈ selected ↔ lookup k xs = some v ∧
      matchesLower c k q.lower ∧ matchesUpper c k q.upper) ∧
    Constructed (reader q.fixed c cmp s) root q selected

-- Read from the actual state of the page service, after releasing
-- the old guard when the removal is delayed.
def Published (fixed : Bool) (c : Config) (cmp : Compare) : Update.Post :=
  fun s h t k new old db after n =>
    Update.Output fixed c cmp s h t k new old db after n ∧
    old = lookup k (Update.rows t) ∧
    n + old.toList.length = (Update.rows t).length + new.toList.length ∧
    ∃ root : Option View, root.map View.root = after.map Prod.fst ∧
      Reads fixed c cmp db root (edit cmp k new (Update.rows t))

def Applied (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  Update.Runs fixed c cmp pick ins del (Published fixed c cmp)

def Native : Prop :=
  (∀ c, Applied true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Applied false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

-- Output includes the store after any delayed deletion. The same
-- exported read interface works across splits, redistribution, merges
-- and root changes. An ancestor skipped by relocation skips its whole
-- subtree, so use the effective address from the execution.
structure Law (fixed : Bool) (c : Config) (cmp : Compare) : Prop where
  initial : ∀ s h root, Update.Valid c s h root →
    (Update.rows root).length < 2 ^ 64 →
    Reads fixed c cmp s root (Update.rows root)
  edited : ∀ s h t k new old db after n,
    Update.Output fixed c cmp s h t k new old db after n →
    old = lookup k (Update.rows t) ∧
    n + old.toList.length = (Update.rows t).length + new.toList.length ∧
    ∃ root : Option View, root.map View.root = after.map Prod.fst ∧
      Reads fixed c cmp db root (edit cmp k new (Update.rows t))
  moved : ∀ s plan h t mem, Reloc.Result c s plan h t mem →
    t.rows.length < 2 ^ 64 →
    Reads fixed c cmp (Reloc.store mem)
      (some (relocate (Reloc.address plan mem) t)) t.rows

-- Lift the finite map of serialized entries to the caller's keys.
-- A key implementation supplies its bytes and strict order. Every
-- encoded key is a legal bound. Canonical encodings make a byte hit
-- unambiguous, even when K itself has no decidable equality in Lean.
structure Encoding (K : Type) where
  bytes : K → Bytes
  lt : K → K → Prop

structure Faithful (c : Config) {K : Type} (e : Encoding K) : Prop where
  size : ∀ x, Scan.Legal c (.included (e.bytes x))
  unique : ∀ x y, e.bytes x = e.bytes y → x = y
  order : ∀ x y, c.lt (e.bytes x) (e.bytes y) ↔ e.lt x y

noncomputable def atKey {K : Type} (e : Encoding K) (root : Option View) (x : K) :=
  lookup (e.bytes x) (Update.rows root)

noncomputable def interval {K : Type} (e : Encoding K) (cmp : Compare) (a b : K)
    (root : Option View) :=
  forward cmp (.before (e.bytes a)) (.before (e.bytes b)) (Update.rows root)

-- Every key of the finite map has a preimage. The condition holds
-- for the empty map and survives each successful operation. Without
-- it, two encoded bounds can enclose an unrepresentable byte string.
def Represents {K : Type} (e : Encoding K) (root : Option View) :=
  ∀ k v, lookup k (Update.rows root) = some v → ∃ x, e.bytes x = k

-- Preserve the endpoint tag when passing the encoded key to the cursor.
-- The trait contract supplies the bytes. Its order determines membership.
namespace Encoding
variable {K : Type} (e : Encoding K)

def bound : Endpoint K → Endpoint Bytes
  | .included x => .included (e.bytes x)
  | .excluded x => .excluded (e.bytes x)
  | .unbounded => .unbounded

def fromKey (x : K) : Endpoint K → Prop
  | .included a => a = x ∨ e.lt a x
  | .excluded a => e.lt a x
  | .unbounded => True

def toKey (x : K) : Endpoint K → Prop
  | .included b => x = b ∨ e.lt x b
  | .excluded b => e.lt x b
  | .unbounded => True

def entry (p : K × Bytes) : Entry := (e.bytes p.1, p.2)

end Encoding

-- A representable map yields a single strictly ordered list of client
-- keys and values. Encoding either direction gives the corresponding
-- byte scan. Even on a larger byte domain the typed hits are exact.
def Bounds {K : Type} (e : Encoding K) (c : Config) (cmp : Compare)
    (s : Store) (root : Option View) (a b : Endpoint K) :=
  let lo := lower (e.bound a)
  let hi := upper (e.bound b)
  let xs := Update.rows root
  let selected := forward cmp lo hi xs
  let hit := fun x v => atKey e root x = some v ∧ e.fromKey x a ∧ e.toKey x b
  Range (reader false c cmp s) root (e.bound a) (e.bound b) selected ∧
  (∀ x v, (e.bytes x, v) ∈ selected ↔ hit x v) ∧
  (Represents e root → ∃ ys : List (K × Bytes),
    ys.Pairwise (fun p q => e.lt p.1 q.1) ∧
    ys.map e.entry = selected ∧
    ys.reverse.map e.entry = backward cmp lo hi xs ∧
    ∀ x v, (x, v) ∈ ys ↔ hit x v)

-- Keep the half-open specialization for callers with two keys.
structure Client {K : Type} (e : Encoding K) (c : Config) (cmp : Compare) : Prop where
  get : ∀ s h root, Update.Valid c s h root → (Update.rows root).length < 2 ^ 64 →
    ∀ x, Get false c cmp s (e.bytes x) (atKey e root x) root
  scan : ∀ s h root, Update.Valid c s h root → (Update.rows root).length < 2 ^ 64 →
    ∀ a b,
    Range (reader false c cmp s) root (.included (e.bytes a)) (.excluded (e.bytes b))
      (interval e cmp a b root) ∧
    (∀ x v, (e.bytes x, v) ∈ interval e cmp a b root ↔
      atKey e root x = some v ∧ (a = x ∨ e.lt a x) ∧ e.lt x b) ∧
    (Represents e root → ∀ k v, (k, v) ∈ interval e cmp a b root ↔
      ∃ x, e.bytes x = k ∧ atKey e root x = some v ∧
        (a = x ∨ e.lt a x) ∧ e.lt x b)
  edit : ∀ s h t k new old db after n,
    Update.Output false c cmp s h t (e.bytes k) new old db after n →
    old = atKey e t k ∧
    ∃ root : Option View, root.map View.root = after.map Prod.fst ∧
      Count false n root ∧ Get false c cmp db (e.bytes k) new root ∧
      (Represents e t → Represents e root) ∧
      ∀ x, x ≠ k → Get false c cmp db (e.bytes x) (atKey e t x) root
  move : ∀ s plan h t mem, Reloc.Result c s plan h t mem →
    t.rows.length < 2 ^ 64 →
    (Represents e (some t) →
      Represents e (some (relocate (Reloc.address plan mem) t))) ∧
    ∀ k,
    Get false c cmp (Reloc.store mem) (e.bytes k) (atKey e (some t) k)
      (some (relocate (Reloc.address plan mem) t))
  bounds : ∀ s h root, Update.Valid c s h root → (Update.rows root).length < 2 ^ 64 →
    ∀ a b, Bounds e c cmp s root a b

-- In the generic projection keys and values travel as encoded bytes
-- (fixed = false). Comparison, widths and the separator are trait
-- calls. The two captured specializations share one width operation
-- for K and V. Its result can be any fixed width or variable. Other
-- implementations must refine the same call and body projections.
-- Only u64 and byte slices have concrete captures here.
def General : Prop :=
  ∀ c cmp, KeyOrder c cmp → c.keyWidth = c.valueWidth →
    Law false c cmp ∧
    (∀ (K : Type) (e : Encoding K), Faithful c e → Client e c cmp) ∧
    ∀ pick, Separates c pick → ∀ ins del : Direct.Instance,
      ins.code = Direct.Calls.insertCode → del.code = Direct.Calls.deleteCode →
      Update.Law false c cmp pick ins del ∧ Applied false c cmp pick ins del

-- Check the same point reader in the relocation program.
def moveSlots : List Nat :=
  [43, 47, 55, 58, 53, 57, 6, 7, 8, 9, 44, 48,
   14, 26, 56, 54, 23, 29, 24, 30, 31, 32, 36, 59,
   60, 61, 62, 63, 64, 65, 66, 67, 37, 68, 69, 70,
   71, 72, 73, 74, 75, 76, 52, 77, 39, 34, 40, 78,
   79, 80, 38, 81, 82, 84]

def moveReaders :=
  Dispatch.Embedded moveSlots []
    GetSeq.program MoveSeq.program ∧
  Dispatch.Embedded moveSlots []
    GetMir.program MoveMir.program

-- The projection, page-store, ordering, ownership and lifetime
-- assumptions of the component specifications apply together.
-- This corollary uses successful reads. Point, Scan and TableRead
-- also account for explicit I/O errors in their own contracts. Only the
-- selected unit carries an operational safety judgment here.
def Production : Prop :=
  (Scan.Claim ∧ Constructors) ∧ Reloc.EntryPoints ∧
  (Reloc.NativeView.Both ∧ moveReaders ∧ Reloc.Decode.Captured) ∧
  Reloc.Empty ∧ Reloc.Law ∧
  (∀ fixed c cmp, Point.Types fixed c → KeyOrder c cmp → Law fixed c cmp) ∧
  (∀ c, Law true (Direct.words c) compareWords) ∧
  ∀ c, Law false (Direct.slices c) compareBytes

-- Public reads can resume at every released version, even when the
-- edit allocates a new root or a relocation moves the root's address.
def History.Reads (fixed : Bool) (c : Config) (cmp : Compare) :=
  (∀ (s : History.Version) k value prior db header count,
    Update.Output fixed c cmp s.store s.height s.root k value prior db header count →
    ∃ t, t.store = db ∧ History.Step fixed c cmp s (.edit k value prior) t) ∧
  ∀ (s : History.Version) ops t, s.ready c → History.Runs fixed c cmp s ops t →
    t.ready c ∧ History.answers cmp s.rows ops ∧
    Ordered.Reads fixed c cmp t.store t.root (History.replay cmp s.rows ops)

def Histories :=
  (∀ c, History.Reads true (Direct.words c) compareWords) ∧
  (∀ c, History.Reads false (Direct.slices c) compareBytes) ∧
  ∀ f c cmp, Point.Types f c → KeyOrder c cmp → History.Reads f c cmp

-- Expose the complete table-call contract as one receipt root. The
-- read and endpoint laws include their own finite executions; the
-- remaining controllers have their own progress obligations.
structure Calls : Prop where
  reads : TableRead.Law
  edges : TableRead.Edge.Law
  owned : TableRead.Owned.Law
  tables : TableApi.Law
  progress : TableProgress.Law
  insertRun : InsertRun.Law
  resume : InsertRun.Resume.Law
  edits : MutCursor.Law
  updates : Edit.Law
  multimap : TableProgress.Multi.Map.Law
  predicates : TableProgress.Predicates.Law
  predicateExamples : TableProgress.Predicates.Examples
  histories : Histories
  entries : TableApi.Entry.Law

open Trusted.MirSemantics
noncomputable def specs : SpecsV2 :=
  { Update.specs with property := fun p =>
      Update.specs.property p ∧ Production ∧ General ∧ Native ∧ Calls ∧ RunModes }

end Ordered
