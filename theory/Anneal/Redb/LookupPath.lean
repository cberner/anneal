-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.BinarySearch

@[expose] public section

namespace Anneal.Redb.LookupPath
open BinarySearch Trusted.MirAst Trusted.MirSemantics

/-!
Composition at the page boundary. Each node runs the actual selected
method on a caller image of the decoded page. The page service supplies
images for pages in the tree. Pages outside that footprint are irrelevant.

The trace records completed TB calls. Both methods run the constructor
that provides the receiver. A branch then follows the page number
decoded from its search result. A leaf reads its value using the returned index
and a readback relation. Neither step assumes an abstract routing oracle.
This concerns the accessor calls, not the Rust storage service or guards.
-/

structure Method where
  program : Program
  metadata : TbProgramMeta
  accepts : PageNo → Bytes → Query → Prop

def Exact (a : Method) (input : Query) (v : Val) : Prop :=
  WellFormedTbWith a.program a.metadata input ∧
    ¬ DivergesTbWith a.program a.metadata input ∧
    ∀ out, BehaviorTbWith a.program a.metadata input out ↔ out = .returned ⟨v,input.callerMem⟩

def Observed (a : Method) (input : Query) (v : Val) : Prop :=
  BehaviorTbWith a.program a.metadata input (.returned ⟨v,input.callerMem⟩)

theorem Exact.unique {a : Method} {input : Query} {v w : Val}
    (given : Exact a input v) (seen : Observed a input w) : w = v := by
  have eq := (given.2.2 _).mp seen
  cases eq
  rfl

def pageValue : Val → Option PageNo
  | .tuple [_,.tuple [.scalar region,.scalar index,.scalar order]] =>
    some (order.bits.toNat * 576460752303423488 + region.bits.toNat * 1048576 +
      index.bits.toNat)
  | _ => none

abbrev Event := Method → Query → Val → Prop

/-- Construction is a separate call. The caller image must hold the
constructed object at the receiver of the subsequent search. -/
structure Load where
  method : Method
  input : Query
  value : Val

/-- A successful search still has to fetch the value. The leaf method
specifies which further captured executions provide the result and how
their return values are interpreted on this page. -/
structure LeafMethod where
  search : Method
  loads : PageNo → Bytes → Query → Load → Prop
  extract : Event → Query → Bytes → Val → Option Bytes → Prop
  observed : ∀ {input raw v value}, extract Exact input raw v value →
    extract Observed input raw v value

structure BranchMethod where
  search : Method
  loads : PageNo → Bytes → Query → Load → Prop

/-- Per-method obligations. Each includes termination and unchanged
caller memory for every accepted call. -/
def LeafProof (fmt : Layout) (ord : KeyOrder) (q : Bytes) (leaf : LeafMethod) : Prop :=
  ∀ {p raw input xs}, leaf.search.accepts p raw input → decodePage fmt raw = some (.leaf xs) →
    LeafFits fmt raw xs → Ascending ord xs →
      (∃ read, leaf.loads p raw input read) ∧
      (∀ read, leaf.loads p raw input read → Exact read.method read.input read.value) ∧
      ∃ v, Exact leaf.search input v ∧ leaf.extract Exact input raw v (lookup ord q xs) ∧
        ∀ value, leaf.extract Observed input raw v value → value = lookup ord q xs

def BranchProof (fmt : Layout) (ord : KeyOrder) (q : Bytes) (branch : BranchMethod) : Prop :=
  ∀ {p raw input ps ks}, branch.search.accepts p raw input →
    decodePage fmt raw = some (.branch ps ks) → BranchFits fmt raw ks → Sorted ord ks →
      (∃ read, branch.loads p raw input read) ∧
      (∀ read, branch.loads p raw input read → Exact read.method read.input read.value) ∧
      ∃ v child, Exact branch.search input v ∧ pageValue v = some child ∧
        route ord q ps ks = some child

/-- Concrete descent. Each node checks only the stored page bytes,
the accepted invocation, and the observed return value. -/
inductive Trace (observe : Event) (fmt : Layout) (s : Store) (leaf : LeafMethod) (branch : BranchMethod) :
    Option PageNo → List PageNo → Option Bytes → Prop where
  | empty : Trace observe fmt s leaf branch none [] none
  | leafCall {p raw xs input v value}
      (live : s p = some raw) (decoded : decodePage fmt raw = some (.leaf xs))
      (ready : leaf.search.accepts p raw input) {read : Load}
      (loaded : leaf.loads p raw input read)
      (created : observe read.method read.input read.value)
      (run : observe leaf.search input v)
      (result : leaf.extract observe input raw v value) :
      Trace observe fmt s leaf branch (some p) [p] value
  | branchCall {p raw ps ks input v next tail value}
      (live : s p = some raw) (decoded : decodePage fmt raw = some (.branch ps ks))
      (ready : branch.search.accepts p raw input) {read : Load}
      (loaded : branch.loads p raw input read)
      (created : observe read.method read.input read.value)
      (run : observe branch.search input v)
      (result : pageValue v = some next)
      (more : Trace observe fmt s leaf branch (some next) tail value) :
      Trace observe fmt s leaf branch (some p) (p :: tail) value

variable {fmt : Layout} {s : Store} {leaf : LeafMethod} {branch : BranchMethod} {root : Option PageNo}
  {ord : KeyOrder} {q : Bytes} {pages : List PageNo}

/-- The service need only provide an image of each actual page in
the tree. This places no condition on unused allocation numbers. -/
def Available (fmt : Layout) (s : Store) (leaf : LeafMethod) (branch : BranchMethod) (pages : List PageNo) : Prop :=
  ∀ {p raw page}, p ∈ pages → s p = some raw → decodePage fmt raw = some page →
    ∃ input : Query, (match page with | .leaf _ => leaf.search | .branch _ _ => branch.search).accepts p raw input

def Supplied (fmt : Layout) (s : Store) (ord : KeyOrder) (root : Option PageNo)
    (xs : List Entry) (leaf : LeafMethod) (branch : BranchMethod) : Prop :=
  ∀ {p h pages}, root = some p → Row fmt (decodePage fmt) ord s h [p] [] pages xs →
    Available fmt s leaf branch pages

/-- A successful witness with no faulting alternatives, and the same
result for every execution, including other admissible caller images. -/
structure Correct (fmt : Layout) (s : Store) (leaf : LeafMethod) (branch : BranchMethod)
    (root : Option PageNo) (length : Nat) (value : Option Bytes) : Prop where
  total : ∃ path : List PageNo, path.length = length ∧ Trace Exact fmt s leaf branch root path value
  unique : ∀ {path observed}, Trace Observed fmt s leaf branch root path observed →
    observed = value ∧ path.length = length

theorem Trace.observed {path : List PageNo} {value : Option Bytes}
    (run : Trace Exact fmt s leaf branch root path value) :
    Trace Observed fmt s leaf branch root path value := by
  induction run with
  | empty => exact .empty
  | leafCall live read ready loaded created call result =>
    exact .leafCall live read ready loaded ((created.2.2 _).mpr rfl)
      ((call.2.2 _).mpr rfl) (leaf.observed result)
  | branchCall live read ready loaded created call result _ tail =>
    exact .branchCall live read ready loaded ((created.2.2 _).mpr rfl)
      ((call.2.2 _).mpr rfl) result tail

theorem Correct.result {length : Nat} {value : Option Bytes}
    (proof : Correct fmt s leaf branch root length value) (out : Option Bytes) :
    (∃ path, Trace Observed fmt s leaf branch root path out) ↔ out = value := by
  constructor
  · intro execution
    let ⟨_,run⟩ := execution
    exact (proof.unique run).1
  · intro eq
    subst out
    let ⟨path,_,run⟩ := proof.total
    exact ⟨path,run.observed⟩

private theorem includeLeft {x : PageNo} {xs : List PageNo} (ys : List PageNo)
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail a _ ih => exact .tail a ih

private theorem includeRight {x : PageNo} (xs : List PageNo) {ys : List PageNo}
    (h : x ∈ ys) : x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons a _ ih => exact .tail a ih

private theorem narrow {ps : List PageNo} (all : Available fmt s leaf branch pages)
    (subset : ∀ {p}, p ∈ ps → p ∈ pages) : Available fmt s leaf branch ps :=
  fun member => all (subset member)

private theorem row {h ps ks xs}
    (tree : Row fmt (decodePage fmt) ord s h ps ks pages xs)
    (first : LeafProof fmt ord q leaf) (next : BranchProof fmt ord q branch)
    (service : Available fmt s leaf branch pages) :
    ∃ p, route ord q ps ks = some p ∧
      Correct fmt s leaf branch (some p) (h+1) (lookup ord q xs) := by
  induction tree with
  | @leaf p raw xs live decode fits sorted =>
    let ⟨input,ok⟩ := service (.head _) live decode
    let ⟨⟨read,loaded⟩,created,v,run,value,_⟩ := first ok decode fits sorted
    refine ⟨p,rfl,⟨[p],rfl,.leafCall live decode ok loaded (created read loaded) run value⟩,?_⟩
    intro path found seen
    cases seen with
    | leafCall again parsed ready _ _ call read =>
      cases Option.some.inj (again.symm.trans live)
      cases Option.some.inj (parsed.symm.trans decode)
      let ⟨_,_,_,exact_,_,result⟩ := first ready decode fits sorted
      rw [exact_.unique call] at read
      exact ⟨result _ read,rfl⟩
    | branchCall again parsed _ _ _ _ _ _ =>
      cases Option.some.inj (again.symm.trans live)
      cases Option.some.inj (parsed.symm.trans decode)
  | @join h p ps ks left right xs ys sep _ _ partition one rest =>
    rw [lookup_partition partition q,route]
    cases cmp : ord.lt sep q with
    | false =>
      let ⟨child,equal,done⟩ := one (narrow service (includeLeft right))
      have same : p = child := Option.some.inj equal
      subst child
      exact ⟨p,rfl,done⟩
    | true => exact rest (narrow service (includeRight left))
  | @branch h p raw ps ks pages xs live decode fits children deeper =>
    let ⟨child,routeOk,correct⟩ := deeper (narrow service (fun member => .tail p member))
    let ⟨input,ok⟩ := service (.head _) live decode
    have sorted := (row_shape children).sorted
    let ⟨⟨read,loaded⟩,created,v,n,run,code,routed⟩ := next ok decode fits sorted
    have same : n = child := Option.some.inj (routed.symm.trans routeOk)
    rw [same] at code
    let ⟨tail,length,continue_⟩ := correct.total
    refine ⟨p,rfl,⟨p :: tail,congrArg Nat.succ length,
      .branchCall live decode ok loaded (created read loaded) run code continue_⟩,?_⟩
    intro path found seen
    cases seen with
    | leafCall again parsed _ _ _ _ _ =>
      cases Option.some.inj (again.symm.trans live)
      cases Option.some.inj (parsed.symm.trans decode)
    | branchCall again parsed ready _ _ call read more =>
      cases Option.some.inj (again.symm.trans live)
      cases Option.some.inj (parsed.symm.trans decode)
      let ⟨_,_,_,_,exact_,result,selected⟩ := next ready decode fits sorted
      rw [exact_.unique call] at read
      have eq := (read.symm.trans result).trans (selected.symm.trans routeOk)
      cases Option.some.inj eq
      have found := correct.unique more
      exact ⟨found.1,congrArg Nat.succ found.2⟩

/-- No bound on tree height is assumed. For a nonempty tree the length
is exactly one leaf visit plus the number of branch levels. -/
theorem lookup_length {xs : List Entry} (tree : ValidTree fmt ord s root xs)
    (first : LeafProof fmt ord q leaf) (next : BranchProof fmt ord q branch)
    (supplied : Supplied fmt s ord root xs leaf branch) :
    ∃ length, Correct fmt s leaf branch root length (lookup ord q xs) ∧
      (xs.length < 18446744073709551616 → length ≤ 64) := by
  cases root with
  | none =>
    change xs = [] at tree
    subst xs
    refine ⟨0,⟨⟨[],rfl,.empty⟩,?_⟩,fun _ => Nat.zero_le _⟩
    intro path result seen
    cases seen
    exact ⟨rfl,rfl⟩
  | some p =>
    let ⟨h,pages,_,valid⟩ := tree
    let ⟨child,eq,correct⟩ := row valid first next (supplied rfl valid)
    have same : p = child := Option.some.inj eq
    subst child
    exact ⟨h+1,correct,fun fit => height_bound valid fit⟩

theorem lookup_exact {xs : List Entry} (tree : ValidTree fmt ord s root xs)
    (first : LeafProof fmt ord q leaf) (next : BranchProof fmt ord q branch)
    (supplied : Supplied fmt s ord root xs leaf branch) :
    ∃ length, Correct fmt s leaf branch root length (lookup ord q xs) := by
  let ⟨length,proof,_⟩ := lookup_length tree first next supplied
  exact ⟨length,proof⟩

end Anneal.Redb.LookupPath
