-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes a successful, isolated, 64-bit mutator value projection.
-- anneal-assumes the auxiliary programs match the pinned redb revision.
-- anneal-assumes the primary selected unit is LeafAccessor::new.
-- anneal-assumes the auxiliary calls obey the following input contracts.
-- anneal-assumes a tracked, well-formed input tree or an empty root.
-- anneal-assumes the old header count equals the input row count.
-- anneal-assumes tree height below 2^64 on a successful deletion hit.
-- anneal-assumes supported page and field sizes, with page size below 2^32.
-- anneal-assumes disjoint live extents and readable, valid page images.
-- anneal-assumes 8-byte u64 columns or variable-width byte columns.
-- anneal-assumes an input key of at most 3221225472 bytes.
-- anneal-assumes an input key and value of at most 4026531840 bytes together.
-- anneal-assumes read separators and split keys of at most 3221225472 bytes.
-- anneal-assumes read leaf pairs of at most 4294967283 bytes.
-- anneal-assumes correct key order, path, search slots, hits and gaps.
-- anneal-assumes a flush saves the original path, leaf and retained rows.
-- anneal-assumes the gap uses the earlier leaf at a leaf boundary.
-- anneal-assumes a nonempty run ordered with its neighbors across leaves.
-- anneal-assumes flushes test whether the new bound is at most the old one.
-- anneal-assumes a flush supplies the exact run length and legal entry sizes.
-- anneal-assumes single-key deletion selects the requested row on a hit.
-- anneal-assumes distinct ancestors, valid siblings and ordered merge inputs.
-- anneal-assumes separator calls use adjacent extrema and the proved policy.
-- anneal-assumes successful size conversions and valid allocation inputs.
-- anneal-assumes page size, identity, ownership and width queries are exact.
-- anneal-assumes reservations are fresh, cover full extents and are tracked.
-- anneal-assumes leaf and branch copies get the exact original extent.
-- anneal-assumes get_page reads the current image independent of hints.
-- anneal-assumes get_page never overlaps a writable lease of that page.
-- anneal-assumes immutable leases retain the same full image and provenance.
-- anneal-assumes mutable leases and writes have exclusive access.
-- anneal-assumes each writable lease publishes its final bytes on release.
-- anneal-assumes the returned insert guard is released without mutation.
-- anneal-assumes logical writes update the private transaction image.
-- anneal-assumes cache writes and retirements follow Flush on release.
-- anneal-assumes every permitted publication can succeed in the transaction.
-- anneal-assumes publication changes only the target's bytes and liveness.
-- anneal-assumes uncommitted pages retire immediately on conditional free.
-- anneal-assumes other conditional frees enter the private deferred queue.
-- anneal-assumes physical reuse waits until all outstanding leases end.
-- anneal-assumes clones and to_arc retain one owner of the original image.
-- anneal-assumes each drop releases one owner with valid counts and no panic.
-- anneal-assumes exclusive drop at the original, unobserved address.
-- anneal-assumes no aliases to the dropped value survive.
-- anneal-assumes the store handles user drop, field glue and cache writes.
-- anneal-assumes the store handles cache, allocator and destructor effects.
-- anneal-assumes all other bytes, leases and caller loans are preserved.
-- anneal-assumes Arc dereference yields the same live tracker.
-- anneal-assumes the root cell is the sole shared mutable controller cell.
-- anneal-assumes copies, reborrows and moves preserve the projected value.
-- anneal-assumes guard payloads and saved inputs remain live until consumed.
-- anneal-assumes ordinary drops leave the cell and pending writes unchanged.
-- anneal-assumes guard release publishes the one delayed erase when due.
-- anneal-assumes adapter loops and index cursors preserve iteration order.
-- anneal-assumes vectors, slices, snapshots and Cow preserve payload bytes.
-- anneal-assumes options, results and guard constructors follow EntryStepSpec.
-- anneal-assumes controller calls obey the adapter contracts in RouteSpec.
-- anneal-assumes each frame receives its listed primitive service replies.
-- anneal-assumes recursive MIR returns and edits refine Pushed and Pulled.
-- anneal-assumes unobserved temporaries at the replay cuts are dead.
-- anneal-assumes the builder and planner models preserve page operations.
-- anneal-assumes the logged page requests refine the store publications.
-- anneal-assumes no interference, panic, overflow or unmodeled effects.
-- anneal-assumes valid borrows, lifetimes and drop glue outside the projection.

prelude
import EntryDrivenSpec
import EntryVisibilitySpec
import EntryPrimitiveRunSpec

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath
open TreeFlow.Rebuild (Grant)

-- Local entry lemma for a fixed callback table. InsertRun, MissRun
-- and DeleteRun quantify over the recursive replies and finish effect,
-- deriving that table from the nested executions and service inputs.
def Observed (byte : Bool) (c : Config) (b : Instance) (init : Regs)
    (publish : Option Data) (es : List Event) (ds : List Data) (out root : Data) :=
  (∃ o : Observation, o.Ran c b init ∧ o.Accepts byte es publish) ∧
  ∀ o : Observation, o.Ran c b init → o.Accepts byte es publish →
    o.Matches es ds out root

def Raised (byte : Bool) (b : Instance) (a : Source) (r : Result) (x : Child) :=
  let init := initial a.c (.bytes a.k) (.bytes a.v)
    (present (header a.p a.sum.toNat a.n))
  let calls := topCalls a r x
  Observed byte a.c b init none calls.1 calls.2
    (success (.fields [r.saved, r.inserted]))
    (present (header x.1 x.2.toNat (r.length a.n)))

-- The chosen leaf, its ownership bit, guard payloads and exact
-- requests remain available to an enclosing guard implementation.
-- The root grant is inspected only if a sibling reaches the top.
def Inserted (byte : Bool) (b : Instance) (c : Config) (pick : Separator) :=
  ∀ (σ : Type) (a : Backend σ) x d, a.Contract c → a.Tracks x d →
    (∀ q buf k v, Inputs c d (a.read x) → Input c k v →
      Storage c d q buf (leafSize c [(k, v)]) →
      let rs := [singleton q buf k v]
      Observed byte c b (initial c (.bytes k) (.bytes v) absent) none
        (spawn c q k v (written c buf k v)) [] (success (.fields [absent, guard 0]))
        (present (header q 999 1)) ∧
      Written a c x d rs fun db => Stored c (final d rs) db 0 q [(k, v)]) ∧
    ∀ h t (w : Reads.Path) (g : Grant),
      let u := w.up
      Starts c d (a.read x) h t → u.a.c = c → u.a.p = t.root → u.right = true →
      w.Allowed pick d (a.read x) → u.Space c g d →
      let root := u.install g
      let writes := u.rs ++ root.2
      let height := if u.r.sibling.isSome then h + 1 else h
      Put pick d (a.read x) u.a true u.r u.rs u.ids ∧
      Cascade.Root c u.r (final d u.rs) root.1 root.2 ∧
      w.tip.Open d (a.read x) ∧ w.tip.a.k = u.a.k ∧ w.tip.a.v = u.a.v ∧
      u.r.old = w.base.1.old ∧ u.r.inserted = w.base.1.inserted ∧
      AtLeaf.Edits byte w.tip (a.read x) w.base.1 w.base.2 ∧
      (Raised byte b { u.a with n := t.rows.length } u.r root.1 ∧
        InsertRun byte b c d (a.read x) w g t.rows.length) ∧
      Written a c x d writes fun db =>
        ∃ ys, Edited u.a.k u.a.v u.r t.rows ys ∧ ys.length = u.r.length t.rows.length ∧
          Stored c (final d writes) db height root.1.1 ys

def Deleted (byte : Bool) (b : Instance) (c : Config) (pick : Separator) :=
  (∀ key allow, Observed byte c b (Driver.initial c key allow absent) none [] []
    (success absent) absent) ∧
  ∀ (σ : Type) (a : Backend σ) x d, a.Contract c → a.Tracks x d →
    (∀ h v (t : Driver.Search) key allow sum,
      Starts c d (a.read x) h v → t.p = v.root → t.Open d (a.read x) false →
      let old := present (header t.p sum v.rows.length)
      (Observed byte c b (Driver.initial c key allow old) none
        [Driver.loaded c t.p t.image,
         Driver.descend c t.p t.image key allow false (subtree t.p)]
        [] (success absent) old ∧ MissRun byte b c t key allow old) ∧
      Written a c x d [] fun db => Stored c d db h t.p v.rows) ∧
    ∀ h v (j : Job) (w : Cuts.Path) (g : Grant) sum key,
      let u := w.up j
      Starts c d (a.read x) h v → j.a.c = c → u.t.p = v.root →
      h < 2 ^ 64 → j.single = true →
      (∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (key, value)) →
      w.Allowed pick j d (a.read x) → Cuts.Space c (final d u.rs) g u.r →
      let root := Cuts.install g u.r
      let before := u.rs ++ root.2
      let writes := before ++ j.pending
      let n := v.rows.length
      let cell := endRoot (n - 1) root.1
      Erase pick j d (a.read x) u.t u.hs u.r u.rs u.ids ∧
      Install c (final d u.rs) u.r root.1 root.2 ∧
      Publish.Writes c.keyWidth.isNone c (n - 1) u.r root.1 ∧
      (Observed byte c b (Driver.initial c key j.allow (present (header u.t.p sum n)))
        (some cell) [Driver.loaded c u.t.p u.t.image,
          Driver.descend c u.t.p u.t.image key j.allow true u.r.arg,
          Driver.finish c u.r.arg (n - 1)] [] (success (Driver.found true)) cell ∧
        DeleteRun byte b c pick d (a.read x) j w g key n sum) ∧
      Guarded a c x d before j fun db =>
        ∃ ys, Removed j v.rows ys ∧ Dropped key v.rows ys ∧
          ys.length + 1 = n ∧ After c (final d writes) db h ys root.1

-- The two instantiations share the contract, including the exact
-- constructor projection. No premise supplies Put, Erase, the root
-- installation, successful output bytes or a preserved invariant.
def Successful : Prop :=
  HeaderLaw false WordProgram.program ∧ HeaderLaw true ByteProgram.program ∧
  (∀ c, Inserted false Calls.insertWord (words c) (fun a _ => a) ∧
    Deleted false Calls.deleteWord (words c) (fun a _ => a)) ∧
  (∀ c, Inserted true Calls.insertBytes (slices c) (byteSeparator none) ∧
    Deleted true Calls.deleteBytes (slices c) (byteSeparator none)) ∧
  Visibility ∧ Primitive.Law ∧ Primitive.Preserves

open Trusted.MirSemantics

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        Header.openLeaf ∧ Header.CachedLaw p ∧ Production ∧ Successful }

end Direct
